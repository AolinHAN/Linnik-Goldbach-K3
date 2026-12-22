import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part048


/- Source module R14RegOrder

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14.Order
open Complex Filter MeasureTheory Set
open BilateralLocal.Petersson BilateralLocal.Petersson.Window
open scoped Topology
noncomputable section
private theorem eisenstein_one_add_sq_div_two_le_cosh (u : ℝ) :
    1 + u ^ 2 / 2 ≤ Real.cosh u := by
  have h := Real.hasSum_cosh u
  rw [← h.tsum_eq]
  have h₁ := h.summable.sum_le_tsum (Finset.range 2) (fun j _ => div_nonneg (by
    rw [pow_mul]; positivity) (by positivity))
  simpa [Finset.sum_range_succ, add_comm] using h₁
private theorem eisenstein_order_re_mul_le (z : ℂ) {M : ℝ} (hM : ‖z‖ ≤ M) (u : ℝ) :
    z.re * u ≤ M * |u| := by
  calc
    z.re * u = (z * (u : ℂ)).re := by simp [Complex.mul_re]
    _ ≤ ‖z * (u : ℂ)‖ := Complex.re_le_norm _
    _ = ‖z‖ * |u| := by simp [Real.norm_eq_abs]
    _ ≤ M * |u| := mul_le_mul_of_nonneg_right hM (abs_nonneg _)

private theorem eisenstein_order_mul_le_sq (M u : ℝ) {x : ℝ} (hx : 0 < x) :
    M * |u| - (x / 4) * u ^ 2 ≤ M ^ 2 / x := by
  apply (le_div_iff₀ hx).2
  nlinarith only [sq_nonneg (x * |u| / 2 - M),
    congrArg (fun a : ℝ => x ^ 2 * a) (sq_abs u)]

private def eisensteinBesselIntegrand (x : ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (z * (u : ℂ) - (x * Real.cosh u : ℝ))

private theorem eisensteinBesselIntegrand_norm (x : ℝ) (z : ℂ) (u : ℝ) :
    ‖eisensteinBesselIntegrand x z u‖ = Real.exp (z.re * u - x * Real.cosh u) := by
  rw [eisensteinBesselIntegrand, Complex.norm_exp]
  simp [Complex.mul_re, Complex.sub_re]

private theorem eisensteinBesselIntegrand_norm_le {x M : ℝ} (hx : 0 < x) {z : ℂ}
    (hM : ‖z‖ ≤ M) (u : ℝ) :
    ‖eisensteinBesselIntegrand x z u‖ ≤
      Real.exp (M ^ 2 / x) * Real.exp (-(x / 2) * Real.cosh u) := by
  rw [eisensteinBesselIntegrand_norm, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hC : (x / 2) * (u ^ 2 / 2) ≤ (x / 2) * Real.cosh u :=
    mul_le_mul_of_nonneg_left (by linarith [eisenstein_one_add_sq_div_two_le_cosh u])
      (by positivity)
  nlinarith only [eisenstein_order_re_mul_le z hM u, eisenstein_order_mul_le_sq M u hx, hC]

private theorem eisensteinBesselIntegrand_measurable (x : ℝ) (z : ℂ) :
    Measurable (eisensteinBesselIntegrand x z) := by
  unfold eisensteinBesselIntegrand
  fun_prop

private theorem eisensteinBesselIntegrand_integrable {x : ℝ} (hx : 0 < x) (z : ℂ) :
    Integrable (eisensteinBesselIntegrand x z) := by
  have h := (integrable_cosh_pow_exp_neg_mul_cosh 0 (half_pos hx)).const_mul
    (Real.exp (‖z‖ ^ 2 / x))
  apply h.mono' (eisensteinBesselIntegrand_measurable x z).aestronglyMeasurable
  filter_upwards with u
  simpa only [pow_zero, one_mul] using eisensteinBesselIntegrand_norm_le hx (le_refl ‖z‖) u

abbrev K := eisensteinBesselK

def DK (z : ℂ) (x : ℝ) : ℂ := (-1/2:ℂ) * (K (z+1) x + K (z-1) x)
def DDK (z : ℂ) (x : ℝ) : ℂ := (-1/2:ℂ) * (DK (z+1) x + DK (z-1) x)

private theorem integrand_shift (z : ℂ) (x u : ℝ) :
    (-((Real.cosh u:ℝ):ℂ)) * eisensteinBesselIntegrand x z u =
    (-1/2:ℂ) * (eisensteinBesselIntegrand x (z+1) u + eisensteinBesselIntegrand x (z-1) u) := by
  unfold eisensteinBesselIntegrand
  rw [Complex.ofReal_cosh,Complex.cosh,
    show (z+1)*(u:ℂ)-↑(x*Real.cosh u) = (u:ℂ) + (z*u-↑(x*Real.cosh u)) by ring,
    show (z-1)*(u:ℂ)-↑(x*Real.cosh u) = -(u:ℂ) + (z*u-↑(x*Real.cosh u)) by ring,
    Complex.exp_add,Complex.exp_add]
  ring

theorem K_deriv (z : ℂ) {x : ℝ} (hx : 0 < x) : HasDerivAt (K z) (DK z x) x := by
  let F (a : ℝ) := eisensteinBesselIntegrand a z
  let D (a u : ℝ) := -(Real.cosh u:ℂ) * F a u
  have hd (u a : ℝ) : HasDerivAt (fun a => F a u) (D a u) a := by
    have he := ((hasDerivAt_const (x:=a) (z*(u:ℂ))).sub
      ((hasDerivAt_id' a).mul_const (Real.cosh u)).ofReal_comp).cexp
    simpa only [Pi.sub_apply,id_eq,zero_sub,one_mul, D, F, eisensteinBesselIntegrand,mul_comm] using he
  let b := x/2
  have hb : 0 < b := half_pos hx
  have hg : Integrable (fun u => Real.cosh u * ‖F b u‖) := by
    have hh := (integrable_cosh_pow_exp_neg_mul_cosh 1 (half_pos hb)).const_mul
      (Real.exp (‖z‖ ^ 2 / b))
    apply hh.mono' (Real.continuous_cosh.measurable.mul
      (eisensteinBesselIntegrand_measurable b z).norm).aestronglyMeasurable
    filter_upwards with u
    rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (Real.cosh_pos u).le,norm_norm,pow_one,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (eisensteinBesselIntegrand_norm_le hb (le_refl ‖z‖) u)
      (Real.cosh_pos u).le
  have hm : Measurable (D x) := by unfold D F eisensteinBesselIntegrand;fun_prop
  have hbound (u a : ℝ) (ha : a ∈ Ioi b) : ‖D a u‖ ≤ Real.cosh u * ‖F b u‖ := by
    simp only [D,F,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (Real.cosh_pos u).le,
      eisensteinBesselIntegrand_norm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (le_of_lt ha) (Real.cosh_pos u).le) _)) (Real.cosh_pos u).le
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=(volume : Measure ℝ))
    (F:=F) (F':=D) (Ioi_mem_nhds (half_lt_self hx))
    (Eventually.of_forall fun v => (eisensteinBesselIntegrand_measurable v z).aestronglyMeasurable)
    (eisensteinBesselIntegrand_integrable hx z) hm.aestronglyMeasurable
    (Eventually.of_forall hbound) hg (Eventually.of_forall fun u v _ => hd u v)).2
  have hs : (1/2:ℂ) * (∫ u, D x u) = DK z x := by
    simp_rw [D,F,integrand_shift]
    rw [integral_const_mul,integral_add (eisensteinBesselIntegrand_integrable hx _)
      (eisensteinBesselIntegrand_integrable hx _)]
    unfold DK K eisensteinBesselK eisensteinBesselIntegrand
    ring
  rw [← hs]
  exact ht.const_mul _

theorem DK_deriv (z : ℂ) {x : ℝ} (hx : 0 < x) : HasDerivAt (DK z) (DDK z x) x :=
  ((K_deriv (z+1) hx).add (K_deriv (z-1) hx)).const_mul _

private theorem analytic_shift {f : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z) (z : ℂ) :
    AnalyticAt ℂ (fun w => (-1/2:ℂ)*(f (w+1)+f (w-1))) z := by
  have h₁ : AnalyticAt ℂ (fun w => w+1) z := analyticAt_id.add analyticAt_const
  have h₂ : AnalyticAt ℂ (fun w => w-1) z := analyticAt_id.sub analyticAt_const
  have hp : AnalyticAt ℂ (fun w => f (w+1)) z := (hf _).comp h₁
  have hm : AnalyticAt ℂ (fun w => f (w-1)) z := (hf _).comp h₂
  exact analyticAt_const.mul (hp.add hm)

theorem DK_analytic {x : ℝ} (hx : 0 < x) (z : ℂ) : AnalyticAt ℂ (fun z => DK z x) z :=
  analytic_shift (eisensteinBesselK_analyticAt_order hx) z

theorem DDK_analytic {x : ℝ} (hx : 0 < x) (z : ℂ) : AnalyticAt ℂ (fun z => DDK z x) z :=
  analytic_shift (DK_analytic hx) z

end
end Goldbach.Dyadic2k.HighModulus.R14.Order
end

/- Source module R14RegODE

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14.Order
open Complex Filter Set
open BilateralLocal.Petersson.Window R13Mass
open scoped Topology
noncomputable section

def root (y : ℝ) := (Real.sqrt y:ℂ)
def rootD (y : ℝ) := ((2 * Real.sqrt y)⁻¹:ℝ)
def rootDD (y : ℝ) := ((-(2 * rootD y))/(2*Real.sqrt y)^2:ℝ)
def W (s : ℂ) (c y : ℝ) := root y * K (s-1/2) (c*y)
def DW (s : ℂ) (c y : ℝ) := (rootD y:ℂ) * K (s-1/2) (c*y) +
  root y * ((c:ℂ) * DK (s-1/2) (c*y))
def DDW (s : ℂ) (c y : ℝ) := (rootDD y:ℂ) * K (s-1/2) (c*y) +
  (rootD y:ℂ) * ((c:ℂ) * DK (s-1/2) (c*y)) +
  ((rootD y:ℂ) * ((c:ℂ) * DK (s-1/2) (c*y)) +
    root y * ((c:ℂ) * ((c:ℂ) * DDK (s-1/2) (c*y))))
def pot (s : ℂ) (c y : ℝ) := ((c:ℂ)^2 - (s*(1-s))/(y:ℂ)^2)

variable {c y : ℝ}

theorem root_deriv (hy : 0 < y) : HasDerivAt Real.sqrt (rootD y) y := by
  simpa only [rootD,one_div] using Real.hasDerivAt_sqrt hy.ne'

theorem rootD_deriv (hy : 0 < y) : HasDerivAt rootD (rootDD y) y :=
  ((root_deriv hy).const_mul 2).inv (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hy).ne')

private theorem lin (c y : ℝ) : HasDerivAt (fun y => c*y) c y := by
  simpa only [mul_one] using (hasDerivAt_id' y).const_mul c

theorem W_deriv (s : ℂ) (hc : 0 < c) (hy : 0 < y) : HasDerivAt (W s c) (DW s c y) y :=
  (root_deriv hy).ofReal_comp.mul ((K_deriv (s-1/2) (mul_pos hc hy)).scomp y (lin c y))

theorem DW_deriv (s : ℂ) (hc : 0 < c) (hy : 0 < y) : HasDerivAt (DW s c) (DDW s c y) y :=
  ((rootD_deriv hy).ofReal_comp.mul ((K_deriv (s-1/2) (mul_pos hc hy)).scomp y (lin c y))).add
    ((root_deriv hy).ofReal_comp.mul (((DK_deriv (s-1/2) (mul_pos hc hy)).scomp y (lin c y)).const_mul (c:ℂ)))

theorem W_axis (r : ℝ) (hc : 0 < c) (hy : 0 < y) :
    W (rowParam r) c y = (maassWhittaker r c y:ℂ) := by
  rw [W,K,show rowParam r-1/2 = r*I by unfold rowParam;ring,
    eisensteinBesselK_imaginary r (mul_pos hc hy),maassWhittaker,Complex.ofReal_mul]
  rfl

theorem DW_axis (r : ℝ) (hc : 0 < c) (hy : 0 < y) :
    DW (rowParam r) c y = (maassWhittakerDeriv r c y:ℂ) := by
  apply (W_deriv (rowParam r) hc hy).unique
  apply (maassWhittaker_hasDerivAt r hc hy).ofReal_comp.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hy] with u hu
  exact W_axis r hc hu

theorem DDW_axis (r : ℝ) (hc : 0 < c) (hy : 0 < y) :
    DDW (rowParam r) c y = pot (rowParam r) c y * W (rowParam r) c y := by
  have h := (maassWhittakerDeriv_hasDerivAt r hc hy).ofReal_comp
  have hh : HasDerivAt (DW (rowParam r) c)
      (((c^2-(1/4+r^2)/y^2)*maassWhittaker r c y:ℝ):ℂ) y := by
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hy] with u hu
    exact DW_axis r hc hu
  rw [(DW_deriv (rowParam r) hc hy).unique hh,W_axis r hc hy,pot,row_eigen,rowEig]
  push_cast
  rfl

theorem extend_axis {f g : ℂ → ℂ} (hf : ∀ s, AnalyticAt ℂ f s) (hg : ∀ s, AnalyticAt ℂ g s)
    (he : ∀ r : ℝ, f (rowParam r) = g (rowParam r)) : f = g := by
  have h : Tendsto rowParam (𝓝[>] 0) (𝓝[≠] (rowParam 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(show Continuous rowParam by unfold rowParam;fun_prop).continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact fun he' => (show 0 < r from hr).ne' (by simpa only [row_im] using congrArg Complex.im he')
  exact AnalyticOnNhd.eq_of_frequently_eq (fun s _ => hf s) (fun s _ => hg s)
    (h.frequently (p:=fun s => f s = g s) (Eventually.of_forall he).frequently)

theorem equation (s : ℂ) (hc : 0 < c) (hy : 0 < y) :
    DDW s c y = pot s c y * W s c y := by
  refine congrFun (extend_axis (f:=fun z => DDW z c y) (g:=fun z => pot z c y * W z c y)
    ?_ ?_ (fun r => DDW_axis r hc hy)) s
  · intro z
    have hz : AnalyticAt ℂ (fun w => w-1/2) z := analyticAt_id.sub analyticAt_const
    have h₁ : AnalyticAt ℂ (fun w => K (w-1/2) (c*y)) z :=
      (eisensteinBesselK_analyticAt_order (mul_pos hc hy) _).comp hz
    have h₂ : AnalyticAt ℂ (fun w => DK (w-1/2) (c*y)) z := (DK_analytic (mul_pos hc hy) _).comp hz
    have h₃ : AnalyticAt ℂ (fun w => DDK (w-1/2) (c*y)) z := (DDK_analytic (mul_pos hc hy) _).comp hz
    unfold DDW
    exact ((analyticAt_const.mul h₁).add (analyticAt_const.mul (analyticAt_const.mul h₂))).add
      ((analyticAt_const.mul (analyticAt_const.mul h₂)).add
        (analyticAt_const.mul (analyticAt_const.mul (analyticAt_const.mul h₃))))
  · intro z
    have hz : AnalyticAt ℂ (fun w => w-1/2) z := analyticAt_id.sub analyticAt_const
    have h₁ : AnalyticAt ℂ (fun w => K (w-1/2) (c*y)) z :=
      (eisensteinBesselK_analyticAt_order (mul_pos hc hy) _).comp hz
    have h₂ : AnalyticAt ℂ (fun w => pot w c y) z := by
      unfold pot
      simp_rw [div_eq_mul_inv]
      exact analyticAt_const.sub
        ((analyticAt_id.mul (analyticAt_const.sub analyticAt_id)).mul analyticAt_const)
    exact h₂.mul (analyticAt_const.mul h₁)

theorem DW_deriv' (s : ℂ) (hc : 0 < c) (hy : 0 < y) :
    HasDerivAt (DW s c) (pot s c y * W s c y) y := by
  rw [← equation s hc hy]; exact DW_deriv s hc hy

end
end Goldbach.Dyadic2k.HighModulus.R14.Order
end

/- Source module R14RegExp

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14.Order
open Set Complex Filter
open scoped Topology
noncomputable section

theorem K_decay (s : ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ a, ‖K s x‖ ≤ C * Real.exp (-x) := by
  refine ⟨Real.sqrt (Real.pi/a)*Real.exp (‖s‖^2/a),by positivity,fun x hx => ?_⟩
  refine (norm_eisensteinBesselK_le_exp_of_le (le_refl ‖s‖) ha hx).trans_eq ?_
  rw [sub_eq_add_neg,Real.exp_add,mul_assoc]

theorem DK_decay (s : ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ a, ‖DK s x‖ ≤ C * Real.exp (-x) := by
  obtain ⟨A,hA,ha'⟩ := K_decay (s+1) ha
  obtain ⟨B,hB,hb'⟩ := K_decay (s-1) ha
  refine ⟨‖(-1/2:ℂ)‖*(A+B),by positivity,fun x hx => ?_⟩
  rw [DK,norm_mul,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (ha' x hx) (hb' x hx))) (norm_nonneg _)

private theorem eisenstein_sqrt_le_exp_half (y : ℝ) : Real.sqrt y ≤ Real.exp (y / 2) := by
  calc
    _ ≤ Real.sqrt (Real.exp y) := Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp y])
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring

 
 
theorem W_uniform (r : ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c y : ℝ, 1 ≤ c → a ≤ y →
      ‖W r c y‖ ≤ B * Real.exp (-(c * y / 2)) ∧
        ‖DW r c y‖ ≤ B * (1 + c) * Real.exp (-(c * y / 2)) := by
  obtain ⟨B₀, hB₀, h₀⟩ := K_decay (r-1/2) ha
  obtain ⟨B₁, hB₁, h₁⟩ := DK_decay (r-1/2) ha
  let H := (2 * Real.sqrt a)⁻¹
  let B := B₀ + H * B₀ + B₁
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  refine ⟨B, by dsimp only [B]; positivity, fun c y hc hy => ?_⟩
  have hy₀ := ha.trans_le hy
  have hcy : a ≤ c * y := hy.trans (le_mul_of_one_le_left hy₀.le hc)
  let E := Real.exp (-(c * y / 2))
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hsmall : Real.exp (-(c * y)) ≤ E := by
    dsimp only [E]
    apply Real.exp_le_exp.mpr
    linarith only [ha,hcy]
  have hs : Real.sqrt y * Real.exp (-(c * y)) ≤ E := by
    refine (mul_le_mul_of_nonneg_right (eisenstein_sqrt_le_exp_half y) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) hy₀.le,
      mul_le_mul_of_nonneg_left hy (show 0 ≤ c by linarith)]
  have hi : (2 * Real.sqrt y)⁻¹ ≤ H := (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy) (by norm_num))
  have hW : ‖W r c y‖ ≤ B₀ * E := by
    rw [W,root,norm_mul,Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.sqrt y * (B₀ * Real.exp (-(c * y))) :=
        mul_le_mul_of_nonneg_left (h₀ _ hcy) (Real.sqrt_nonneg _)
      _ = B₀ * (Real.sqrt y * Real.exp (-(c * y))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hB₀
  have h₀B : B₀ ≤ B := by dsimp only [B]; linarith [mul_nonneg hH hB₀]
  refine ⟨hW.trans (mul_le_mul_of_nonneg_right h₀B hE), ?_⟩
  unfold DW rootD root
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ (2 * Real.sqrt y)⁻¹ by positivity),
    Real.norm_of_nonneg (show 0 ≤ c by linarith)]
  calc
    _ ≤ H * (B₀ * E) + Real.sqrt y * (c * (B₁ * Real.exp (-(c * y)))) := by
      gcongr
      · exact (h₀ _ hcy).trans (mul_le_mul_of_nonneg_left hsmall hB₀)
      · exact h₁ _ hcy
    _ = (H * B₀) * E + c * B₁ * (Real.sqrt y * Real.exp (-(c * y))) := by ring
    _ ≤ (H * B₀) * E + c * B₁ * E := by gcongr
    _ ≤ B * (1 + c) * E := by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ hE
      dsimp only [B]
      nlinarith only [hB₀, hB₁, mul_nonneg hH hB₀, mul_nonneg (show 0 ≤ c by linarith) hB₀,
        mul_nonneg (show 0 ≤ c by linarith) (mul_nonneg hH hB₀)]

theorem exp_height {a c y : ℝ} (ha : 0 < a) (hc : 1 ≤ c) (hy : a ≤ y) :
    Real.exp (-(c*y/2)) ≤ Real.exp (-(c*a/4)) ∧
    y * Real.exp (-(c*y/2)) ≤ 4 * Real.exp (-(c*a/4)) := by
  have hcy := le_mul_of_one_le_left (ha.trans_le hy).le hc
  have hca := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ c)
  refine ⟨Real.exp_le_exp.mpr (by linarith),?_⟩
  calc
    _ ≤ (4*Real.exp (c*y/4))*Real.exp (-(c*y/2)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (c*y/4)]) (Real.exp_nonneg _)
    _ ≤ _ := by rw [mul_assoc,←Real.exp_add];gcongr;linarith

theorem W_strip (s : ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c y : ℝ, 1 ≤ c → a ≤ y →
      let E := Real.exp (-(c*a/4))
      ‖W s c y‖ ≤ B * E ∧ ‖DW s c y‖ ≤ B * (1+c) * E ∧ y * ‖DW s c y‖ ≤ B * (1+c) * E := by
  obtain ⟨B,hB,hW⟩ := W_uniform s ha
  refine ⟨4*B,by positivity,fun c y hc hy => ?_⟩
  have hc' : 0 ≤ c := zero_le_one.trans hc
  have hy' := ha.trans_le hy
  obtain ⟨hv,hd⟩ := hW c y hc hy
  obtain ⟨he,hs⟩ := exp_height ha hc hy
  refine ⟨hv.trans (by gcongr; linarith),hd.trans (by gcongr;linarith),?_⟩
  calc
    _ ≤ y * (B * (1+c) * Real.exp (-(c*y/2))) := by gcongr
    _ = (B*(1+c)) * (y * Real.exp (-(c*y/2))) := by ring
    _ ≤ (B*(1+c)) * (4*Real.exp (-(c*a/4))) := by gcongr
    _ = _ := by ring

end
end Goldbach.Dyadic2k.HighModulus.R14.Order
end

/- Source module R14RegComplex

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14.Order
open Complex Filter Set R10Petersson

open scoped Topology
noncomputable section

private abbrev coordinateSnd := ContinuousLinearMap.snd ℝ ℝ ℝ
private abbrev coordinateFst := ContinuousLinearMap.fst ℝ ℝ ℝ
private theorem mode_separable_hasFDerivAt {f g : ℝ → ℂ} {u v : ℂ} {p : ℝ × ℝ}
    (hf : HasDerivAt f u p.1) (hg : HasDerivAt g v p.2) :
    HasFDerivAt (fun q : ℝ × ℝ => f q.1 * g q.2)
      (eisensteinCoordinateDifferential (u * g p.2) (f p.1 * v)) p := by
  have h₁ := hf.hasFDerivAt.comp p coordinateFst.hasFDerivAt
  have h₂ := hg.hasFDerivAt.comp p coordinateSnd.hasFDerivAt
  have he : eisensteinCoordinateDifferential (u * g p.2) (f p.1 * v) =
      f p.1 • (ContinuousLinearMap.toSpanSingleton ℝ v ∘SL coordinateSnd) +
        g p.2 • (ContinuousLinearMap.toSpanSingleton ℝ u ∘SL coordinateFst) := by
    apply ContinuousLinearMap.ext
    intro q
    change ((q.1 : ℂ) * (u * g p.2) + (q.2 : ℂ) * (f p.1 * v)) =
      f p.1 * ((q.2 : ℂ) * v) + g p.2 * ((q.1 : ℂ) * u)
    ring
  rw [he]
  exact h₁.mul h₂

def whMode (r : ℂ) (m : ℤ) (p : ℝ × ℝ) : ℂ :=
  BilateralLocal.Petersson.cuspPhase m p.1 * (W r (2 * Real.pi * (m.natAbs : ℝ)) p.2 : ℂ)

def whModeX (r : ℂ) (m : ℤ) (p : ℝ × ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * whMode r m p

def whModeY (r : ℂ) (m : ℤ) (p : ℝ × ℝ) : ℂ :=
  BilateralLocal.Petersson.cuspPhase m p.1 * (DW r (2 * Real.pi * (m.natAbs : ℝ)) p.2 : ℂ)

def whModeYY (r : ℂ) (m : ℤ) (p : ℝ × ℝ) : ℂ :=
  pot r (2 * Real.pi * (m.natAbs : ℝ)) p.2 *
    whMode r m p

private theorem mode_frequency_pos {m : ℤ} (hm : m ≠ 0) :
    0 < 2 * Real.pi * (m.natAbs : ℝ) := by
  have hn : 0 < (m.natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by simpa using hm)
  positivity

theorem whMode_hasFDerivAt (r : ℂ) {m : ℤ} (hm : m ≠ 0)
    {p : ℝ × ℝ} (hp : 0 < p.2) :
    HasFDerivAt (whMode r m)
      (eisensteinCoordinateDifferential (whModeX r m p) (whModeY r m p)) p := by
  let c := 2 * Real.pi * (m.natAbs : ℝ)
  have hW := W_deriv r (mode_frequency_pos hm) hp
  unfold whModeX whModeY whMode
  rw [← mul_assoc]
  exact mode_separable_hasFDerivAt (cuspPhase_hasDerivAt m p.1) hW

theorem whModeX_hasFDerivAt (r : ℂ) {m : ℤ} (hm : m ≠ 0)
    {p : ℝ × ℝ} (hp : 0 < p.2) :
    HasFDerivAt (whModeX r m)
      (eisensteinCoordinateDifferential
        ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * whModeX r m p)
        ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * whModeY r m p)) p := by
  let K : ℂ := 2 * (Real.pi : ℂ) * Complex.I * m
  have he : eisensteinCoordinateDifferential (K * whModeX r m p)
      (K * whModeY r m p) =
      K • eisensteinCoordinateDifferential (whModeX r m p) (whModeY r m p) := by
    apply ContinuousLinearMap.ext
    intro q
    simp only [eisensteinCoordinateDifferential_apply, Complex.real_smul, smul_apply, smul_eq_mul]
    ring
  change HasFDerivAt (fun q => K * whMode r m q)
    (eisensteinCoordinateDifferential (K * whModeX r m p)
      (K * whModeY r m p)) p
  rw [he]
  exact (whMode_hasFDerivAt r hm hp).const_mul K

theorem whModeY_hasFDerivAt (r : ℂ) {m : ℤ} (hm : m ≠ 0)
    {p : ℝ × ℝ} (hp : 0 < p.2) :
    HasFDerivAt (whModeY r m)
      (eisensteinCoordinateDifferential
        ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * whModeY r m p)
        (whModeYY r m p)) p := by
  let c := 2 * Real.pi * (m.natAbs : ℝ)
  have hW := DW_deriv' r (mode_frequency_pos hm) hp
  have hmY : whModeYY r m p =
      BilateralLocal.Petersson.cuspPhase m p.1 * (pot r c p.2 * W r c p.2) := by
    unfold whModeYY whMode
    change pot r c p.2 * (BilateralLocal.Petersson.cuspPhase m p.1 * W r c p.2) = _
    ring
  rw [hmY]
  unfold whModeY
  rw [← mul_assoc]
  exact mode_separable_hasFDerivAt (cuspPhase_hasDerivAt m p.1) hW

private theorem wh_frequency_sq (m : ℤ) :
    (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ^ 2 =
      -((2 * Real.pi * (m.natAbs : ℝ)) ^ 2 : ℝ) := by
  have habs : (m.natAbs : ℂ) ^ 2 = (m : ℂ) ^ 2 := by
    have h : (m.natAbs : ℤ) = m ∨ (m.natAbs : ℤ) = -m := by omega
    have hcast : (m.natAbs : ℂ) = (m : ℂ) ∨ (m.natAbs : ℂ) = -(m : ℂ) := by
      rcases h with hm | hm
      · left
        simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℂ)) hm
      · right
        simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z : ℂ)) hm
    rcases hcast with hm | hm
    · rw [hm]
    · rw [hm, neg_sq]
  push_cast
  simp only [mul_pow, Complex.I_sq, habs]
  ring

theorem wh_partial_eigen (r : ℂ) (m : ℤ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    -(p.2 : ℂ) ^ 2 *
      ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * whModeX r m p +
        whModeYY r m p) =
      (r*(1-r)) * whMode r m p := by
  unfold whModeX whModeYY pot
  rw [← mul_assoc, ← pow_two,wh_frequency_sq,Complex.ofReal_pow]
  have hp₀ : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp
  ring

set_option maxHeartbeats 500000 in
  
def whData (r : ℂ) (m : ℤ) (hm : m ≠ 0) :
    EisensteinCoordinateEigenData (r*(1-r)) := by
  let K : ℂ := 2 * (Real.pi : ℂ) * Complex.I * m
  let V := whMode r m
  let X := whModeX r m
  let Y := whModeY r m
  let YY := whModeYY r m
  let DV (p : ℝ × ℝ) := eisensteinCoordinateDifferential (X p) (Y p)
  let DX (p : ℝ × ℝ) := eisensteinCoordinateDifferential (K * X p) (K * Y p)
  let DY (p : ℝ × ℝ) := eisensteinCoordinateDifferential (K * Y p) (YY p)
  have hCX : ContinuousOn X {p | 0 < p.2} :=
    continuousOn_of_forall_continuousAt fun p hp => (whModeX_hasFDerivAt r hm hp).continuousAt
  have hCY : ContinuousOn Y {p | 0 < p.2} :=
    continuousOn_of_forall_continuousAt fun p hp => (whModeY_hasFDerivAt r hm hp).continuousAt
  have hCV : ContinuousOn V {p | 0 < p.2} :=
    continuousOn_of_forall_continuousAt fun p hp => (whMode_hasFDerivAt r hm hp).continuousAt
  have hCYY : ContinuousOn YY {p | 0 < p.2} := by
    let c : ℝ := 2 * Real.pi * (m.natAbs : ℝ)
    let A (p : ℝ × ℝ) := pot r c p.2
    have hA : ContinuousOn A {p | 0 < p.2} := by
      have hy : Continuous (fun p : ℝ × ℝ => (p.2:ℂ)^2) := by fun_prop
      have hd : ContinuousOn ((fun _ : ℝ × ℝ => r*(1-r)) / (fun p => (p.2:ℂ)^2)) {p | 0 < p.2} :=
        (continuousOn_const (c:=r*(1-r))).div hy.continuousOn
          (fun p hp => pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (show 0 < p.2 from hp).ne'))
      exact (continuousOn_const (c:=(c:ℂ)^2)).sub hd
    exact hA.mul hCV
  have hK : ContinuousOn (fun _ : ℝ × ℝ => K) {p | 0 < p.2} := continuousOn_const
  have hCDX : ContinuousOn DX {p | 0 < p.2} := by
    change ContinuousOn ((fun t : ℂ × ℂ => eisensteinCoordinateDifferential t.1 t.2) ∘
      (fun p => (K * X p, K * Y p))) _
    exact continuous_eisensteinCoordinateDifferential.comp_continuousOn ((hK.mul hCX).prodMk (hK.mul hCY))
  have hCDY : ContinuousOn DY {p | 0 < p.2} := by
    change ContinuousOn ((fun t : ℂ × ℂ => eisensteinCoordinateDifferential t.1 t.2) ∘
      (fun p => (K * Y p, YY p))) _
    exact continuous_eisensteinCoordinateDifferential.comp_continuousOn ((hK.mul hCY).prodMk hCYY)
  refine ⟨V, DV, DX, DY, hCDX, hCDY, fun _ hp => whMode_hasFDerivAt r hm hp, ?_, ?_, ?_⟩
  · intro p hp
    have hEq : (fun q => DV q (1, 0)) = X := by
      funext q
      simp [DV]
    rw [hEq]
    exact whModeX_hasFDerivAt r hm hp
  · intro p hp
    have hEq : (fun q => DV q (0, 1)) = Y := by
      funext q
      simp [DV]
    rw [hEq]
    exact whModeY_hasFDerivAt r hm hp
  · intro p hp
    simpa only [DX, DY, eisensteinCoordinateDifferential_apply, one_smul, zero_smul, zero_add, add_zero] using
      wh_partial_eigen r m hp

end
end Goldbach.Dyadic2k.HighModulus.R14.Order
end

/- Source module R14RegMajorant

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14.Order
open Set Filter R10Petersson

open scoped Topology
noncomputable section
set_option maxHeartbeats 350000 in
 
 
theorem whData_bound (r : ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (hm : m ≠ 0) (p : ℝ × ℝ), a ≤ p.2 →
      let c := 2 * Real.pi * (m.natAbs : ℝ)
      let g := C * (1 + c) ^ 2 * Real.exp (-(c * a / 4))
      let F := whData r m hm
      ‖F.value p‖ ≤ g ∧ ‖F.dValue p‖ ≤ g ∧ ‖F.dX p‖ ≤ g ∧ ‖F.dY p‖ ≤ g ∧ p.2 * ‖F.dValue p (0,1)‖ ≤ g := by
  let Q : ℝ := ‖r*(1-r)‖ / a ^ 2
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  obtain ⟨B, hB, hW⟩ := W_strip r ha
  refine ⟨B * (3 + Q), by positivity, fun m hm p hp => ?_⟩
  let c := 2 * Real.pi * (m.natAbs : ℝ)
  let K : ℂ := 2 * (Real.pi : ℂ) * Complex.I * m
  let E := Real.exp (-(c * a / 4))
  let F := whData r m hm
  let X := whModeX r m
  let Y := whModeY r m
  let YY := whModeYY r m
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hn : (1 : ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by simpa using hm)
  have hc : 1 ≤ c := by
    dsimp only [c]
    have hπ := le_mul_of_one_le_right (show 0 ≤ 2 * Real.pi by positivity) hn
    linarith [Real.pi_gt_three]
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hK : ‖K‖ = c := by
    have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
    simp only [K, norm_mul, Complex.norm_I, mul_one, htwo, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, ← Int.cast_abs,
      ← Int.natCast_natAbs, Int.cast_natCast, c]
  obtain ⟨hV, hY, hD⟩ := hW c p.2 hc hp
  have hv : ‖F.value p‖ ≤ B * E := by
    change ‖BilateralLocal.Petersson.cuspPhase m p.1 * (W r c p.2 : ℂ)‖ ≤ _
    simpa only [norm_mul, R10Petersson.cuspPhase_norm, one_mul] using hV
  have hy : ‖Y p‖ ≤ B * (1 + c) * E := by
    change ‖BilateralLocal.Petersson.cuspPhase m p.1 * (DW r c p.2 : ℂ)‖ ≤ _
    simpa only [norm_mul, R10Petersson.cuspPhase_norm, one_mul] using hY
  have hx : ‖X p‖ ≤ c * (B * E) := by
    change ‖K * F.value p‖ ≤ _
    rw [norm_mul, hK]
    exact mul_le_mul_of_nonneg_left hv hc₀
  have hA : ‖pot r c p.2‖ ≤ c ^ 2 + Q := by
    refine (norm_sub_le _ _).trans ?_
    have hyp := ha.trans_le hp
    rw [norm_pow,norm_div,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hc₀,
      Real.norm_of_nonneg hyp.le]
    exact add_le_add_right (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ ha.le hp 2)) (c ^ 2)
  have hyy : ‖YY p‖ ≤ (c ^ 2 + Q) * (B * E) := by
    change ‖pot r c p.2 * F.value p‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul hA hv (norm_nonneg _) (by positivity)
  have hT : 1 + c ≤ (1 + c) ^ 2 := by nlinarith
  have hsq : c ^ 2 ≤ (1 + c) ^ 2 := by nlinarith
  have h₁ : (1 : ℝ) ≤ (1 + c) ^ 2 := by linarith
  let Z := (1 + c) ^ 2 * (B * E)
  have hZ : 0 ≤ Z := by positivity
  have hv' : ‖F.value p‖ ≤ Z := hv.trans (by
    dsimp only [Z]
    exact le_mul_of_one_le_left (mul_nonneg hB hE) h₁)
  have hx' : ‖X p‖ ≤ Z := hx.trans (by
    exact mul_le_mul_of_nonneg_right (by linarith : c ≤ (1 + c) ^ 2) (mul_nonneg hB hE))
  have hy' : ‖Y p‖ ≤ Z := hy.trans (by
    rw [show B * (1 + c) * E = (1 + c) * (B * E) by ring]
    exact mul_le_mul_of_nonneg_right hT (mul_nonneg hB hE))
  have hkx : ‖K * X p‖ ≤ Z := by
    rw [norm_mul, hK]
    exact (mul_le_mul_of_nonneg_left hx hc₀).trans (by
      rw [show c * (c * (B * E)) = c ^ 2 * (B * E) by ring]
      exact mul_le_mul_of_nonneg_right hsq (mul_nonneg hB hE))
  have hky : ‖K * Y p‖ ≤ Z := by
    rw [norm_mul, hK]
    exact (mul_le_mul_of_nonneg_left hy hc₀).trans (by
      rw [show c * (B * (1 + c) * E) = (c * (1 + c)) * (B * E) by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith : c * (1 + c) ≤ (1 + c) ^ 2) (mul_nonneg hB hE))
  have hyy' : ‖YY p‖ ≤ (1 + Q) * Z := hyy.trans (by
    dsimp only [Z]
    rw [← mul_assoc (1 + Q) ((1 + c) ^ 2) (B * E)]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB hE)
    have hq := mul_le_mul_of_nonneg_left h₁ hQ
    nlinarith only [hsq, hq])
  have HG : (3 + Q) * Z = B * (3 + Q) * (1 + c) ^ 2 * E := by dsimp only [Z]; ring
  change ‖F.value p‖ ≤ _ ∧ ‖F.dValue p‖ ≤ _ ∧ ‖F.dX p‖ ≤ _ ∧ ‖F.dY p‖ ≤ _ ∧ _
  rw [← HG]
  refine ⟨hv'.trans (le_mul_of_one_le_left hZ (by linarith)), ?_, ?_, ?_, ?_⟩
  · change ‖eisensteinCoordinateDifferential (X p) (Y p)‖ ≤ _
    exact (norm_eisensteinCoordinateDifferential_le _ _).trans (by nlinarith only [hx', hy', hZ, mul_nonneg hQ hZ])
  · change ‖eisensteinCoordinateDifferential (K * X p) (K * Y p)‖ ≤ _
    exact (norm_eisensteinCoordinateDifferential_le _ _).trans (by nlinarith only [hkx, hky, hZ, mul_nonneg hQ hZ])
  · change ‖eisensteinCoordinateDifferential (K * Y p) (YY p)‖ ≤ _
    exact (norm_eisensteinCoordinateDifferential_le _ _).trans (by nlinarith only [hky, hyy', hZ])
  · have hvy : F.dValue p (0,1) = Y p := by
      change (0:ℝ) • X p + (1:ℝ) • Y p = _
      rw [zero_smul,one_smul,zero_add]
    rw [hvy]
    have hyA : p.2 * ‖Y p‖ ≤ B * (1+c) * E := by
      change p.2 * ‖BilateralLocal.Petersson.cuspPhase m p.1 * DW r c p.2‖ ≤ _
      simpa only [norm_mul,R10Petersson.cuspPhase_norm,one_mul] using hD
    apply hyA.trans
    apply le_trans _ (le_mul_of_one_le_left hZ (by linarith : 1 ≤ 3+Q))
    dsimp only [Z]
    rw [show B * (1+c) * E = (1+c) * (B*E) by ring]
    exact mul_le_mul_of_nonneg_right hT (mul_nonneg hB hE)

end
end Goldbach.Dyadic2k.HighModulus.R14.Order
end

/- Source module R14RegSeries

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14.Order
open Set Filter R10Petersson

open scoped Topology UpperHalfPlane
noncomputable section
variable {N : ℕ} [NeZero N]

def amp (Φ : Weight N) (s : ℂ) (p : Index) :=
  factor Φ s p * (Real.sqrt N:ℂ)

def datum (Φ : Weight N) (s : ℂ) (p : Index) : EisensteinCoordinateEigenData (s*(1-s)) :=
  (whData s (rowIndex p) (row_ne p)).constMul (amp Φ s p)

theorem datum_value (Φ : Weight N) (z : ℍ) (s : ℂ) (p : Index) :
    (datum Φ s p).value (z.re / N,z.im / N) = mode Φ z s p := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hx : 2 * Real.pi * ((rowIndex p).natAbs:ℝ) * (z.im / N) =
      2 * Real.pi * freq N p * z.im := by rw [row_size];unfold freq size;ring
  have hs : Real.sqrt N * Real.sqrt (z.im / N) = Real.sqrt z.im := by
    rw [← Real.sqrt_mul hN.le,mul_div_cancel₀ _ hN.ne']
  change amp Φ s p * (BilateralLocal.Petersson.cuspPhase (rowIndex p) (z.re/N) *
    W s (2*Real.pi*(rowIndex p).natAbs) (z.im/N)) = _
  rw [W,hx,mode,amp,root]
  have hsc := congrArg Complex.ofReal hs
  rw [Complex.ofReal_mul] at hsc
  rw [← hsc]
  change _ = _ * _ * K (s-1/2) (2*Real.pi*freq N p*z.im) * BilateralLocal.Petersson.cuspPhase (rowIndex p) (z.re/N)
  ring

theorem datum_bound (Φ : Weight N) (s : ℂ) (a : ℝ) (ha : 0 < a) :
    ∃ g : Index → ℝ, Summable g ∧ ∀ p q, a ≤ q.2 →
      ‖(datum Φ s p).value q‖ ≤ g p ∧ ‖(datum Φ s p).dValue q‖ ≤ g p ∧
      ‖(datum Φ s p).dX q‖ ≤ g p ∧ ‖(datum Φ s p).dY q‖ ≤ g p ∧
      q.2 * ‖(datum Φ s p).dValue q (0,1)‖ ≤ g p := by
  obtain ⟨B,hB,h⟩ := weight_bound Φ
  obtain ⟨C,hC,hc⟩ := whData_bound s ha
  obtain ⟨k,hk⟩ := exists_nat_gt ‖s-1/2‖
  let A := 2*B*(N:ℝ)^k*Real.sqrt N
  let D := A*C*(1+2*Real.pi)^2
  refine ⟨_,(power_sum (k+2) (half_pos (mul_pos Real.pi_pos ha))).mul_left D,fun p q hq => ?_⟩
  let F := whData s (rowIndex p) (row_ne p)
  let c := 2*Real.pi*size p
  let H := C * (1+c)^2 * Real.exp (-(c*a/4))
  have hm : ‖amp Φ s p‖ ≤ A * size p ^ k := by
    rw [amp,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (factor_bound h hk.le p) (Real.sqrt_nonneg _)).trans_eq
       (by unfold A;rw [mul_pow];ring)
  have hb : ‖amp Φ s p‖ * H ≤ D * (size p ^ (k+2) * Real.exp (-(Real.pi*a/2) * size p)) := by
    have hh := size_one p
    have hA : 0 ≤ A := by unfold A;positivity
    have ht' : c * a / 4 = Real.pi * a / 2 * size p := by unfold c;ring
    have ht'' : 0 < c := by unfold c; have := size_pos p; positivity
    have hq : 1+c ≤ (1+2*Real.pi)*size p := by unfold c;linarith
    have hp := size_pos p
    unfold H
    rw [ht', neg_mul]
    calc
      _ ≤ (A*size p^k)*(C * ((1+2*Real.pi)*size p)^2 *
          Real.exp (-(Real.pi*a/2*size p))) := by gcongr
      _ = _ := by unfold D;rw [pow_add];ring
  have hu := hc (rowIndex p) (row_ne p) q hq
  dsimp only at hu
  rw [row_size] at hu
  have aux (v : ℝ) (hv : v ≤ H) := (mul_le_mul_of_nonneg_left hv (norm_nonneg (amp Φ s p))).trans hb
  simp only [datum,EisensteinCoordinateEigenData.constMul,norm_mul,norm_smul,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  refine ⟨aux _ hu.1,aux _ hu.2.1,aux _ hu.2.2.1,aux _ hu.2.2.2.1,?_⟩
  rw [mul_left_comm]
  exact aux _ hu.2.2.2.2

def series (Φ : Weight N) (s : ℂ) : EisensteinCoordinateEigenData (s*(1-s)) :=
  EisensteinCoordinateEigenData.series (datum Φ s) (fun a ha => by
    obtain ⟨g,hg,h⟩ := datum_bound Φ s a ha
    exact ⟨g,hg,fun p q hq =>
      ⟨(h p q hq).1,(h p q hq).2.1,(h p q hq).2.2.1,(h p q hq).2.2.2.1⟩⟩)

theorem series_value (Φ : Weight N) (z : ℍ) (s : ℂ) :
    (series Φ s).value (z.re / N,z.im / N) = tail Φ z s :=
  tsum_congr (datum_value Φ z s)

end
end Goldbach.Dyadic2k.HighModulus.R14.Order
end

/- Source module R14RegFlux

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14
open Set Filter R9MS
open BilateralLocal.Petersson (upperFromCoordinates)
open scoped Topology UpperHalfPlane
noncomputable section
variable {N : ℕ} [NeZero N]

namespace Order

theorem series_uniform (Φ : Weight N) (t : ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℝ × ℝ), a ≤ q.2 →
      ‖(series Φ t).value q‖ ≤ C ∧ q.2 * ‖(series Φ t).dValue q (0,1)‖ ≤ C := by
  obtain ⟨g,hg,h⟩ := datum_bound Φ t a ha
  have hpos (p : Index) : 0 ≤ g p := (norm_nonneg _).trans (h p (0,a) le_rfl).1
  refine ⟨∑' p, g p, tsum_nonneg hpos,fun q hq => ?_⟩
  have hs : Summable (fun p => (datum Φ t p).dValue q) :=
    Summable.of_norm_bounded hg (fun p => (h p q hq).2.1)
  constructor
  · have hv : Summable (fun p => ‖(datum Φ t p).value q‖) :=
      hg.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => (h p q hq).1)
    exact (norm_tsum_le_tsum_norm hv).trans (hv.tsum_le_tsum (fun p => (h p q hq).1) hg)
  · have hD : (series Φ t).dValue q (0,1) = ∑' p, (datum Φ t p).dValue q (0,1) :=
      (ContinuousLinearMap.apply ℝ ℂ (0,1)).map_tsum hs
    rw [hD]
    have hv : Summable (fun p => ‖(datum Φ t p).dValue q (0,1)‖) :=
      ((ContinuousLinearMap.apply ℝ ℂ (0,1)).summable hs).norm
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hv) (ha.trans_le hq).le).trans ?_
    rw [← tsum_mul_left]
    exact (hv.mul_left q.2).tsum_le_tsum (fun p => (h p q hq).2.2.2.2) hg

theorem tail_coord (Φ : Weight N) (t : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    tail Φ (upperFromCoordinates (x,y)) t =
      (series Φ t).value (x/N,y/N) := by
  rw [← series_value,upperFromCoordinates,UpperHalfPlane.ofComplex_apply_of_im_pos (z:=⟨x,y⟩) hy]
  rfl

theorem tail_slope (Φ : Weight N) (t : ℂ) {w : ℝ} (hw : 0 < w) :
    ∃ C : ℝ, 0 ≤ C ∧ HeightBound Φ t w C := by
  have hN := Nat.cast_pos (α:=ℝ) |>.mpr (NeZero.pos N)
  let a := w/N
  have ha : 0 < a := div_pos hw hN
  obtain ⟨C,hC,h⟩ := series_uniform Φ t ha
  refine ⟨C,hC,fun x y hy => ?_⟩
  have hy₀ := zero_lt_one.trans_le hy
  let p (u : ℝ) : ℝ × ℝ := (x/N,a*u)
  have hp : a ≤ (p y).2 := le_mul_of_one_le_right ha.le hy
  obtain ⟨hv,hd⟩ := h (p y) hp
  have he (u : ℝ) (hu : 0 < u) :
      tail Φ (upperFromCoordinates (x,w*u)) t = (series Φ t).value (p u) := by
    rw [tail_coord _ _ _ (mul_pos hw hu)]
    unfold p a
    rw [div_mul_eq_mul_div]
  have hlin : HasDerivAt p (0,a) y := by
    refine (hasDerivAt_const (x:=y) (x/N)).prodMk ?_
    simpa only [id_eq,mul_one] using (hasDerivAt_id y).const_mul a
  have hD := ((series Φ t).hasFDerivAt_value (p y) (ha.trans_le hp)).comp_hasDerivAt y hlin
  refine ⟨(he y hy₀).symm ▸ hv,_,hD.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [Ioi_mem_nhds hy₀] with u hu
    exact he u hu
  · rw [show ((0,a):ℝ × ℝ) = a • (0,1) by ext <;> simp,map_smul,norm_smul,
       Real.norm_of_nonneg ha.le,le_div_iff₀ hy₀,mul_right_comm]
    exact hd
def rowData (Φ : Weight N) (t : ℂ) : EisensteinCoordinateEigenData (t*(1-t)) :=
  let A := (eisensteinPowerCoordinateData t _ rfl).constMul (inTerm Φ t)
  let B := (eisensteinPowerCoordinateData (1-t) (t*(1-t))
    (by rw [sub_sub_cancel,mul_comm])).constMul (outTerm Φ t)
  let C := (series Φ t).affine ((N:ℝ)⁻¹) 0 (by exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N)))
  (A.add B).add C

theorem rowData_value (Φ : Weight N) (t : ℂ) (p : ℝ × ℝ) (hp : 0 < p.2) :
    (rowData Φ t).value p = completed Φ (upperFromCoordinates p) t := by
  let z := upperFromCoordinates p
  have hx : z.re = p.1 := by
    unfold z upperFromCoordinates
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z:=⟨p.1,p.2⟩) hp]
    rfl
  have hy : z.im = p.2 := by
    unfold z upperFromCoordinates
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z:=⟨p.1,p.2⟩) hp]
    rfl
  change inTerm Φ t * (p.2:ℂ)^t +
    outTerm Φ t * (p.2:ℂ)^(1-t) +
    (series Φ t).value ((N:ℝ)⁻¹*p.1 + 0,(N:ℝ)⁻¹*p.2) = completed Φ z t
  rw [completed,←series_value,hx,hy,add_zero,←div_eq_inv_mul,←div_eq_inv_mul]

end Order

theorem completed_chart_at (Φ : Weight N) (s d : ℂ) :
    ContDiffOn ℝ 2 ((fun z => d * completed Φ z s) ∘ UpperHalfPlane.ofComplex)
        {z : ℂ | 0 < z.im} ∧
    ∀ z, cuspPositiveLaplacianAt (fun w => d * completed Φ w s) z =
      (s*(1-s))*(d * completed Φ z s) :=
  ((Order.rowData Φ s).constMul d).chart (F:=fun z => d * completed Φ z s)
    (fun p hp => congrArg (d * ·) (Order.rowData_value Φ s p hp))

theorem row_flux {Φ : Weight N} {s : ℂ} (h : Even Φ) (hi : Invariant Φ) (hs : 0 < s.im) (d : ℂ) :
    R14Flux.Test N s (fun z => d * completed Φ z s) (rowIn Φ d s) (rowOut Φ d s) := by
  have he := completed_chart_at Φ s d
  refine ⟨⟨row_invariant h hi hs d, he.1, he.2⟩,fun j => ?_⟩
  obtain ⟨C,hC,hb⟩ := Order.tail_slope (translate Φ (cuspRep j)) s (spanT_real j)
  exact ⟨_,rest_control h hi hs d j hC hb le_rfl⟩

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14FluxFrame

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14.Cusps.Frame
open R9MS R13Mass R14Flux
open R14Mellin (delta unit)
open scoped UpperHalfPlane MatrixGroups ComplexConjugate Classical
noncomputable section

variable {N : ℕ} [NeZero N] [Fintype (Label N)] (B : Frame N)

def enter (s : ℂ) (i : Label N) :=
  rowIn (weight (B.f i)) (factor (B.χ i) s)⁻¹ s

def leave (s : ℂ) (i : Label N) :=
  rowOut (weight (B.f i)) (factor (B.χ i) s)⁻¹ s

theorem leave_eq (i : Label N) (s : ℂ) (g : SL(2,ℤ)) (j : Mouth N)
    (hg : cusps N j = gamma0CuspAt N g) :
    B.leave s i j = B.outgoing i s g := by
  rw [←B.outgoing_equiv i s (show gamma0CuspAt N (cuspRep j) = _ from hg),leave,rowOut,
    outgoing,R14Mellin.width,R14Flux.width]
  simp

theorem enter_eq (i : Label N) {s : ℂ} (hs : 1/2 ≤ s.re) (hi : 0 < s.im) (j : Mouth N) :
    B.enter s i j = B.incoming i s (cusps N j) := by
  have he : s ≠ 1/2 := by intro he;rw [he] at hi;norm_num at hi
  change rowIn _ _ _ _ = B.incoming i s (gamma0CuspAt N (cuspRep j))
  rw [←B.in_eq _ i hs he,rowIn,R14Mellin.width,R14Flux.width]
  simp

theorem enter_mixed {s : ℂ} (hs : 1/2 ≤ s.re) (hi : 0 < s.im) (j k : Mouth N) :
    ∑ i, B.dual i s (cusps N j) * B.enter s i k = delta j k := by
  simp_rw [fun i => B.enter_eq i hs hi k]
  rw [B.mixed]
  simp [delta]

theorem enter_unitary {t : ℝ} (ht : 0<t) (j k : Mouth N) :
    ∑ i, conj (B.enter (unit t) i j) * B.enter (unit t) i k = delta j k := by
  have hs : (unit t).re = 1/2 := by simp [unit]
  have hi : 0 < (unit t).im := by simpa [unit] using ht
  have h := B.enter_mixed hs.ge hi j k
  simpa only [fun i => B.dual_eq i hs,fun i => B.enter_eq i hs.ge hi] using h

theorem leave_mixed (g : SL(2,ℤ)) (s : ℂ) :
    ∑ i, B.dual i s (gamma0CuspAt N g) * B.leave s i ((cusps N).symm (gamma0CuspAt N g)) =
      B.diag g s := by
  exact Finset.sum_congr rfl fun i _ => congrArg _ (B.leave_eq i s g _ ((cusps N).apply_symm_apply _))

variable (h : ∀ s : ℂ, 0<s.im → ∀ i, Test N s (B.std i s) (B.enter s i) (B.leave s i))
include h

theorem diag_growth_of_flux (g : SL(2,ℤ))
    (hc : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 2 → 1 ≤ s.im → B.diag g (conj s) = conj (B.diag g s)) :
    R14Mellin.Growth (B.diag g) 2 := by
  let j := (cusps N).symm (gamma0CuspAt N g)
  refine mixed_growth j (fun s i => B.dual i s (gamma0CuspAt N g)) h ?_
    (fun s _ _ _ => B.leave_mixed g s) hc
  intro s hs _ hi k
  have he := B.enter_mixed hs (by linarith) j k
  rw [show cusps N j = _ from (cusps N).apply_symm_apply _,show delta j k = delta k j by
    unfold delta; by_cases hjk : j = k; exact (by rw [hjk]); rw [if_neg hjk,if_neg (Ne.symm hjk)]] at he
  exact he

theorem std_incoming_of_flux (g : SL(2,ℤ)) :
    R14Mellin.Incoming (fun i t => B.incoming i (unit t) (gamma0CuspAt N g))
      (fun i t => B.outgoing i (unit t) g) (B.diag g) := by
  let _ : Fintype (Mouth N) := Fintype.ofFinite _
  let j := (cusps N).symm (gamma0CuspAt N g)
  have hj : cusps N j = gamma0CuspAt N g := (cusps N).apply_symm_apply _
  have hcard : Fintype.card (Label N) = Fintype.card (Mouth N) :=
    Fintype.card_congr (cusps N).symm
  have h' : R14Mellin.Incoming (fun i t => B.enter (unit t) i j)
      (fun i t => B.leave (unit t) i j) (B.diag g) := by
    apply R14Flux.incoming j h hcard (fun _ ht => B.enter_unitary ht)
    intro t ht
    have hs : (unit t).re = 1/2 := by simp [unit]
    have hi : 0 < (unit t).im := by simpa [unit] using ht
    simp_rw [fun i => B.enter_eq i hs.ge hi j,hj,←B.dual_eq _ hs]
    exact B.leave_mixed g (unit t)
  constructor
  · intro t ht
    have hs : 1/2 ≤ (unit t).re := by simp [unit]
    have hi : 0 < (unit t).im := by simpa [unit] using ht
    simpa only [fun i => B.enter_eq i hs hi j,hj] using h'.in_norm t ht
  · intro t ht
    simpa only [fun i => B.leave_eq i (unit t) g j hj] using h'.out_norm t ht
  · intro t ht
    have hs : (unit t).re = 1/2 := by simp [unit]
    simp_rw [←B.dual_eq _ hs]
    rfl

omit h in
theorem std_flux (s : ℂ) (hs : 0<s.im) (i : Label N) :
    Test N s (B.std i s) (B.enter s i) (B.leave s i) :=
  row_flux (weight_even _) (weight_inv _) hs _

omit h in
theorem diag_growth (g : SL(2,ℤ))
    (hc : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 2 → 1 ≤ s.im → B.diag g (conj s) = conj (B.diag g s)) :
    R14Mellin.Growth (B.diag g) 2 := B.diag_growth_of_flux B.std_flux g hc

omit h in
theorem std_incoming (g : SL(2,ℤ)) :
    R14Mellin.Incoming (fun i t => B.incoming i (unit t) (gamma0CuspAt N g))
      (fun i t => B.outgoing i (unit t) g) (B.diag g) := B.std_incoming_of_flux B.std_flux g

end
end Goldbach.Dyadic2k.HighModulus.R14.Cusps.Frame
end

/- Source module R14WaveChannel

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate MatrixGroups Topology
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
noncomputable section
namespace R14
namespace Cusps
open R13Mass Matrix
variable {N : ℕ} 
variable [NeZero N] [Fintype (Label N)]
open scoped Classical
namespace Frame
variable (B : Frame N)

open R14Mellin
variable (g : SL(2,ℤ))

theorem scatt_unit {t : ℝ} (ht : t ≠ 0) :
    B.scatt g (R14Mellin.unit t) = B.diag g (R14Mellin.unit t) := by
  apply B.scatt_eq
  all_goals intro h; have he := congrArg Complex.im h; simp [R14Mellin.unit] at he; contradiction

theorem weak_diag : WeakDiagonal N g (B.scatt g) (B.regular g 1) := by
  refine ⟨B.scatt_pole g,B.regular_cap g,?_,?_,?_⟩
  · obtain ⟨C,n,hC,h⟩ := B.diag_growth g
      (fun s hr _ hi => B.diag_conj g (B.analytic_diag g) hr (by linarith))
    refine ⟨C,n,hC,fun s hr hs hi => ?_⟩
    have he : s.im ≠ 0 := by intro e; rw [e,abs_zero] at hi;linarith
    have hx : B.scatt g s = B.diag g s := by
      apply B.scatt_eq
      all_goals intro e; apply he; rw [e];norm_num
    rw [hx]
    exact h s hr hs hi
  · intro t ht
    rw [B.scatt_unit g ht.ne',B.scatt_unit g (neg_ne_zero.mpr ht.ne'),← conj_unit]
    exact B.diag_conj g (B.analytic_diag g) (by simp [R14Mellin.unit]) (by simpa [R14Mellin.unit] using ht)
  · intro t y hy
    have hx : B.scatt g (line 2 t) = B.diag g (line 2 t) := by
      apply B.scatt_eq
      all_goals intro h; have he := congrArg Complex.re h; norm_num at he
    rw [hx]
    exact B.diag_initial g (by simp) hy

theorem scatt_incoming :
    Incoming (fun i t => B.incoming i (R14Mellin.unit t) (gamma0CuspAt N g))
      (fun i t => B.outgoing i (R14Mellin.unit t) g) (B.scatt g) := by
  have h := B.std_incoming g
  refine ⟨h.in_norm,h.out_norm,fun t ht => ?_⟩
  rw [B.scatt_unit g ht.ne']
  exact h.pair t ht

theorem weak_channel (hN : Odd N) : WeakChannel N B.wave := by
  refine ⟨B.wave_meas,fun i t ht => (B.wave_base hN i t ht).regular.1,?_,?_⟩
  · intro i t ht
    rintro ⟨_,a,ha,rfl⟩ z
    exact (B.wave_base hN i t ht).regular.2 a ha z
  · intro A
    exact ⟨_,_,_,_,B.weak_diag A,B.scatt_incoming A,fun i _ ht _ hy => B.wave_mean i A ht hy⟩

end Frame
end Cusps
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14MellinWeakPair

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open Filter MeasureTheory Set R13Mass
open BilateralLocal.Petersson (levelMeasure)
open scoped Topology ContDiff ComplexConjugate UpperHalfPlane MatrixGroups
noncomputable section

variable {N : ℕ} [NeZero N] {A : SL(2, ℤ)} {φ : ℂ → ℂ} {V W : ℝ → ℂ}
    {R : ℂ} (h : WeakDiagonal N A φ R) (hV : Test V) (hW : Test W)

include h in
theorem WeakDiagonal.regular : Regular (fun _ _ : Unit => φ) R :=
  ⟨fun _ _ => h.pole,fun _ _ => h.growth⟩

include h in
theorem WeakDiagonal.continuous_right : Continuous (fun t => φ (line 2 t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hn : line 2 t ≠ 1 := fun he => by simpa using congrArg Complex.re he
  have hl : Continuous (line 2) := by unfold line; fun_prop
  exact (h.pole.cont _ (by norm_num) hn).comp (hl.continuousAt (x:=t))

include h hV in
theorem WeakDiagonal.integrable_right :
    Integrable (fun t => M V (line 2 t) * φ (line 2 t)) := by
  obtain ⟨B,m,hB,hE⟩ := h.growth
  obtain ⟨C,hC,hM⟩ := hV.rapid 2 2 (m+2)
  have hl : Continuous (line 2) := by unfold line; fun_prop
  apply continuous_integrable_of_quadratic_decay
    ((hV.diff.continuous.comp hl).mul h.continuous_right) (mul_nonneg hC hB)
  intro t ht
  have h₁ : ‖M V (line 2 t)‖ ≤ C / |t|^(m+2) := by
    simpa using hM (line 2 t) (by simp) (by simp) (by simpa)
  have h₂ : ‖φ (line 2 t)‖ ≤ B * |t|^m := by
    simpa using hE (line 2 t) (by norm_num) (by simp) (by simpa)
  rw [Pi.mul_apply,Function.comp_apply,norm_mul]
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans_eq ?_
  have hp : 0 < |t| := zero_lt_one.trans_le ht
  rw [pow_add,sq_abs]
  field_simp [hp.ne',abs_ne_zero.mp hp.ne']

include h hV hW in
theorem WeakDiagonal.swap :
    Integrable (Function.uncurry (initialKernel φ V W)) (volume.prod (volume.restrict (Ioi 0))) := by
  have hl : Continuous (line 2) := by unfold line; fun_prop
  have h₁ := hW.conjugate.integrable_mode (hV.integrable 2) hl 2 (fun t => line_re _ _)
  have h₂ := hW.conjugate.integrable_mode (h.integrable_right hV) ((continuous_const (y:=(1:ℂ))).sub hl)
    (-1) (fun t => by norm_num)
  apply (h₁.add h₂).congr
  filter_upwards with p
  simp only [Function.uncurry,initialKernel,Pi.add_apply,Pi.sub_apply,mul_add,mul_assoc]

include h hV in
theorem WeakDiagonal.initialKernel_period (W : ℝ → ℂ) {y : ℝ} (hy : 0 < y) :
    (1/(2*Real.pi)) • (∫ t, initialKernel φ V W t y) =
      (y^2)⁻¹ • (mean N A (P N A V) y * conj (W y)) := by
  rw [P_mean N A hV hy]
  simp_rw [h.initial _ _ hy]
  rw [← integral_smul,← integral_smul,← integral_mul_const,← integral_smul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [initialKernel,mode,Complex.real_smul]
  ring

include h hV hW in
theorem WeakDiagonal.initial_pair :
    R13.coeff N (P N A V) (P N A W) =
      (1/(2*Real.pi)) • ∫ t, pairKernel (fun _ _ : Unit => φ) () () V W (line 2 t) := by
  have hc : R13.coeff N (P N A V) (P N A W) = conj (R13.coeff N (P N A W) (P N A V)) := by
    rw [R13.coeff,R13.coeff,← integral_conj]
    simp only [map_mul,starRingEnd_self_apply,mul_comm]
  rw [hc,P_unfold N A hW (continuous_P N A hV) (P_invariant N A V),← integral_conj]
  simp_rw [← initialKernel_height (φ:=φ) (V:=V) hW]
  rw [integral_integral_swap (h.swap hV hW),← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [h.initialKernel_period hV W hy]
  simp [Complex.real_smul,mul_comm]

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14MellinWeakNorm

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open Filter MeasureTheory Set R13Mass
open BilateralLocal.Petersson (levelMeasure)
open scoped Topology ContDiff ComplexConjugate UpperHalfPlane MatrixGroups
noncomputable section

variable {C : Type} [Fintype C] {φ : ℂ → ℂ} {u v : C → ℝ → ℂ} {V : ℝ → ℂ}
    {N : ℕ} [NeZero N] {A : SL(2, ℤ)} (h : Incoming u v φ) {R : ℂ} (hd : WeakDiagonal N A φ R)

include h hd in
theorem Incoming.weak_fold (V : ℝ → ℂ) {t : ℝ} (ht : 0 < t) :
    ∑ i, channelAmp V t (u i t) (v i t) * conj (channelAmp V t (u i t) (v i t)) =
      (1/(2*Real.pi)) • (diag φ V t + diag φ V (-t)) := by
  let x := M V (unit t)
  let y := M V (unit (-t))
  let c := (scale:ℂ)
  have h₁ : ∑ i, conj (v i t) * u i t = conj (φ (unit t)) := by
    rw [← h.pair t ht,map_sum]
    simp only [map_mul,starRingEnd_self_apply,mul_comm]
  have hj (i) : channelAmp V t (u i t) (v i t) * conj (channelAmp V t (u i t) (v i t)) =
      (conj (u i t) * u i t) * ((c*c) * x * conj x) +
      (conj (v i t) * v i t) * ((c*c) * y * conj y) +
      (conj (u i t) * v i t) * ((c*c) * x * conj y) +
      (conj (v i t) * u i t) * ((c*c) * y * conj x) := by
    simp only [channelAmp,x,y,c,map_add,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    ring
  have he : c*c = ((1/(2*Real.pi) : ℝ):ℂ) := by rw [← scale_sq,Complex.ofReal_mul]
  simp_rw [hj,Finset.sum_add_distrib,← Finset.sum_mul]
  rw [h.in_norm t ht,h.out_norm t ht,h.pair t ht,h₁,he]
  simp only [diag,pair_unit,delta,ite_true,hd.reflection t ht,neg_neg,x,y,Complex.real_smul]
  ring

include hd in
theorem WeakDiagonal.diag_integrable (hV : Test V) : Integrable (diag φ V) :=
  (hd.regular.pair_pole () () hV hV).vertical (hd.regular.pair_decay () () hV hV)
    le_rfl (by norm_num) (by norm_num)

include h hd in
theorem Incoming.weak_energy (hV : Test V) {F : C → ℝ → ℍ → ℂ}
    (hm : ∀ i, Measurable (Function.uncurry (F i)))
    (hc : ∀ i t, 0 < t → Continuous (F i t))
    (hi : ∀ i t, 0 < t → ∀ (g : Gamma0Perm N) z, F i t (g • z) = F i t z)
    (he : ∀ i t, 0 < t → ∀ y : ℝ, 0 < y → mean N A (F i t) y =
      (scale:ℂ) * (u i t * (y:ℂ)^unit t + v i t * (y:ℂ)^(1-unit t))) :
    (1/(2*Real.pi)) • (∫ t, diag φ V t) =
      ∑ i, ∫ t in Ioi (0:ℝ), R13.coeff N (P N A V) (F i t) *
        conj (R13.coeff N (P N A V) (F i t)) := by
  let x (i : C) (t : ℝ) := R13.coeff N (P N A V) (F i t)
  let K (t : ℝ) := (1/(2*Real.pi)) • (diag φ V t + diag φ V (-t))
  have hK (t : ℝ) (ht : 0 < t) : ∑ i, x i t * conj (x i t) = K t := by
    have hx (i) := channel_coeff hV N A (hc i t ht) (hi i t ht) (he i t ht)
    simp_rw [x,hx]
    exact h.weak_fold hd V ht
  have hdg := hd.diag_integrable hV
  have hI : Integrable K := (hdg.add hdg.comp_neg).smul (1/(2*Real.pi))
  have hu (i) : IntegrableOn (fun t => x i t * conj (x i t)) (Ioi (0:ℝ)) := by
    have hx : Measurable (x i) := R13.coeff_measurable N (hm i) (continuous_P N A hV).measurable
    apply hI.norm.integrableOn.mono' (hx.mul (Complex.continuous_conj.measurable.comp hx)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← hK t ht]
    exact norm_one_square_le (fun j => x j t) i
  rw [fold_integral hdg,← integral_smul,← integral_finsetSum Finset.univ (fun i _ => hu i)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (hK t ht).symm
variable {N : ℕ} [NeZero N] {C : Type} [Fintype C] {F : C → ℝ → ℍ → ℂ}

theorem WeakChannel.P_energy (h : WeakChannel N F) (A : SL(2, ℤ)) {V : ℝ → ℂ} (hV : Test V) :
    ∃ R : ℂ, R.re * (levelMeasure N).real univ ≤ 1 ∧
    (∫ z, P N A V z * conj (P N A V z) ∂levelMeasure N) =
      (∫ z, P N A V z ∂levelMeasure N) * R *
        conj (∫ z, P N A V z ∂levelMeasure N) +
      ∑ i : C, ∫ t in Ioi (0:ℝ), R13.coeff N (P N A V) (F i t) *
        conj (R13.coeff N (P N A V) (F i t)) := by
  obtain ⟨φ,u,v,R,hd,hu,he⟩ := h.at_cusp A
  have hpair := hd.initial_pair hV hV
  have henergy := hu.weak_energy hd hV h.measurable h.continuous h.invariant he
  rw [hd.regular.pair_shift () () hV hV] at hpair
  refine ⟨R,hd.cap,hpair.trans ?_⟩
  rw [← henergy,P_integral hV N A]
  congr 1
  ring

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14MellinWeakHilbert

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open Filter MeasureTheory Set R13Mass R13
open BilateralLocal.Petersson (levelMeasure)
open scoped Topology ContDiff ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace
noncomputable section

theorem weak_hilbert {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : E) (J : H →ₗᵢ[ℂ] E) (h₃ : ∀ U, ⟪J U,v⟫_ℂ = 0)
    (P : E) (R : ℂ) (hR : R.re * (⟪v,v⟫_ℂ).re ≤ 1)
    (h : ⟪P,P⟫_ℂ = ⟪v,P⟫_ℂ * R * ⟪P,v⟫_ℂ +
      ⟪J.toContinuousLinearMap.adjoint P,J.toContinuousLinearMap.adjoint P⟫_ℂ) :
    ⟪P,P⟫_ℂ = unitPart v P * ⟪P,v⟫_ℂ +
      ⟪J.toContinuousLinearMap.adjoint P,J.toContinuousLinearMap.adjoint P⟫_ℂ := by
  by_cases hv₀ : v = 0
  · simpa [hv₀] using h
  let U := J.toContinuousLinearMap.adjoint P
  let D := P - (unitPart v P • v + J U)
  have hv : ⟪v,D⟫_ℂ = 0 := by
    unfold D
    rw [inner_sub_right,inner_add_right,inner_smul_right,unit_inner,
      inner_eq_zero_symm.mp (h₃ U),add_zero,sub_self]
  have hu : ⟪J U,D⟫_ℂ = 0 := by
    unfold D
    rw [inner_sub_right,inner_add_right,inner_smul_right,h₃,mul_zero,zero_add,J.inner_map_map]
    exact sub_eq_zero.mpr (J.toContinuousLinearMap.adjoint_inner_right U P).symm
  have ht : ⟪P,J U⟫_ℂ = ⟪U,U⟫_ℂ := (J.toContinuousLinearMap.adjoint_inner_left U P).symm
  have hd : ⟪D,D⟫_ℂ = ⟪P,P⟫_ℂ - (unitPart v P * ⟪P,v⟫_ℂ + ⟪U,U⟫_ℂ) := by
    change ⟪P-(unitPart v P • v + J U),D⟫_ℂ = _
    rw [inner_sub_left,inner_add_left,inner_smul_left,hu,hv,mul_zero,add_zero,sub_zero]
    unfold D
    rw [inner_sub_right,inner_add_right,inner_smul_right,ht]
  have hnorm (w : E) : ⟪w,w⟫_ℂ = ((‖w‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  have hreal : R.re ≤ (‖v‖^2)⁻¹ := by
    rw [hnorm,Complex.ofReal_re] at hR
    rw [←one_div]
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hv₀) 2)).mpr hR
  have he : ⟪D,D⟫_ℂ = (Complex.normSq ⟪v,P⟫_ℂ:ℂ) * (R - ((‖v‖^2)⁻¹:ℝ)) := by
    rw [hd,h,unitPart,hnorm v,←Complex.mul_conj,inner_conj_symm,Complex.ofReal_inv]
    unfold U
    ring
  have hz : ⟪D,D⟫_ℂ = 0 := by
    have he' := congrArg Complex.re he
    rw [hnorm,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,Complex.sub_re,Complex.ofReal_re] at he'
    have hD := le_antisymm (he'.trans_le (mul_nonpos_of_nonneg_of_nonpos
      (Complex.normSq_nonneg _) (sub_nonpos.mpr hreal))) (sq_nonneg _)
    rw [hnorm,hD,Complex.ofReal_zero]
  exact sub_eq_zero.mp (hd.symm.trans hz)

variable {N : ℕ} [NeZero N] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {F : Ω → ℍ → ℂ}

set_option maxHeartbeats 290000 in
theorem energy_eq (J : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (levelMeasure N))
    (hJ : ∀ G : ℍ → ℂ, Measurable G → (∃ A : ℝ, ∀ z, ‖G z‖ ≤ A) →
      ∀ P : Lp ℂ 2 (levelMeasure N), (P : ℍ → ℂ) =ᵐ[levelMeasure N] G →
      (J.toContinuousLinearMap.adjoint P : Ω → ℂ) =ᵐ[ν] fun i => coeff N G (F i))
    (h₃ : ∀ U, ⟪J U,oneVec N⟫_ℂ = 0)
    {G : ℍ → ℂ} (hm : Measurable G) (hb : ∃ A : ℝ, ∀ z, ‖G z‖ ≤ A)
    (ht : MemLp G 2 (levelMeasure N)) (R : ℂ) (hr : R.re * (levelMeasure N).real univ ≤ 1)
    (h : (∫ z, G z * conj (G z) ∂levelMeasure N) =
      (∫ z, G z ∂levelMeasure N) * R * conj (∫ z, G z ∂levelMeasure N) +
      ∫ i, coeff N G (F i) * conj (coeff N G (F i)) ∂ν) :
    (∫ z, G z * conj (G z) ∂levelMeasure N) =
      (∫ z, G z ∂levelMeasure N) / ((levelMeasure N).real univ : ℂ) *
        conj (∫ z, G z ∂levelMeasure N) +
      ∫ i, coeff N G (F i) * conj (coeff N G (F i)) ∂ν := by
  let Q := ht.toLp G
  have hn : (Q : ℍ → ℂ) =ᵐ[levelMeasure N] G := ht.coeFn_toLp
  have he := hJ G hm hb Q hn
  have h₁ : ⟪oneVec N,Q⟫_ℂ = ∫ z, G z ∂levelMeasure N :=
    (const_inner _).trans (integral_congr_ae hn)
  have h₂ : ⟪Q,oneVec N⟫_ℂ = conj (∫ z, G z ∂levelMeasure N) :=
    (inner_conj_symm _ _).symm.trans (congrArg _ h₁)
  have hv : (⟪oneVec N,oneVec N⟫_ℂ).re = (levelMeasure N).real univ := by
    rw [const_inner,integral_congr_ae (oneVec_ae N),integral_const,Complex.real_smul,mul_one,
      Complex.ofReal_re]
  let v : Lp ℂ 2 (levelMeasure N) := oneVec N
  have hv' : (⟪v,v⟫_ℂ).re = (levelMeasure N).real univ := hv
  have eq := weak_hilbert v J h₃ Q R (by rw [hv'];exact hr)
  erw [energy_aux hn,h₁,h₂,energy_aux he,const_part ht] at eq
  exact eq h

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14MellinWeakEnd

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Filter MeasureTheory Set R13Mass R13
open BilateralLocal.Petersson (levelMeasure)
open scoped Topology ContDiff ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace
noncomputable section

namespace R14Mellin
variable {r s : ℕ} [NeZero (r*s)] {b d : ℤ} {hr' : (r:ℤ) ≠ 0}
  {hw : (r:ℤ)*1*d-(s:ℤ)*b*1=1}

set_option maxHeartbeats 1200000 in
theorem WeakChannel.energy (W : Waves hr' hw) (hr : Odd r) (hs : Odd s)
    (h : let _ := W.finiteC; WeakChannel (r*s) W.F) :
    let _ := W.finiteC; ChannelEnergy (r*s) W.F := by
  let _ := W.finiteC
  have h' : WeakChannel (r*s) W.F := h
  let M := W.maass hr hs
  have he : |(1:ℤ)| = 1 := by norm_num
  let S := M.system hr hs he
  let _ := S.mΩ
  obtain ⟨J,_,hJ⟩ := realize_cont S (M.pair hr hs he)
  have hO : OrthWaves S := orth_waves W hr hs he
  obtain ⟨_,hv⟩ := hO J hJ
  change ChannelEnergy (r*s) W.F
  intro A V hV l u hl ht
  have hV' : Test V := ⟨hV,l,u,hl,ht⟩
  have hw := width_pos (r*s) A
  have hsc : Test (fun y => V (y * width (r*s) A)) := by
    simpa only [div_inv_eq_mul] using hV'.rescale (inv_pos.mpr hw)
  obtain ⟨R,hrR,hR⟩ := h'.P_energy A hsc
  rw [P_rescale] at hR
  let G := incompleteEisensteinAtCusp (r*s) A V
  have hm : Measurable G := (continuous_incompleteEisensteinAtCusp (r*s) A hV.continuous hl ht).measurable
  have hb := test_bounded (r*s) A hV.continuous hl ht
  have hm' := memLp_incompleteEisensteinAtCusp (r*s) A hV.continuous hl ht
  have ha := integral_wave_axis M hr hs he G hm hb
  have hh := hR.trans (congrArg (_ + ·) ha.symm)
  exact (energy_eq J hJ hv hm hb hm' R hrR hh).trans (congrArg (_ + ·) ha)
end R14Mellin

namespace R14

def WeakChannels : Prop :=
  ∀ r s : ℕ, Odd r → Odd s → r.Coprime s → ∀ [NeZero (r*s)],
    ∃ (b d : ℤ) (hr' : (r:ℤ) ≠ 0) (hw : (r:ℤ)*1*d-(s:ℤ)*b*1=1)
      (V : Waves hr' hw), let _ := V.finiteC
      R14Mellin.WeakChannel (r*s) V.F

theorem WeakChannels.tests (h : WeakChannels) : R13.Tests := by
  intro r s hr hs hc h0
  obtain ⟨b,d,hr',hw,V,hV⟩ := h r s hr hs hc
  exact ⟨b,d,hr',hw,V,R14Mellin.WeakChannel.energy V hr hs hV⟩

end R14

theorem frozen_of_weak_scattering (hl : R13Transfer) (ht : R14.WeakChannels) : Frozen :=
  frozen_of_test_energy hl ht.tests

theorem frozen_of_weak_scattering_local (hl : R9Local) (ht : R14.WeakChannels) : Frozen :=
  frozen_of_test_energy_local hl ht.tests

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14Resolution

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate MatrixGroups Topology
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
noncomputable section
namespace R14
open Cusps

theorem weak_channels : WeakChannels := by
  intro r s hr hs hc h0
  have hr' : (r:ℤ) ≠ 0 := by exact_mod_cast hr.pos.ne'
  obtain ⟨d,b,hb⟩ := (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc) :
    IsCoprime (r:ℤ) (s:ℤ))
  have hw : (r:ℤ)*1*d-(s:ℤ)*(-b)*1=1 := by linear_combination hb
  let _ : Fintype (R9MS.Mouth (r*s)) := Fintype.ofFinite _
  let _ := Fintype.ofEquiv _ (R14Flux.cusps (r*s))
  obtain ⟨B⟩ := exists_frame (N:=r*s)
  refine ⟨-b,d,hr',hw,?_⟩
  exact B.waves hr' hw (hr.mul hs) (fun _ _ F => R14Mellin.WeakChannel (r*s) F)
    (B.weak_channel (hr.mul hs))

theorem completeness_tests : R13.Tests := weak_channels.tests
theorem wave_resolution : R13.WaveInputs := completeness_tests.waves

end R14

theorem frozen_of_local_bounds (hl : R9Local) : Frozen :=
  frozen_of_wave_resolution_local hl R14.wave_resolution

theorem frozen_of_lift (hl : R13Transfer) : Frozen :=
  frozen_of_local_bounds (r13_local_of_transfer hl)
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R15SpecTrace

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

set_option maxHeartbeats 1400000 in
theorem r15_classical_quarter : R15ClassicalTrace := by
  intro r s hr hs hc ε he h0
  obtain ⟨b,d,hr',hw,V,hV⟩ := R14.wave_resolution r s hr hs hc
  let M := V.maass hr hs
  let D := M.system hr hs he
  have hP := M.pair hr hs he
  have hAx : ∀ k, R12SpecDecay k → R13.Coefficients D k := fun _ hk => R13Spec.waves V hr hs he hk
  have hh : R11Horizontal D hr.pos := by
    intro P hp m n hm hn
    have hK := R13.restore D P hP (hV ε he)
      (R13.mass_of_coefficients D hP hAx P hp) (hAx _ (r12_spec_decay P ε))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h := R12.Pretrace.scaled_eq D _ (r11_kcont P ε) hP hK hm hn hu
    exact (D.projection P he hm hn hu).symm.trans (h.symm.trans
      (R12.scaled_orbit hr.pos (s:=s) (b:=M.b) (d:=M.d) (by simpa using M.hw) P hp ε hm hn hu))
  exact D.classicalQuarter hr hs hc he (V.spectrum_quarter hr hs) hP (fun _ => M.complete hr hs he) hh

theorem r15_classical : R7ClassicalTrace := r15_classical_quarter.classical

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R15LocalGrowth

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open Filter BilateralLocal
open scoped Topology
noncomputable section

private theorem heckePrimePower_step_lower {z : ℝ} (hz : 0 < z) (n : ℕ) :
    z * heckePrimePower (z + z⁻¹) n ≤ heckePrimePower (z + z⁻¹) (n + 1) := by
  induction n with
  | zero =>
    simp only [heckePrimePower, mul_one]
    linarith [inv_pos.mpr hz]
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hz.le)
    rw [← mul_assoc, inv_mul_cancel₀ hz.ne', one_mul] at h
    change z * heckePrimePower (z + z⁻¹) (n + 1) ≤
      (z + z⁻¹) * heckePrimePower (z + z⁻¹) (n + 1) - heckePrimePower (z + z⁻¹) n
    linarith only [h]

 
 
theorem heckePrimePower_satake_lower {z : ℝ} (hz : 0 < z) (n : ℕ) :
    z ^ n ≤ heckePrimePower (z + z⁻¹) n := by
  induction n with
  | zero => simp [heckePrimePower]
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih hz.le).trans (heckePrimePower_step_lower hz n)

theorem heckePrimePower_neg (t : ℝ) (n : ℕ) :
    heckePrimePower (-t) n = (-1 : ℝ) ^ n * heckePrimePower t n := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [heckePrimePower, pow_zero, one_mul]
  | one => simp only [heckePrimePower, pow_one, neg_one_mul]
  | more n ih₀ ih₁ =>
    rw [heckePrimePower, heckePrimePower, ih₀, ih₁]
    simp only [pow_succ (-1 : ℝ)]
    ring

theorem abs_heckePrimePower_abs (t : ℝ) (n : ℕ) :
    |heckePrimePower |t| n| = |heckePrimePower t n| := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg (lt_of_not_ge ht), heckePrimePower_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem abs_le_of_heckePrimePower_sq_bound {ell R C : ℝ} (hR : 1 ≤ R)
    (h : ∀ k : ℕ, |heckePrimePower ell k| ^ 2 ≤ C * (R ^ 2) ^ k) :
    |ell| ≤ R + R⁻¹ := by
  by_contra! hell
  let L := |ell|
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hL₂ : 2 < L := by
    have h := sq_nonneg (R - 1)
    have h' : 2 * R ≤ R ^ 2 + 1 := by nlinarith
    have h'' : (2 : ℝ) ≤ R + R⁻¹ := by
      apply ((le_div_iff₀ hR₀).mpr h').trans_eq
      rw [add_div, pow_two, mul_div_cancel_right₀ _ hR₀.ne', one_div]
    exact h''.trans_lt hell
  let D := Real.sqrt (L ^ 2 - 4)
  let a := (L + D) / 2
  have hD₀ : 0 ≤ D := Real.sqrt_nonneg _
  have hD : D ^ 2 = L ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have ha : 1 ≤ a := by dsimp only [a]; linarith
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hP : a * ((L - D) / 2) = 1 := by dsimp only [a]; nlinarith only [hD]
  have haInv : a⁻¹ = (L - D) / 2 := by rw [inv_eq_one_div, div_eq_iff ha₀.ne']; rw [mul_comm, hP]
  have hEq : a + a⁻¹ = L := by rw [haInv]; dsimp only [a]; ring
  have hLa : R < a := by
    by_contra! hRab
    have hProd : (1 : ℝ) ≤ R * a := one_le_mul_of_one_le_of_one_le hR ha
    have hF : a + a⁻¹ ≤ R + R⁻¹ := by
      have he : R + R⁻¹ - (a + a⁻¹) = (R - a) * (1 - (R * a)⁻¹) := by
        field_simp [hR₀.ne', ha₀.ne']
        ring
      have hI : (R * a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hProd
      exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr hRab) (sub_nonneg.mpr hI))
    rw [hEq] at hF
    exact (not_lt_of_ge hF) hell
  have hGrowth (k : ℕ) : ((a / R) ^ 2) ^ k ≤ C := by
    have hA := heckePrimePower_satake_lower ha₀ k
    rw [hEq] at hA
    have hB : a ^ k ≤ |heckePrimePower ell k| :=
      hA.trans ((le_abs_self _).trans_eq (abs_heckePrimePower_abs ell k))
    have hC := (pow_le_pow_left₀ (pow_nonneg ha₀.le _) hB 2).trans (h k)
    rw [div_pow, div_pow]
    apply (div_le_iff₀ (pow_pos (sq_pos_of_pos hR₀) k)).mpr
    rw [pow_right_comm a 2 k]
    exact hC
  have hBase : 1 < (a / R) ^ 2 := by
    have hx : 1 < a / R := (one_lt_div hR₀).mpr hLa
    simpa only [one_pow] using (pow_lt_pow_left₀ hx zero_le_one (by decide : 2 ≠ 0))
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hBase).eventually (eventually_gt_atTop C)).exists
  exact (not_lt_of_ge (hGrowth k)) hk

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R15LocalCutoff

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open Complex Finset
noncomputable section

set_option maxHeartbeats 1200000 in
 
 
theorem exists_tsum_min_cutoff_le_rpow {γ : ℝ} (hγ : γ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℕ → ℝ, (∀ q, 0 ≤ A q) → A 0 = 0 →
      ∀ K : ℝ, 0 ≤ K → (∀ X : ℕ, (∑ q ∈ Icc 1 X, A q) ≤ K * (X : ℝ) ^ γ) →
      ∀ X : ℕ, 0 < X →
      Summable (fun q : ℕ ↦ A q * min 1 ((X : ℝ) / q)) ∧
        (∑' q : ℕ, A q * min 1 ((X : ℝ) / q)) ≤ C * (K * (X : ℝ) ^ γ) := by
  let r : ℝ := (2 : ℝ) ^ (γ - 1)
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr' : r < 1 := by
    dsimp only [r]
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hGeom : Summable (fun i : ℕ ↦ r ^ i) := summable_geometric_of_lt_one hr.le hr'
  refine ⟨2 * ∑' i : ℕ, r ^ i, mul_nonneg (by norm_num) (tsum_nonneg fun i ↦ pow_nonneg hr.le i), ?_⟩
  intro A hA hA₀ K hK hGrow X hX
  classical
  let F (i q : ℕ) : ℝ := if q ∈ Icc 1 (X * 2 ^ i) then ((2 : ℝ)⁻¹) ^ i * A q else 0
  have hF₀ (i q : ℕ) : 0 ≤ F i q := by
    unfold F
    split
    · exact mul_nonneg (by positivity) (hA q)
    · exact le_rfl
  have hF (q : ℕ) : Summable (fun i : ℕ ↦ F i q) := by
    refine Summable.of_nonneg_of_le (f := fun i : ℕ ↦ ((2 : ℝ)⁻¹) ^ i * A q)
      (fun i ↦ hF₀ i q) (fun i ↦ ?_) ?_
    · unfold F
      split
      · exact le_rfl
      · exact mul_nonneg (by positivity) (hA q)
    · exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).mul_right (A q)
  have hPoint (q : ℕ) : A q * min 1 ((X : ℝ) / q) ≤ 2 * ∑' i, F i q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [hA₀, zero_mul]
      positivity
    have hx : ∃ i : ℕ, q ≤ X * 2 ^ i := ⟨q, Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ hX)⟩
    let i := Nat.find hx
    have hi : q ≤ X * 2 ^ i := Nat.find_spec hx
    have hmem : q ∈ Icc 1 (X * 2 ^ i) := mem_Icc.mpr ⟨hq, hi⟩
    have hmin : min 1 ((X : ℝ) / q) ≤ 2 * ((2 : ℝ)⁻¹) ^ i := by
      cases hI : i with
      | zero => exact (min_le_left _ _).trans (by norm_num)
      | succ j =>
        have hj : X * 2 ^ j < q := lt_of_not_ge (Nat.find_min hx (by change j < i; omega))
        have hj' : (X : ℝ) * (2 : ℝ) ^ j ≤ q := by exact_mod_cast hj.le
        have hq' : (0 : ℝ) < q := by exact_mod_cast hq
        calc
          _ ≤ (X : ℝ) / q := min_le_right _ _
          _ ≤ ((2 : ℝ)⁻¹) ^ j := by
            rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ hq' (by positivity)]
            simpa using hj'
          _ = _ := by rw [pow_succ]; ring
    calc
      _ ≤ A q * (2 * ((2 : ℝ)⁻¹) ^ i) := mul_le_mul_of_nonneg_left hmin (hA q)
      _ = 2 * F i q := by simp only [F, ite_eq_left hmem]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hF q).le_tsum i (fun j _ ↦ hF₀ j q)) (by positivity)
  let K' : ℝ := K * (X : ℝ) ^ γ
  have hK' : 0 ≤ K' := by dsimp only [K']; positivity
  have hCut (i : ℕ) : ((2 : ℝ)⁻¹) ^ i * (K * ((X * 2 ^ i : ℕ) : ℝ) ^ γ) = K' * r ^ i := by
    dsimp only [K', r]
    push_cast
    have h₂ : 0 ≤ (2 : ℝ) := by norm_num
    rw [Real.mul_rpow (by positivity) (by positivity), inv_pow,
      ← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul h₂,
      ← Real.rpow_natCast ((2 : ℝ) ^ (γ - 1)) i, ← Real.rpow_mul h₂,
      ← Real.rpow_neg h₂]
    calc
      _ = K * (X : ℝ) ^ γ * ((2 : ℝ) ^ (-(i : ℝ)) * (2 : ℝ) ^ ((i : ℝ) * γ)) := by ring
      _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
  have hFin (S : Finset ℕ) (i : ℕ) : (∑ q ∈ S, F i q) ≤ K' * r ^ i := by
    dsimp only [F]
    rw [← sum_filter, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg ?_ ?_).trans
      (hGrow (X * 2 ^ i))) (by positivity)).trans_eq (hCut i)
    · exact fun q hq ↦ (mem_filter.mp hq).2
    · exact fun q _ _ ↦ hA q
  have hFinSum (S : Finset ℕ) : (∑ q ∈ S, A q * min 1 ((X : ℝ) / q)) ≤
      (2 * ∑' i : ℕ, r ^ i) * K' := by
    have hAll : Summable (fun i : ℕ ↦ ∑ q ∈ S, F i q) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert q S hq ih => simpa [Finset.sum_insert hq] using (hF q).add ih
    calc
      _ ≤ ∑ q ∈ S, 2 * ∑' i, F i q := sum_le_sum (fun q _ ↦ hPoint q)
      _ = 2 * ∑' i, ∑ q ∈ S, F i q := by rw [← mul_sum, Summable.tsum_finsetSum (fun q _ ↦ hF q)]
      _ ≤ 2 * ∑' i, K' * r ^ i := mul_le_mul_of_nonneg_left
        (hAll.tsum_le_tsum (hFin S) (hGeom.mul_left K')) (by positivity)
      _ = _ := by rw [tsum_mul_left]; ring
  have hNonneg (q : ℕ) : 0 ≤ A q * min 1 ((X : ℝ) / q) :=
    mul_nonneg (hA q) (le_min (by norm_num) (div_nonneg (by positivity) (by positivity)))
  have hSummable := summable_of_sum_le hNonneg hFinSum
  exact ⟨hSummable, hSummable.tsum_le_of_sum_le hFinSum⟩

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R15LocalHolPair

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open Complex BilateralLocal BilateralLocal.Petersson R10Petersson
open scoped InnerProductSpace MatrixGroups ModularForm Topology
noncomputable section

  
def peterssonInfinityDiagonalAtom {N : ℕ} (hN : 0 < N) (k m : ℕ)
    (c : CrossCuspModulus 1) : ℂ :=
  letI : NeZero (N * c.val) := ⟨(Nat.mul_pos hN c.property.1).ne'⟩
  kloostermanSum (N * c.val) (m : ℤ) (m : ℤ) * ((N * c.val : ℕ) : ℂ)⁻¹ *
    besselJ (((k - 1 : ℕ) : ℂ)) ((4 * Real.pi * (m : ℝ) / (N * c.val : ℕ) : ℝ) : ℂ)

 
 
def peterssonInfinityDiagonal {N : ℕ} (hN : 0 < N) (k m : ℕ) : ℂ :=
  1 + ((2 * Real.pi : ℝ) : ℂ) * (Complex.I ^ k)⁻¹ *
    ∑' c, peterssonInfinityDiagonalAtom hN k m c

theorem exists_peterssonInfinityDiagonal_pair_general {N l m : ℕ} [NeZero N]
    (hl : 0 < l) (hm : 0 < m) :
    ∃ P : PeterssonCuspSpace N (2*l),
      (∀ f, r10Pair P f =
        (peterssonCoefficientWeight (2*l) m:ℂ) * peterssonInfinityCoefficient f m) ∧
      peterssonInfinityCoefficient P m = peterssonInfinityDiagonal (NeZero.pos N) (2*l) m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [show 2*(j+1) = 2*j+2 by omega]
  let hr : ((1:ℕ):ℤ) ≠ 0 := by norm_num
  let hw : ((1:ℕ):ℤ)*1*1-(N:ℤ)*0*1=1 := by simp
  let hs := NeZero.pos N
  let hrs := Nat.coprime_one_left N
  let : NeZero (1*N) := ⟨by simpa using NeZero.ne N⟩
  have h := poincare_value hr hw hs hrs (j:=j) hm hm (poincare_input hr hw hs hrs)
  have hp : 0 < (dyadicAtkinLehnerGL hr hw).det.val := by rw [r9_atkin_det]; norm_num
  have he (f : PeterssonCuspSpace (1*N) (2*j+2)) :=
    height_eq hp (f:=f) (g:=f) (one_slash hr hw f).symm m one_pos
  have hR : ratio m m = 1 := by
    rw [ratio,← sq,Real.sqrt_sq (by positivity),div_self (by positivity),Complex.ofReal_one]
  have hd : ∃ P : PeterssonCuspSpace (1*N) (2*j+2),
      (∀ f, r10Pair P f =
        (peterssonCoefficientWeight (2*j+2) m:ℂ) * peterssonInfinityCoefficient f m) ∧
      peterssonInfinityCoefficient P m = peterssonInfinityDiagonal (NeZero.pos N) (2*j+2) m := by
    obtain ⟨P,hP,hv⟩ := h
    refine ⟨P, fun f => ?_, ?_⟩
    · rw [← innerCosets_of_integrable P f (R12Ortho.integrable_pair P f),hP]
    · rw [he,hR,one_pow,one_mul,ite_eq_left (And.intro rfl rfl),
        ← raw_geom,← same_geom] at hv
      refine hv.trans ?_
      rw [peterssonInfinityDiagonal,Complex.ofReal_mul,Complex.ofReal_ofNat]
      congr 2
      let e : CrossCuspModulus 1 ≃ {c : ℕ // 0 < c} := {
        toFun := fun c => ⟨c.val,c.property.1⟩
        invFun := fun c => ⟨c.val,c.property,Nat.coprime_one_left c.val⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      unfold sameGeom
      rw [← Equiv.tsum_eq e]
      apply tsum_congr
      intro c
      simp only [← sq,Real.sqrt_sq (by positivity : 0 ≤ (m:ℝ))]
      rfl
  let claim (n : ℕ) [NeZero n] : Prop :=
    ∃ P : PeterssonCuspSpace n (2*j+2),
      (∀ f, r10Pair P f =
        (peterssonCoefficientWeight (2*j+2) m:ℂ) * peterssonInfinityCoefficient f m) ∧
      peterssonInfinityCoefficient P m = peterssonInfinityDiagonal (NeZero.pos N) (2*j+2) m
  have trans {m n : ℕ} [NeZero m] [NeZero n] (e : m = n) : claim m → claim n := by
    subst n
    exact id
  exact trans (one_mul N) hd

set_option maxHeartbeats 1100000 in
theorem norm_peterssonNormalizedCoefficient_sq_le_diagonal_general {N l : ℕ} [NeZero N] (hl : 0 < l)
    (f : PeterssonCuspSpace N (2 * l)) {m : ℕ} (hm : 0 < m) :
    ‖peterssonNormalizedCoefficient f m‖ ^ 2 ≤
      (r10Pair f f).re * ‖peterssonInfinityDiagonal (NeZero.pos N) (2 * l) m‖ := by
  obtain ⟨P, hPair, hP⟩ := exists_peterssonInfinityDiagonal_pair_general (N := N) hl hm
  let W := peterssonCoefficientWeight (2 * l) m
  have hW : 0 < W := by
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    unfold W peterssonCoefficientWeight
    apply mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    apply Real.Gamma_pos_of_pos
    push_cast
    linarith
  let C := PeterssonCuspSpace N (2 * l)
  let : InnerProductSpace.Core ℂ C := R12Ortho.core N (2*l)
  let : NormedAddCommGroup C := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ C := InnerProductSpace.ofCore _
  let F : C := f
  let U : C := P
  have hInner (v w : C) : ⟪v, w⟫_ℂ = r10Pair v w :=
    rfl
  have hSelf (v : C) : (r10Pair v v).re = ‖v‖ ^ 2 := by
    rw [← hInner]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  have hNorm := norm_inner_le_norm (𝕜 := ℂ) U F
  rw [hInner, show U = P from rfl, show F = f from rfl, hPair f, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hW.le] at hNorm
  have hNormSq := pow_le_pow_left₀ (by positivity : 0 ≤ W * ‖peterssonInfinityCoefficient f m‖) hNorm 2
  rw [mul_pow, mul_pow, ← hSelf, ← hSelf, hPair P, hP, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hNormSq
  have hF : 0 ≤ (r10Pair f f).re := by rw [hSelf]; exact sq_nonneg _
  have h := hNormSq.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hW.le) hF)
  rw [peterssonNormalizedCoefficient, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hW.le]
  apply (mul_le_mul_iff_of_pos_right hW).mp
  convert h using 1 <;> ring

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R15LocalWeil

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open Complex Finset
noncomputable section

private def peterssonBesselCutoffConstant (j : ℕ) : ℝ :=
  max 1 ((2 * Real.pi) ^ j * Real.exp ((2 * Real.pi) ^ 2) / (j.factorial : ℝ))

private theorem norm_besselJ_nat_scaled_le_min {j : ℕ} (hj : 0 < j) {x : ℝ} (hx : 0 < x) :
    ‖besselJ (j : ℂ) ((4 * Real.pi * x : ℝ) : ℂ)‖ ≤ peterssonBesselCutoffConstant j * min 1 x := by
  rcases le_total 1 x with h | h
  · rw [min_eq_left h, mul_one]
    exact (norm_besselJ_nat_real_le_one j _).trans (le_max_left _ _)
  · rw [min_eq_right h]
    have hπ : 0 < Real.pi := Real.pi_pos
    have hB := norm_besselJ_nat_le_factorial j (x := 4 * Real.pi * x) (by positivity)
    rw [show 4 * Real.pi * x / 2 = (2 * Real.pi) * x by ring, mul_pow] at hB
    have hxpow : x ^ j ≤ x := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hx.le h) hx.le).trans_eq (one_mul _)
    have hexp : Real.exp ((2 * Real.pi * x) ^ 2) ≤ Real.exp ((2 * Real.pi) ^ 2) := by
      apply Real.exp_le_exp.mpr
      exact pow_le_pow_left₀ (by positivity)
        (by simpa using mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) 2
    calc
      _ ≤ ((2 * Real.pi) ^ j * x ^ j) * Real.exp ((2 * Real.pi * x) ^ 2) / (j.factorial : ℝ) := hB
      _ ≤ ((2 * Real.pi) ^ j * x) * Real.exp ((2 * Real.pi) ^ 2) / (j.factorial : ℝ) := by
        gcongr
      _ = ((2 * Real.pi) ^ j * Real.exp ((2 * Real.pi) ^ 2) / (j.factorial : ℝ)) * x := by ring
      _ ≤ peterssonBesselCutoffConstant j * x := mul_le_mul_of_nonneg_right (le_max_right _ _) hx.le

set_option maxHeartbeats 1100000 in
 
 
theorem exists_norm_peterssonInfinityDiagonal_le {k B : ℕ} (hk : 2 ≤ k) (hB : 3 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N m : ℕ} (hN : 0 < N), 0 < m →
      ‖peterssonInfinityDiagonal hN k m‖ ≤ C * (m : ℝ) ^ (1 / 2 + 1 / (B : ℝ) + 1 / (B : ℝ)) := by
  let δ : ℝ := 1 / B
  let γ : ℝ := 1 / 2 + δ
  let A := 2 * ((B : ℝ) ^ (2 ^ B : ℕ)) ^ 2
  let J := peterssonBesselCutoffConstant (k - 1)
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hγ : γ < 1 := by
    have hB' : (3 : ℝ) ≤ B := by exact_mod_cast hB
    have hb : 0 < (B : ℝ) := by linarith
    have hD : δ ≤ 1 / 3 := by
      dsimp only [δ]
      rw [div_le_iff₀ hb]
      linarith
    dsimp only [γ]
    linarith
  have hJ : 0 ≤ J := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨D, hD, hDecay⟩ := exists_tsum_min_cutoff_le_rpow hγ
  refine ⟨1 + 2 * Real.pi * (J * D * A), by positivity, ?_⟩
  intro N m hN hm
  let G := diagonalKloostermanNormDiv (m : ℤ)
  let W (q : ℕ) := G q * min 1 ((m : ℝ) / q)
  have hGrow (X : ℕ) : (∑ q ∈ Icc 1 X, G q) ≤ (A * (m : ℝ) ^ δ) * (X : ℝ) ^ γ := by
    refine (sum_norm_diagonal_kloosterman_div_le B m X (by omega) hm (m : ℤ) (by simp)).trans_eq ?_
    have hX : 0 ≤ (X : ℝ) := by positivity
    rw [Real.sqrt_eq_rpow, mul_comm ((X : ℝ) ^ δ), ← Real.rpow_add' hX (by positivity)]
    dsimp only [γ, A, δ]
    ring
  have hW₀ (q : ℕ) : 0 ≤ W q := mul_nonneg (diagonalKloostermanNormDiv_nonneg _ _)
    (le_min (by norm_num) (div_nonneg (by positivity) (by positivity)))
  obtain ⟨hW, hWS⟩ := hDecay G (diagonalKloostermanNormDiv_nonneg _) (by simp [G, diagonalKloostermanNormDiv])
    (A * (m : ℝ) ^ δ) (by positivity) hGrow m hm
  change Summable W at hW
  let q : CrossCuspModulus 1 → ℕ := fun c ↦ N * c.val
  have hq : Function.Injective q := fun c d h ↦ Subtype.ext (Nat.eq_of_mul_eq_mul_left hN h)
  have hAtom (c : CrossCuspModulus 1) : ‖peterssonInfinityDiagonalAtom hN k m c‖ ≤ J * W (q c) := by
    let t := q c
    have ht : 0 < t := Nat.mul_pos hN c.property.1
    let : NeZero t := ⟨ht.ne'⟩
    have htℝ : 0 < (t : ℝ) := by exact_mod_cast ht
    have hmℝ : 0 < (m : ℝ) := by exact_mod_cast hm
    have h := norm_besselJ_nat_scaled_le_min (j := k - 1) (by omega)
      (div_pos hmℝ htℝ)
    dsimp only [peterssonInfinityDiagonalAtom, W, G]
    change ‖kloostermanSum t (m : ℤ) (m : ℤ) * (t : ℂ)⁻¹ *
      besselJ (((k - 1 : ℕ) : ℂ)) ((4 * Real.pi * (m : ℝ) / t : ℝ) : ℂ)‖ ≤
        J * (diagonalKloostermanNormDiv (m : ℤ) t * min 1 ((m : ℝ) / t))
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
      diagonalKloostermanNormDiv, dite_eq_left ht, mul_div_assoc (4 * Real.pi) (m : ℝ) (t : ℝ)]
    simp only [div_eq_mul_inv]
    simp only [div_eq_mul_inv] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by dsimp only [J]; ring)
  have hJC : Summable (fun c ↦ J * W (q c)) := (hW.comp_injective hq).mul_left J
  have hAbs : Summable (fun c ↦ ‖peterssonInfinityDiagonalAtom hN k m c‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hAtom hJC
  have hSub : (∑' c, W (q c)) ≤ ∑' x, W x :=
    (hW.comp_injective hq).tsum_le_tsum_of_inj q hq (fun a _ ↦ hW₀ a) (fun _ ↦ le_rfl) hW
  have hTail : ‖∑' c, peterssonInfinityDiagonalAtom hN k m c‖ ≤ J * (D * ((A * (m : ℝ) ^ δ) * (m : ℝ) ^ γ)) := by
    refine (norm_tsum_le_tsum_norm hAbs).trans ((hAbs.tsum_le_tsum hAtom hJC).trans ?_)
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hSub.trans hWS) hJ
  have hM : 1 ≤ (m : ℝ) ^ (γ + δ) := Real.one_le_rpow (by exact_mod_cast hm) (by dsimp only [γ]; positivity)
  unfold peterssonInfinityDiagonal
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_mul, norm_inv, norm_pow, norm_I, one_pow, inv_one, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hSum : D * ((A * (m : ℝ) ^ δ) * (m : ℝ) ^ γ) = D * A * (m : ℝ) ^ (γ + δ) := by
    have hPow : (m : ℝ) ^ (γ + δ) = (m : ℝ) ^ γ * (m : ℝ) ^ δ :=
      Real.rpow_add (by positivity) _ _
    rw [hPow]
    ring
  rw [hSum] at hTail
  calc
    _ ≤ 1 + (2 * Real.pi) * (J * (D * A * (m : ℝ) ^ (γ + δ))) := by gcongr
    _ ≤ (m : ℝ) ^ (γ + δ) + (2 * Real.pi) * (J * (D * A * (m : ℝ) ^ (γ + δ))) := by gcongr
    _ = _ := by ring

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R15LocalHol

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open Complex Filter UpperHalfPlane BilateralLocal BilateralLocal.Petersson
open scoped InnerProductSpace MatrixGroups ModularForm Topology
noncomputable section

 
 
theorem peterssonNormalizedCoefficient_dyadic_real {N k m : ℕ} (hk : 2 ≤ k) (hm : ¬ 2 ∣ m)
    (f : PeterssonCuspSpace N k) (ell : ℝ)
    (hHecke : ∀ n : ℕ, peterssonInfinityCoefficient f (2 * n) +
        (if 2 ∣ n then (2 : ℂ) ^ (k - 1) * peterssonInfinityCoefficient f (n / 2) else 0) =
        ((ell : ℂ) * (peterssonTwoRadius k : ℂ)) * peterssonInfinityCoefficient f n)
    (j : ℕ) : peterssonNormalizedCoefficient f (2 ^ j * m) =
      (heckePrimePower ell j : ℂ) * peterssonNormalizedCoefficient f m := by
  let R : ℝ := max 1 |ell|
  have hR : 1 ≤ R := le_max_left _ _
  have hell : |ell| ≤ R + R⁻¹ := (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨α, β, hab, hs, _, _⟩ := exists_satake_pair_of_eigenvalue_abs_le hR hell
  have hSatake (i : ℕ) : satakeSum α β i = (heckePrimePower ell i : ℂ) := by
    induction i using Nat.twoStepInduction with
    | zero => simp [heckePrimePower]
    | one => simpa [satakeSum_succ, heckePrimePower, add_comm] using hs
    | more i h₀ h₁ =>
      rw [satakeSum_recurrence, hab, hs, h₀, h₁, heckePrimePower, Complex.ofReal_sub,
        Complex.ofReal_mul, one_mul]
  rw [← hSatake]
  exact peterssonNormalizedCoefficient_dyadic_of_unramified_eigenrelation hk hm f α β hab
    (by simpa only [hs] using hHecke) j

private theorem exists_peterssonInfinityCoefficient_odd_ne_zero {N k : ℕ} [NeZero N]
    (f : PeterssonCuspSpace N k) (hf : f ≠ 0) (a : ℂ)
    (hHecke : ∀ n : ℕ, peterssonInfinityCoefficient f (2 * n) +
        (if 2 ∣ n then (2 : ℂ) ^ (k - 1) * peterssonInfinityCoefficient f (n / 2) else 0) =
        a * peterssonInfinityCoefficient f n) :
    ∃ m : ℕ, 0 < m ∧ ¬ 2 ∣ m ∧ peterssonInfinityCoefficient f m ≠ 0 := by
  classical
  have h : ∃ m, peterssonInfinityCoefficient f m ≠ 0 := by
    by_contra! hZ
    apply hf
    ext z
    have hSeries := ModularForm.hasSum_qExpansion (f := f) zero_lt_one
      (one_mem_strictPeriods_Gamma0_map N) z
    have hQ (m : ℕ) : (qExpansion 1 f).coeff m = 0 := hZ m
    simp [hQ] at hSeries
    exact hSeries.unique (by simp : HasSum (fun _ : ℕ ↦ (0 : ℂ)) 0)
  let m := Nat.find h
  have hm : peterssonInfinityCoefficient f m ≠ 0 := Nat.find_spec h
  have hm₀ : 0 < m := by
    by_contra! hn
    have he : m = 0 := by omega
    apply hm
    rw [he, peterssonInfinityCoefficient]
    exact CuspFormClass.qExpansion_coeff_zero f zero_lt_one (one_mem_strictPeriods_Gamma0_map N)
  refine ⟨m, hm₀, ?_, hm⟩
  rintro ⟨n, hn⟩
  have hlt : n < m := by omega
  have h₁ : peterssonInfinityCoefficient f n = 0 := not_not.mp (Nat.find_min h hlt)
  have h₂ : peterssonInfinityCoefficient f (n / 2) = 0 := not_not.mp
    (Nat.find_min h (lt_of_le_of_lt (Nat.div_le_self _ _) hlt))
  have hh := hHecke n
  rw [← hn, h₁, mul_zero, h₂, mul_zero, ite_self, add_zero] at hh
  exact hm hh

set_option maxHeartbeats 1400000 in
private theorem exists_norm_peterssonHeckePrimePower_sq_bound {N l B : ℕ} [NeZero N] (hl : 0 < l)
    (hB : 3 ≤ B) (f : PeterssonCuspSpace N (2 * l)) (hf : f ≠ 0)
    (ell : ℝ) (hHecke : ∀ n : ℕ, peterssonInfinityCoefficient f (2 * n) +
        (if 2 ∣ n then (2 : ℂ) ^ (2 * l - 1) * peterssonInfinityCoefficient f (n / 2) else 0) =
        ((ell : ℂ) * (peterssonTwoRadius (2 * l) : ℂ)) * peterssonInfinityCoefficient f n) :
    ∃ C : ℝ, ∀ j : ℕ, |heckePrimePower ell j| ^ 2 ≤
      C * (((2 : ℝ) ^ (1 / 4 + 1 / (B : ℝ))) ^ 2) ^ j := by
  have hk : 2 ≤ 2 * l := by omega
  obtain ⟨m, hm, hOdd, hNe⟩ := exists_peterssonInfinityCoefficient_odd_ne_zero f hf _ hHecke
  let W := peterssonCoefficientWeight (2 * l) m
  have hW : 0 < W := by
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    unfold W peterssonCoefficientWeight
    refine mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos ?_)
    push_cast
    linarith
  have hρ : 0 < ‖peterssonNormalizedCoefficient f m‖ := by
    apply norm_pos_iff.mpr
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hW).ne') hNe
  obtain ⟨D, _, hDiag⟩ := exists_norm_peterssonInfinityDiagonal_le hk hB
  let A := (r10Pair f f).re
  have hA : 0 ≤ A := by
    let C := PeterssonCuspSpace N (2*l)
    let : InnerProductSpace.Core ℂ C := R12Ortho.core N (2*l)
    let : NormedAddCommGroup C := InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℂ)
    let : InnerProductSpace ℂ C := InnerProductSpace.ofCore _
    let F : C := f
    change 0 ≤ RCLike.re ⟪F,F⟫_ℂ
    rw [← norm_sq_eq_re_inner (𝕜:=ℂ)]
    exact sq_nonneg _
  let δ : ℝ := 1 / B
  let C := A * D * (m : ℝ) ^ (1 / 2 + δ + δ) / ‖peterssonNormalizedCoefficient f m‖ ^ 2
  refine ⟨C, fun j ↦ ?_⟩
  have hm' : 0 < 2 ^ j * m := by positivity
  have hu := norm_peterssonNormalizedCoefficient_sq_le_diagonal_general hl f hm'
  have h := hu.trans (mul_le_mul_of_nonneg_left (hDiag (NeZero.pos N) hm') hA)
  rw [peterssonNormalizedCoefficient_dyadic_real hk hOdd f ell hHecke j, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow] at h
  have hScale : ((2 ^ j * m : ℕ) : ℝ) ^ (1 / 2 + δ + δ) =
      (m : ℝ) ^ (1 / 2 + δ + δ) * (((2 : ℝ) ^ (1 / 4 + δ)) ^ 2) ^ j := by
    push_cast
    have h₂ : 0 ≤ (2 : ℝ) := by norm_num
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) j,
      ← Real.rpow_mul h₂, ← Real.rpow_natCast (((2 : ℝ) ^ (1 / 4 + δ)) ^ 2) j,
      ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 + δ)) 2, ← Real.rpow_mul h₂, ← Real.rpow_mul h₂]
    rw [mul_comm]
    congr 2
    ring
  change |heckePrimePower ell j| ^ 2 * ‖peterssonNormalizedCoefficient f m‖ ^ 2 ≤
    A * (D * ((2 ^ j * m : ℕ) : ℝ) ^ (1 / 2 + δ + δ)) at h
  rw [hScale] at h
  apply (mul_le_mul_iff_of_pos_right (pow_pos hρ 2)).mp
  refine h.trans_eq ?_
  dsimp only [C, δ]
  field_simp [hρ.ne']

 
 
theorem abs_peterssonHeckeTwo_eigenvalue_le_quarter_general {N l : ℕ} [NeZero N] (hl : 0 < l)
    (f : PeterssonCuspSpace N (2 * l)) (hf : f ≠ 0)
    (ell : ℝ) (hHecke : ∀ n : ℕ, peterssonInfinityCoefficient f (2 * n) +
        (if 2 ∣ n then (2 : ℂ) ^ (2 * l - 1) * peterssonInfinityCoefficient f (n / 2) else 0) =
        ((ell : ℂ) * (peterssonTwoRadius (2 * l) : ℂ)) * peterssonInfinityCoefficient f n) :
    |ell| ≤ (2 : ℝ) ^ (1 / 4 : ℝ) + ((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
  let R (j : ℕ) : ℝ := (2 : ℝ) ^ (1 / 4 + 1 / (j : ℝ))
  let r : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)
  have hInv : Tendsto (fun j : ℕ => (j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hExp : Tendsto (fun j : ℕ => (1 / 4 : ℝ) + 1 / (j : ℝ)) atTop (𝓝 (1 / 4 : ℝ)) := by
    simpa only [one_div, add_zero] using hInv.const_add (1 / 4 : ℝ)
  have hLim : Tendsto R atTop (𝓝 r) :=
    (Real.continuous_const_rpow (a := (2 : ℝ)) (by norm_num)).continuousAt.tendsto.comp hExp
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  apply ge_of_tendsto (hLim.add (hLim.inv₀ hr.ne'))
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with j hj
  obtain ⟨C, hC⟩ := exists_norm_peterssonHeckePrimePower_sq_bound hl hj f hf ell hHecke
  exact abs_le_of_heckePrimePower_sq_bound (Real.one_le_rpow (by norm_num) (by positivity)) hC

end
end Goldbach.Dyadic2k.HighModulus.R13Mass

namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal.Petersson

theorem hol_quarter {N k : ℕ} (hN : Odd N) (hk : 2 ≤ k)
    {f : PeterssonCuspSpace N k} (hf : f ≠ 0) {t : ℝ} (he : holEigen f t) :
    |t| ≤ r7Radius (1/4) := by
  let : NeZero N := ⟨hN.pos.ne'⟩
  rcases Nat.even_or_odd k with ⟨l, hl⟩|ho
  · rw [← two_mul] at hl
    subst k
    exact R13Mass.abs_peterssonHeckeTwo_eigenvalue_le_quarter_general (by omega) f hf t he
  · exact (hf (r9_hol_odd ho f)).elim

end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15LocalTent

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped ComplexConjugate InnerProductSpace Topology
noncomputable section

def kuzHeightTent (u : ℝ) : ℝ := max 0 (1 - |u|)

theorem continuous_kuzHeightTent : Continuous kuzHeightTent := continuous_const.max
  (continuous_const.sub continuous_abs)

theorem kuzHeightTent_eq_zero {u : ℝ} (hu : 1 ≤ |u|) : kuzHeightTent u = 0 :=
  max_eq_left (sub_nonpos.mpr hu)

theorem hasCompactSupport_kuzHeightTent : HasCompactSupport kuzHeightTent := by
  apply HasCompactSupport.intro (K := Icc (-1 : ℝ) 1) isCompact_Icc
  intro u hu
  apply kuzHeightTent_eq_zero
  exact le_of_not_ge (fun h => hu (abs_le.mp h))

theorem integral_kuzHeightTent : ∫ u : ℝ, kuzHeightTent u = 1 := by
  have hLeft (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 0) : kuzHeightTent u = 1 + u := by
    unfold kuzHeightTent
    rw [abs_of_nonpos hu.2, sub_neg_eq_add, max_eq_right (by linarith [hu.1])]
  have hRight (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : kuzHeightTent u = 1 - u := by
    unfold kuzHeightTent
    rw [abs_of_nonneg hu.1, max_eq_right (by linarith [hu.2])]
  have hSupport : (∫ u : ℝ, kuzHeightTent u) = ∫ u in Ioc (-1 : ℝ) 1, kuzHeightTent u := by
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    have hNe : ∀ᵐ u : ℝ ∂volume, u ≠ -1 :=
      compl_mem_ae_iff.mpr (measure_singleton (-1 : ℝ))
    filter_upwards [hNe] with u hu
    by_cases h : u ∈ Ioc (-1 : ℝ) 1
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, kuzHeightTent_eq_zero]
      apply le_of_not_ge
      intro hh
      have hb := abs_le.mp hh
      exact h ⟨lt_of_le_of_ne hb.1 (Ne.symm hu), hb.2⟩
  rw [hSupport, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_kuzHeightTent.intervalIntegrable (-1) 0)
      (continuous_kuzHeightTent.intervalIntegrable 0 1)]
  rw [intervalIntegral.integral_congr (fun u hu => hLeft u (by simpa using hu)),
    intervalIntegral.integral_congr (fun u hu => hRight u (by simpa using hu))]
  have hId (b c : ℝ) : IntervalIntegrable (fun x : ℝ => x) volume b c :=
    continuous_id.intervalIntegrable b c
  rw [intervalIntegral.integral_add intervalIntegrable_const (hId _ _),
    intervalIntegral.integral_sub intervalIntegrable_const (hId _ _)]
  norm_num [integral_id, intervalIntegral.integral_const]

def kuzHeightMollifier (a ε x : ℝ) : ℂ :=
  ((ε⁻¹ * kuzHeightTent ((x - a) / ε) : ℝ) : ℂ)

theorem continuous_kuzHeightMollifier (a ε : ℝ) : Continuous (kuzHeightMollifier a ε) :=
  Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_kuzHeightTent.comp ((continuous_id.sub continuous_const).div_const ε)))

theorem kuzHeightMollifier_support (a : ℝ) {ε : ℝ} (hε : 0 < ε) {x : ℝ}
    (hx : x ∉ Icc (a - ε) (a + ε)) : kuzHeightMollifier a ε x = 0 := by
  have h : 1 ≤ |(x - a) / ε| := by
    rw [abs_div, abs_of_pos hε, le_div_iff₀ hε, one_mul]
    by_contra! hl
    have hh := abs_lt.mp hl
    exact hx ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
  simp [kuzHeightMollifier, kuzHeightTent_eq_zero h]

theorem integral_kuzHeightMollifier (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ x : ℝ, kuzHeightMollifier a ε x) = 1 := by
  let g (u : ℝ) := ε⁻¹ * kuzHeightTent (u / ε)
  have hShift : (∫ x : ℝ, g (x - a)) = ∫ x : ℝ, g x := by
    simp only [sub_eq_add_neg]
    exact integral_add_right_eq_self (μ := volume) g (-a)
  have hM : (∫ x : ℝ, g x) = 1 := by
    dsimp only [g]
    simp_rw [div_eq_inv_mul]
    rw [integral_const_mul, Measure.integral_comp_mul_left, inv_inv, abs_of_pos hε,
      smul_eq_mul, integral_kuzHeightTent, mul_one, inv_mul_cancel₀ hε.ne']
  change (∫ x : ℝ, (g (x - a) : ℂ)) = 1
  rw [integral_complex_ofReal, hShift, hM, Complex.ofReal_one]

theorem hasCompactSupport_kuzHeightMollifier (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (kuzHeightMollifier a ε) :=
  HasCompactSupport.intro isCompact_Icc (fun _ hx => kuzHeightMollifier_support a hε hx)

theorem norm_kuzHeightMollifier_eq_re (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ‖kuzHeightMollifier a ε x‖ = (kuzHeightMollifier a ε x).re := by
  have h : 0 ≤ ε⁻¹ * kuzHeightTent ((x - a) / ε) :=
    mul_nonneg (inv_nonneg.mpr hε.le) (le_max_left _ _)
  simp only [kuzHeightMollifier, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h, Complex.ofReal_re]

theorem integral_norm_kuzHeightMollifier (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ x : ℝ, ‖kuzHeightMollifier a ε x‖) = 1 := by
  have hKi : Integrable (kuzHeightMollifier a ε) := (continuous_kuzHeightMollifier a ε).integrable_of_hasCompactSupport
    (hasCompactSupport_kuzHeightMollifier a hε)
  simp_rw [norm_kuzHeightMollifier_eq_re a hε]
  have hRe : (∫ x : ℝ, (kuzHeightMollifier a ε x).re) = (∫ x : ℝ, kuzHeightMollifier a ε x).re := integral_re hKi
  rw [hRe, integral_kuzHeightMollifier a hε, Complex.one_re]

theorem setIntegral_kuzHeightMollifier_mul_restrict {a ε : ℝ} (hε : 0 < ε) (ha : ε < a)
    (F : ℝ → ℂ) :
    (∫ y in Ioi (0 : ℝ), kuzHeightMollifier a ε y * F y) =
      ∫ y in Icc (a - ε) (a + ε), kuzHeightMollifier a ε y * F y := by
  let J := Icc (a - ε) (a + ε)
  have hSub : J ⊆ Ioi (0 : ℝ) := fun _ h => (sub_pos.mpr ha).trans_le h.1
  have hZero (t : ℝ) (ht : t ∉ J) : kuzHeightMollifier a ε t * F t = 0 :=
    mul_eq_zero_of_left (kuzHeightMollifier_support a hε ht) _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => hZero t (fun h => ht (hSub h))),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hZero]

theorem norm_setIntegral_kuzHeightMollifier_sub_le {a ε δ : ℝ} (hε : 0 < ε)
    {F : ℝ → ℂ} {c : ℂ} (hF : ContinuousOn F (Icc (a - ε) (a + ε)))
    (hBound : ∀ t ∈ Icc (a - ε) (a + ε), ‖F t - c‖ ≤ δ) :
    ‖(∫ y in Icc (a - ε) (a + ε), kuzHeightMollifier a ε y * F y) - c‖ ≤ δ := by
  let K := Icc (a - ε) (a + ε)
  let M := kuzHeightMollifier a ε
  have hM : Continuous M := continuous_kuzHeightMollifier a ε
  have hMi : IntegrableOn M K := hM.continuousOn.integrableOn_compact isCompact_Icc
  have hZero (t : ℝ) (ht : t ∉ K) : M t = 0 := kuzHeightMollifier_support a hε ht
  have hMass : (∫ t in K, M t * c) = c := by
    rw [integral_mul_const, setIntegral_eq_integral_of_forall_compl_eq_zero hZero,
      integral_kuzHeightMollifier a hε, one_mul]
  have hNormMass : (∫ t in K, ‖M t‖) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by rw [hZero t ht, norm_zero]),
      integral_norm_kuzHeightMollifier a hε]
  have hInt : IntegrableOn (fun t => M t * F t) K := (hM.continuousOn.mul hF).integrableOn_compact isCompact_Icc
  change ‖(∫ t in K, M t * F t) - c‖ ≤ δ
  rw [← hMass, ← integral_sub hInt (hMi.mul_const _)]
  have hB (t : ℝ) (ht : t ∈ K) : ‖M t * F t - M t * c‖ ≤ δ * ‖M t‖ := by
    rw [← mul_sub, norm_mul, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hBound t ht) (norm_nonneg _)
  refine (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on (hInt.sub (hMi.mul_const _)).norm (hMi.norm.const_mul _) measurableSet_Icc hB).trans_eq ?_)
  rw [integral_const_mul, hNormMass, mul_one]

theorem norm_setIntegral_kuzHeightMollifier_le {a ε B : ℝ} (hε : 0 < ε) (ha : ε < a)
    {F : ℝ → ℂ} (hF : ContinuousOn F (Icc (a - ε) (a + ε)))
    (hB : ∀ t ∈ Icc (a - ε) (a + ε), ‖F t‖ ≤ B) :
    ‖∫ t in Ioi (0 : ℝ), kuzHeightMollifier a ε t * F t‖ ≤ B := by
  rw [setIntegral_kuzHeightMollifier_mul_restrict hε ha]
  simpa only [sub_zero] using norm_setIntegral_kuzHeightMollifier_sub_le hε (c := (0 : ℂ)) hF
    (fun t ht => by rw [sub_zero]; exact hB t ht)

theorem tendsto_kuzHeightMollifier_integral (a : ℝ) {F : ℝ → ℂ} (hF : Continuous F) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ, kuzHeightMollifier a ε x * F x) (𝓝[>] (0 : ℝ)) (𝓝 (F a)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨d, hd, hdF⟩ := Metric.continuousAt_iff.mp hF.continuousAt (δ / 2) (by positivity)
  have hSmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 d := Ioo_mem_nhdsGT_of_mem ⟨le_rfl, hd⟩
  filter_upwards [hSmall] with ε hε
  let K := kuzHeightMollifier a ε
  have hK : Continuous K := continuous_kuzHeightMollifier a ε
  have hKS : HasCompactSupport K := hasCompactSupport_kuzHeightMollifier a hε.1
  have hKi : Integrable K := hK.integrable_of_hasCompactSupport hKS
  have hI : Integrable (fun x => K x * F x) :=
    (hK.mul hF).integrable_of_hasCompactSupport hKS.mul_right
  change dist (∫ x : ℝ, K x * F x) (F a) < δ
  rw [dist_eq_norm, ← show (∫ x : ℝ, K x * F a) = F a by
    rw [integral_mul_const, integral_kuzHeightMollifier a hε.1, one_mul],
    ← integral_sub hI (hKi.mul_const _)]
  have hDiff (x : ℝ) : K x * F x - K x * F a = K x * (F x - F a) := by ring
  simp_rw [hDiff]
  have hB (x : ℝ) : ‖K x * (F x - F a)‖ ≤ δ / 2 * ‖K x‖ := by
    by_cases hx : x ∈ Icc (a - ε) (a + ε)
    · have hh : dist x a < d := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx.1, hε.2], by linarith [hx.2, hε.2]⟩
      rw [norm_mul, mul_comm ‖K x‖, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (hdF hh).le (norm_nonneg _)
    · have hZero : K x = 0 := kuzHeightMollifier_support a hε.1 hx
      rw [hZero, zero_mul, norm_zero, mul_zero]
  have hNorm : (∫ x : ℝ, ‖K x‖) = 1 := integral_norm_kuzHeightMollifier a hε.1
  have hID : Integrable (fun x => K x * (F x - F a)) :=
    (hI.sub (hKi.mul_const _)).congr (Eventually.of_forall hDiff)
  refine (norm_integral_le_integral_norm _).trans_lt ((integral_mono hID.norm (hKi.norm.const_mul _) hB).trans_lt ?_)
  rw [integral_const_mul, hNorm, mul_one]
  linarith

theorem tendsto_kuzHeightMollifier_integral_pos {a : ℝ} (ha : 0 < a) {F : ℝ → ℂ}
    (hF : ContinuousOn F (Ioi (0 : ℝ))) :
    Tendsto (fun ε => ∫ y in Ioi (0 : ℝ), kuzHeightMollifier a ε y * F y)
      (𝓝[>] (0 : ℝ)) (𝓝 (F a)) := by
  let G (y : ℝ) := F (max (a / 2) y)
  have hG : Continuous G := by
    have hM : MapsTo (fun y : ℝ => max (a / 2) y) univ (Ioi (0 : ℝ)) :=
      fun _ _ => lt_of_lt_of_le (half_pos ha) (le_max_left _ _)
    exact continuousOn_univ.mp (hF.comp (continuous_const.max continuous_id).continuousOn hM)
  have hLim := tendsto_kuzHeightMollifier_integral a hG
  have hAt : G a = F a := by
    dsimp only [G]
    rw [max_eq_right (by linarith)]
  rw [hAt] at hLim
  apply hLim.congr'
  have hSmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 (a / 2) :=
    Ioo_mem_nhdsGT_of_mem ⟨le_rfl, half_pos ha⟩
  filter_upwards [hSmall] with ε hε
  let H (y : ℝ) := kuzHeightMollifier a ε y * G y
  have hZero (y : ℝ) (hy : y ∉ Ioi (0 : ℝ)) : H y = 0 := by
    have hy' : y ≤ 0 := le_of_not_gt hy
    have hOff : y ∉ Icc (a - ε) (a + ε) := fun h => by linarith [h.1, hε.2]
    simp only [H, kuzHeightMollifier_support a hε.1 hOff, zero_mul]
  change (∫ y : ℝ, H y) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hZero]
  apply integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Icc (a - ε) (a + ε)
  · have hY : a / 2 ≤ y := by linarith [hy.1, hε.2]
    simp only [H, G, max_eq_right hY]
  · simp only [H, kuzHeightMollifier_support a hε.1 hy, zero_mul]

def kuzHeightObserve (a ε : ℝ) (F : ℝ → ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), kuzHeightMollifier a ε t * F t

theorem continuousOn_conj_orbitFourier_height {f : ℍ → ℂ} (hf : Continuous f) (m : ℤ) :
    ContinuousOn (fun y => conj (orbitFourier (fun x => f (upperFromCoordinates (x, y))) m)) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply Complex.continuous_conj.comp
  change Continuous (fun y : Ioi (0 : ℝ) => orbitFourier (fun x => f (upperFromCoordinates (x, y.val))) m)
  simp_rw [orbitFourier_eq_integral_mul_star_fourier]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hZ : Continuous (fun p : Ioi (0 : ℝ) × ℝ => (⟨p.2, p.1.val⟩ : ℂ)) := by
    have hEq : (fun p : Ioi (0 : ℝ) × ℝ => (⟨p.2, p.1.val⟩ : ℂ)) =
        fun p : Ioi (0 : ℝ) × ℝ => (p.2 : ℂ) + (p.1.val : ℂ) * Complex.I := by
      funext p
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    rw [hEq]
    exact (Complex.continuous_ofReal.comp continuous_snd).add
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul continuous_const)
  have hUpper : Continuous (fun p : Ioi (0 : ℝ) × ℝ => upperFromCoordinates (p.2, p.1.val)) := by
    rw [continuous_iff_continuousAt]
    intro p
    have hOf : ContinuousAt (UpperHalfPlane.ofComplex : ℂ → ℍ) (⟨p.2, p.1.val⟩ : ℂ) :=
      UpperHalfPlane.ofComplex.continuousOn.continuousAt (UpperHalfPlane.ofComplex.open_source.mem_nhds
        ⟨⟨⟨p.2, p.1.val⟩, p.1.property⟩, mem_univ _, rfl⟩)
    have hTZ : Tendsto (fun q : Ioi (0 : ℝ) × ℝ => (⟨q.2, q.1.val⟩ : ℂ))
        (𝓝 p) (𝓝 (⟨p.2, p.1.val⟩ : ℂ)) := hZ.continuousAt
    exact hOf.tendsto.comp hTZ
  exact (hf.comp hUpper).mul ((fourier m).continuous.star.comp
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd))

theorem exists_odd_mul_two_pow_of_int_ne_zero {m : ℤ} (hm : m ≠ 0) :
    ∃ (j : ℕ) (d : ℤ), Odd d ∧ m = (2 : ℤ) ^ j * d := by
  have h (n : ℕ) (hn : 0 < n) : ∃ (j d : ℕ), Odd d ∧ n = 2 ^ j * d := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.even_or_odd n with ⟨x, hx⟩ | ho
      · have hx₀ : 0 < x := by omega
        have hx₁ : x < n := by omega
        obtain ⟨j, d, hd, hDx⟩ := ih x hx₁ hx₀
        exact ⟨j + 1, d, hd, by rw [hx, hDx, pow_succ']; ring⟩
      · exact ⟨0, n, ho, by simp⟩
  obtain ⟨j, d, hd, he⟩ := h m.natAbs (Int.natAbs_pos.mpr hm)
  have he' : (m.natAbs : ℤ) = (2 : ℤ) ^ j * (d : ℤ) := by exact_mod_cast he
  have hd' : Odd (d : ℤ) := (Int.odd_natCast d).mpr hd
  by_cases hSign : 0 ≤ m
  · exact ⟨j, d, hd', (Int.natAbs_of_nonneg hSign).symm.trans he'⟩
  · refine ⟨j, -(d : ℤ), hd'.neg, ?_⟩
    have hM := Int.natAbs_of_nonneg (show 0 ≤ -m by omega)
    rw [Int.natAbs_neg] at hM
    calc
      m = -(m.natAbs : ℤ) := by omega
      _ = _ := by rw [he', mul_neg]

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

