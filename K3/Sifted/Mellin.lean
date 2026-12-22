import K3.PrimeSums.RationalArcs
import Mathlib.NumberTheory.Chebyshev

/-! # Mellin inversion and the character sums over products of primes -/

/-! Mellin separation at integral endpoints. We average the sharp
cutoff over an interval of length one. On integers the resulting
cutoff is exact. Its transform admits an integrable majorant even
after a small power of the height has been inserted. -/
noncomputable section
open MeasureTheory Filter Complex GoldbachSmoothing
namespace K3.Mellin

def line (σ t : ℝ) : ℂ := (σ:ℂ) + (t:ℂ)*I

@[simp] theorem line_re (σ t : ℝ) : (line σ t).re = σ := by simp [line]
@[simp] theorem line_im (σ t : ℝ) : (line σ t).im = t := by simp [line]

def H (t : ℝ) := 1 + |t|

theorem H_one (t : ℝ) : 1 ≤ H t := le_add_of_nonneg_right (abs_nonneg _)
theorem H_pos (t : ℝ) : 0 < H t := zero_lt_one.trans_le (H_one t)
theorem H_add (x y : ℝ) : H (x+y) ≤ H x * H y := by
  unfold H
  linarith only [abs_add_le x y,mul_nonneg (abs_nonneg x) (abs_nonneg y)]

theorem line_denom {σ : ℝ} (hs : 0 < σ) (hs' : σ ≤ 1) (t : ℝ) :
    σ * H t ≤ 2*‖line σ t‖ ∧ H t ≤ 2*‖line σ t + 1‖ := by
  have h1 := re_le_norm (line σ t)
  have h2 := abs_im_le_norm (line σ t)
  have h3 := re_le_norm (line σ t+1)
  have h4 := abs_im_le_norm (line σ t+1)
  simp only [add_re,add_im,line_re,line_im,one_re,one_im,add_zero] at h1 h2 h3 h4
  unfold H
  constructor
  · linarith only [h1,h2,mul_le_of_le_one_left (abs_nonneg t) hs']
  · linarith only [h3,h4,hs]

theorem two_kernel_bounds {σ x : ℝ} (hx : 0 < x) (hs : 0 < σ)
    (hs' : σ ≤ 1) (t : ℝ) :
    ‖GoldbachSmoothing.kernel x 1 (line σ t)‖ * H t ≤ 8/σ * (x+1)^σ ∧
    ‖GoldbachSmoothing.kernel x 1 (line σ t)‖ * H t * H t ≤ 8/σ * (x+1)^σ * (x+1) := by
  have hz : 0 < (line σ t).re := by simpa using hs
  obtain ⟨ha,hb⟩ := line_denom hs hs' t
  have ht := H_pos t
  have h := norm_kernel_le hx zero_lt_one hz
  rw [line_re] at h
  have h' := norm_kernel_le_tail hx zero_lt_one (s:=line σ t)
  rw [one_mul,line_re] at h'
  have hc : 0 < ‖line σ t‖ := by linarith only [ha,mul_pos hs ht]
  have hd : 0 < ‖line σ t+1‖ := by linarith only [hb,ht]
  have hp : 0 < (x+1)^σ := by positivity
  constructor
  · rw [div_mul_eq_mul_div,le_div_iff₀ hs]
    have h1 := (le_div_iff₀ hc).mp h
    linarith only [h1,hp,mul_le_mul_of_nonneg_left ha (norm_nonneg (GoldbachSmoothing.kernel x 1 (line σ t)))]
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hs]
    have h2 := (le_div_iff₀ (mul_pos hc hd)).mp h'
    have hu := Real.rpow_le_rpow hx.le (show x ≤ x+1 by linarith)
      (show 0 ≤ σ+1 by positivity)
    rw [Real.rpow_add_one (by positivity : x+1≠0)] at hu h2
    have he := mul_le_mul ha hb ht.le (by positivity)
    linarith only [hu,h2,mul_le_mul_of_nonneg_left he (norm_nonneg (GoldbachSmoothing.kernel x 1 (line σ t)))]

theorem interpolate {y C X B α : ℝ} (hc : 0 ≤ C)
    (hx : 0 < X) (hb : 0 < B) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (h1 : y*B ≤ C) (h2 : y*B*B ≤ C*X) :
    y ≤ C * X^α * B^(-(1+α)) := by
  rw [Real.rpow_neg hb.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    Real.rpow_add hb,Real.rpow_one,← mul_assoc]
  rcases le_total B X with h|h
  · exact mul_le_mul h1 (Real.rpow_le_rpow hb.le h ha) (by positivity) hc
  · apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hb (1-α))
    rw [mul_assoc,← Real.rpow_add hb,add_sub_cancel,Real.rpow_one]
    apply h2.trans
    have ht := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le h (sub_nonneg.mpr ha'))
      (show 0 ≤ C*X^α by positivity)
    rw [mul_assoc C,← Real.rpow_add hx,add_sub_cancel,Real.rpow_one] at ht
    exact ht

theorem kernel_bound {σ x α : ℝ} (hx : 0 < x) (hs : 0 < σ) (hs' : σ ≤ 1)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (t : ℝ) :
    ‖GoldbachSmoothing.kernel x 1 (line σ t)‖ ≤ 8/σ * (x+1)^(σ+α) * H t ^ (-(1+α)) := by
  rw [Real.rpow_add (by positivity : 0 < x+1),← mul_assoc]
  have h := two_kernel_bounds hx hs hs' t
  exact interpolate (by positivity) (by positivity) (H_pos t) ha ha' h.1 h.2

theorem decay_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun t => H t ^ (-(1+a))) := by
  simpa only [H,Real.norm_eq_abs] using
    integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=1+a) (by simp [ha])

theorem cut_at_integer (x n : ℕ) :
    GoldbachSmoothing.cutoff x 1 n = if n ≤ x then (1:ℂ) else 0 := by
  split
  next h => exact cutoff_eq_one zero_lt_one (Nat.cast_le.mpr h)
  next h => exact cutoff_eq_zero zero_le_one (by exact_mod_cast (show x+1 ≤ n by omega))

end K3.Mellin
end

/-! A norm estimate for vertical Mellin inversion with an arbitrary
factor bounded by a small power of the height. -/
noncomputable section
open MeasureTheory Filter Complex GoldbachSmoothing
namespace K3.Mellin

def integralAt (x σ : ℝ) (f : ℝ → ℂ) : ℂ :=
  (1/(2*Real.pi)) • (∫ t : ℝ, f t * GoldbachSmoothing.kernel x 1 (line σ t))

def edgeFactor (σ e : ℝ) :=
  1/(2*Real.pi) * (8/σ) * (∫ t : ℝ, H t ^ (-(1+e)))

theorem edgeFactor_nonneg {σ : ℝ} (hs : 0 < σ) (e : ℝ) : 0 ≤ edgeFactor σ e := by
  apply mul_nonneg (by positivity)
  exact integral_nonneg fun t => Real.rpow_nonneg (H_pos t).le _

theorem integrand_bound {x σ B e : ℝ} (hx : 0 < x) (hs : 0 < σ) (hs' : σ ≤ 1)
    (he : 0 < e) (he' : 2*e ≤ 1) (hb : 0 ≤ B) {t : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ B*H t^e) :
    ‖z * GoldbachSmoothing.kernel x 1 (line σ t)‖ ≤
      8/σ*B*(x+1)^(σ+2*e) * H t^(-(1+e)) := by
  have ht := H_pos t
  rw [norm_mul]
  apply (mul_le_mul hz (kernel_bound hx hs hs' (by positivity) he' t)
    (norm_nonneg _) (by positivity)).trans
  calc
    _ = 8/σ*B*(x+1)^(σ+2*e)*(H t^e * H t^(-(1+2*e))) := by ring
    _ = _ := by rw [← Real.rpow_add ht,show e + -(1+2*e) = -(1+e) by ring]
  exact le_rfl

theorem integralAt_bound {x σ B e : ℝ} (hx : 0 < x) (hs : 0 < σ) (hs' : σ ≤ 1)
    (he : 0 < e) (he' : 2*e ≤ 1) (hb : 0 ≤ B) {f : ℝ → ℂ}
    (hf : ∀ t, ‖f t‖ ≤ B*H t^e) :
    ‖integralAt x σ f‖ ≤ edgeFactor σ e * B * (x+1)^(σ+2*e) := by
  have hp : 0 ≤ 1/(2*Real.pi) := by positivity
  have h := (decay_integrable he).const_mul (8/σ*B*(x+1)^(σ+2*e))
  have ht := norm_integral_le_of_norm_le h
    (Eventually.of_forall (fun t => integrand_bound hx hs hs' he he' hb (hf t)))
  rw [integralAt,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
  apply (mul_le_mul_of_nonneg_left ht hp).trans
  rw [integral_const_mul,edgeFactor]
  exact le_of_eq (by ring)

def cutFactor (σ e : ℝ) := edgeFactor σ e * (2:ℝ)^(σ+2*e)

theorem cutFactor_nonneg {σ : ℝ} (hs : 0 < σ) (e : ℝ) : 0 ≤ cutFactor σ e :=
  mul_nonneg (edgeFactor_nonneg hs _) (by positivity)

theorem integralAt_mono {N X : ℕ} {σ e B : ℝ} (hx : 0 < X) (hle : X ≤ N)
    (hs : 0 < σ) (hs' : σ ≤ 1) (he : 0 < e) (he' : 2*e ≤ 1) (hb : 0 ≤ B) {f : ℝ → ℂ}
    (hf : ∀ t, ‖f t‖ ≤ B*H t^e) :
    ‖integralAt X σ f‖ ≤ cutFactor σ e * B * power N (σ+2*e) := by
  apply (integralAt_bound (by positivity : 0 < (X:ℝ)) hs hs' he he' hb hf).trans
  have hc : (X:ℝ)+1 ≤ 2*N := by exact_mod_cast (show X+1 ≤ 2*N by omega)
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hc
    (show 0 ≤ σ+2*e by positivity)) (mul_nonneg (edgeFactor_nonneg hs e) hb)).trans
  rw [Real.mul_rpow (by norm_num) (by positivity),cutFactor,power]
  exact le_of_eq (by ring)

theorem cut_recover {X n : ℕ} (hx : 0 < X) (hn : 0 < n) {σ : ℝ} (hs : 0 < σ) :
    integralAt X σ (fun t => (n:ℂ)^(-line σ t)) =
      if n ≤ X then (1:ℂ) else 0 := by
  have h := mellinInv_kernel_eq (Nat.cast_pos.mpr hx) zero_lt_one hs (Nat.cast_pos.mpr hn)
  rw [cut_at_integer] at h
  simpa only [integralAt,mellinInv, line, smul_eq_mul,ofReal_natCast] using h

theorem cut_integrable {X n : ℕ} (hx : 0 < X) (hn : 0 < n) {σ : ℝ} (hs : 0 < σ) :
    Integrable (fun t => (n:ℂ)^(-line σ t)*GoldbachSmoothing.kernel X 1 (line σ t)) := by
  have h : Integrable (fun t => GoldbachSmoothing.kernel X 1 (line σ t)) :=
    kernel_verticalIntegrable (Nat.cast_pos.mpr hx) zero_lt_one hs
  apply (h.norm.const_mul (power n (-σ))).mono'
  · have hc : Continuous (fun t => (n:ℂ)^(-line σ t)) := by
      unfold line
      exact Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr hn.ne'))
    exact hc.aestronglyMeasurable.mul h.aestronglyMeasurable
  · filter_upwards with t
    rw [norm_mul,Complex.norm_natCast_cpow_of_pos hn,neg_re,line_re]

end K3.Mellin
end

/-! Translation of a line of integration in a strip free of poles.
The same integrable envelope is imposed throughout the strip. -/
noncomputable section
open MeasureTheory Filter Complex
open scoped Topology Interval
namespace K3.Mellin

theorem horizontal_limit {a b C e : ℝ} (hab : a ≤ b) (he : 0 < e) {f : ℂ → ℂ}
    (hb : ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, ‖f (line σ t)‖ ≤ C * H t ^ (-(1+e)))
    {u : ℝ → ℝ} (hu : Tendsto (fun t => H (u t)) atTop atTop) :
    Tendsto (fun t => ∫ x : ℝ in a..b, f (line x (u t))) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_neg_atTop (show 0 < 1+e by positivity)).comp hu
  have hl := (ht.const_mul C).mul_const |b-a|
  simp only [Function.comp_def,mul_zero,zero_mul] at hl
  apply squeeze_zero_norm' _ hl
  filter_upwards with t
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le hab] at hx
  exact hb x ⟨hx.1.le,hx.2⟩ _

theorem move_vertical {a b C e : ℝ} (hab : a ≤ b) (he : 0 < e) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, z.re ∈ Set.Icc a b → DifferentiableAt ℂ f z)
    (hb : ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, ‖f (line σ t)‖ ≤ C * H t ^ (-(1+e))) :
    (∫ t : ℝ, f (line b t)) = ∫ t : ℝ, f (line a t) := by
  have hi (σ : ℝ) (hs : σ ∈ Set.Icc a b) :
      Integrable (fun t => f (line σ t)) := by
    have hc : Continuous (fun t => f (line σ t)) := by
      rw [continuous_iff_continuousAt]
      exact fun t => (hf (line σ t) (by rwa [line_re])).continuousAt.comp
        (f:=fun t => line σ t) (by unfold line;fun_prop)
    exact ((decay_integrable he).const_mul C).mono' hc.aestronglyMeasurable
      (Eventually.of_forall (hb σ hs))
  have hh : Tendsto H atTop atTop := by
    apply tendsto_atTop_mono (f:=id) _ tendsto_id
    intro t
    exact (le_abs_self t).trans (le_add_of_nonneg_left zero_le_one)
  have hLo := horizontal_limit hab he hb (u:=fun t => -t) (by unfold H at *;simpa using hh)
  have hHi := horizontal_limit hab he hb (u:=id) hh
  have hleft := intervalIntegral_tendsto_integral (hi a ⟨le_rfl,hab⟩)
    (tendsto_neg_atTop_atBot (G:=ℝ)) tendsto_id
  have hright := intervalIntegral_tendsto_integral (hi b ⟨hab,le_rfl⟩)
    (tendsto_neg_atTop_atBot (G:=ℝ)) tendsto_id
  have ht := hleft.add ((hLo.sub hHi).const_mul I)
  rw [sub_self,mul_zero,add_zero] at ht
  apply tendsto_nhds_unique hright
  apply ht.congr'
  filter_upwards with t
  have hd : DifferentiableOn ℂ f ([[a,b]] ×ℂ [[-t,t]]) := by
    intro z hz
    rw [mem_reProdIm,Set.uIcc_of_le hab] at hz
    exact (hf z hz.1).differentiableWithinAt
  have hr : Goldbach.rectBoundaryIntegral f a b (-t) t = 2 * (Real.pi : ℂ) * I * 0 := by
    rw [mul_zero]
    simpa only [Goldbach.rectBoundaryIntegral,smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,-t⟩ ⟨b,t⟩ hd
  simpa only [line,id_eq,mul_zero,add_zero] using
    (Goldbach.right_vertical_integral_of_rect hr).symm

end K3.Mellin
end

/-! The logarithmic derivative on a shifted strip. All estimates
are uniform in the modulus, the character and the imaginary shift. -/
noncomputable section
open Complex DirichletCharacter
namespace K3.Mellin

def shiftedLog {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (w z : ℂ) :=
  -logDeriv (LFunction χ) (w+z)

theorem shifted_diff (hGRH : Goldbach.GRH) {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hc : χ ≠ 1) {w z : ℂ}
    (hw : 1/2 < w.re) (hs : 0 < z.re) :
    DifferentiableAt ℂ (shiftedLog χ w) z := by
  have hn : LFunction χ (w+z) ≠ 0 := by
    intro h
    have h' : Goldbach.regularizedL χ (w+z) = 0 := by
      simpa only [Goldbach.regularizedL,ite_eq_right hc] using h
    have he := Goldbach.regularizedL_zero_line χ hGRH (by rw [add_re];linarith) h'
    rw [add_re] at he
    linarith
  have hf := (differentiable_LFunction hc).analyticAt (w+z)
  have hl : DifferentiableAt ℂ (logDeriv (LFunction χ)) (w+z) :=
    hf.deriv.differentiableAt.div hf.differentiableAt hn
  exact (hl.comp z (show DifferentiableAt ℂ (fun s => w+s) z by fun_prop)).neg

theorem log_argument {m : ℕ} [NeZero m] {e : ℝ} (he : 0 < e) (u t : ℝ) :
    Real.log (2*(m:ℝ)*(2+|u+t|)) ≤ (4:ℝ)^e/e * power m e * H u^e * H t^e := by
  have hm : 0 < m := NeZero.pos _
  have hu := H_pos u
  have ht := H_pos t
  have h : 2*(m:ℝ)*(2+|u+t|) ≤ 4*m*H u*H t := by
    have hh : 2+|u+t| ≤ 2*(H u*H t) := by
      have h1 := H_add u t
      unfold H at *
      linarith only [h1,abs_nonneg (u+t)]
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) m)]
  apply (Real.log_le_log (by positivity) h).trans
  apply (Real.log_le_rpow_div (by positivity) he).trans
  rw [Real.mul_rpow (by positivity) ht.le,Real.mul_rpow (by positivity) hu.le,
    Real.mul_rpow (by norm_num) (by positivity),power]
  exact le_of_eq (by ring)

theorem strip_bound (hGRH : Goldbach.GRH) {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 →
      ∀ w : ℂ, 1/2+d ≤ w.re → w.re ≤ 1 → ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∀ t : ℝ,
      ‖shiftedLog χ w (line σ t)‖ ≤ A*power m e*H w.im^e*H t^e := by
  obtain ⟨C,hC,h⟩ := Goldbach.norm_logDeriv_regularizedL_le
  refine ⟨C*(1+d⁻¹)*((4:ℝ)^e/e),by positivity,?_⟩
  intro m _ χ hc w hw hw' σ hs hs' t
  let s := w + line σ t
  have hr : s.re = w.re+σ := by simp [s]
  have hi : s.im = w.im+t := by simp [s]
  have hgap (ρ : ℂ) (hρ : 0 < ρ.re) (h0 : Goldbach.regularizedL χ ρ = 0) :
      d ≤ ‖(⟨s.re,s.im⟩:ℂ)-ρ‖ := by
    apply le_trans _ (re_le_norm _)
    rw [sub_re,Goldbach.regularizedL_zero_line χ hGRH hρ h0]
    change d ≤ s.re - 1/2
    linarith only [hw,hr,hs]
  have hv := h m χ s.im s.re d (by linarith) (by linarith) hd hgap
  change ‖logDeriv (Goldbach.regularizedL χ) s‖ ≤ _ at hv
  rw [Goldbach.regularizedL,ite_eq_right hc,hi] at hv
  rw [shiftedLog,norm_neg]
  apply hv.trans
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (log_argument (m:=m) he w.im t) hC.le) (by positivity : 0 ≤ 1+d⁻¹)
  exact ht.trans_eq (by ring)

theorem move_kernel {a x B e : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hx : 0 < x)
    (he : 0 < e) (he' : 2*e ≤ 1) (hB : 0 ≤ B) {g : ℂ → ℂ}
    (hg : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ g z)
    (hb : ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∀ t, ‖g (line σ t)‖ ≤ B * H t^e) :
    integralAt x 1 (fun t => g (line 1 t)) = integralAt x a (fun t => g (line a t)) := by
  unfold integralAt
  apply congrArg (fun z : ℂ => (1/(2*Real.pi)) • z)
  refine move_vertical (C:=8/a*B*(x+1)^((1:ℝ)+2*e)) (f:=fun z =>
    g z * GoldbachSmoothing.kernel x 1 z) ha' he ?_ ?_
  · intro z hz
    have h := ha.trans_le hz.1
    exact (hg z h).mul ((GoldbachSmoothing.kernel_analytic hx zero_lt_one) z h).differentiableAt
  · intro σ hs t
    have hp := ha.trans_le hs.1
    apply (integrand_bound hx hp hs.2 he he' hB (hb σ hp hs.2 t)).trans
    have ht := H_pos t
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (add_le_add_left hs.2 _)) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) ha hs.1) hB

end K3.Mellin
end

/-! Apply the exact cutoff to the logarithmic derivative, and move
the line to a small positive real part. The imaginary part of w
is unrestricted. -/
noncomputable section
open Complex DirichletCharacter Finset GoldbachSmoothing
namespace K3.Mellin

def tilt (a : ℕ → ℂ) (w : ℂ) (n : ℕ) := a n * (n:ℂ)^(-w)

theorem tilt_zero {a : ℕ → ℂ} (ha : a 0 = 0) (w : ℂ) : tilt a w 0 = 0 := by
  rw [tilt,ha,zero_mul]

theorem tilt_term {a : ℕ → ℂ} (ha : a 0 = 0) (w s : ℂ) :
    LSeries.term (tilt a w) s = LSeries.term a (w+s) := by
  funext n
  rw [LSeries.term_def₀ (tilt_zero ha w),LSeries.term_def₀ ha,tilt]
  by_cases hn : n = 0
  · rw [hn,ha,zero_mul,zero_mul,zero_mul]
  · rw [neg_add,Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn),mul_assoc]

theorem integer_cutoff {X : ℕ} (a : ℕ → ℂ) (ha : a 0 = 0) :
    (∑' n : ℕ, a n * GoldbachSmoothing.cutoff X 1 n) =
      ∑ n ∈ Ioc 0 X, a n := by
  rw [tsum_eq_sum (s:=Ioc 0 X)]
  · exact sum_congr rfl fun n h => by
      rw [cut_at_integer,ite_eq_left (mem_Ioc.mp h).2,mul_one]
  · intro n h
    rw [cut_at_integer]
    by_cases hn : n ≤ X
    · have hz : n = 0 := Nat.eq_zero_of_not_pos (fun hp => h (mem_Ioc.mpr ⟨hp,hn⟩))
      rw [hz,ha,zero_mul]
    · rw [ite_eq_right hn,mul_zero]

def lambdaPrefix {m : ℕ} (χ : DirichletCharacter ℂ m) (w : ℂ) (X : ℕ) :=
  ∑ n ∈ Ioc 0 X, tilt (twistedCoefficient χ) w n

theorem lambda_vertical {m X : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (hx : 0 < X)
    {w : ℂ} (hw : 0 < w.re) :
    lambdaPrefix χ w X = integralAt X 1 (fun t => shiftedLog χ w (line 1 t)) := by
  have h0 := twistedCoefficient_zero χ
  have ha : Summable fun n => ‖LSeries.term (tilt (twistedCoefficient χ) w) ((1:ℝ):ℂ) n‖ := by
    rw [tilt_term h0]
    exact summable_norm_iff.mpr (χ.LSeriesSummable_twist_vonMangoldt (by simp [hw]))
  have he (t : ℝ) : LSeries (tilt (twistedCoefficient χ) w) (line 1 t) =
      shiftedLog χ w (line 1 t) := by
    unfold LSeries
    rw [tilt_term h0]
    exact LSeries_twistedCoefficient_eq χ (by rw [add_re,line_re];linarith)
  rw [lambdaPrefix,← integer_cutoff _ (tilt_zero h0 w),
    cutoff_tsum_eq_vertical _ (tilt_zero h0 w) (Nat.cast_pos.mpr hx)
      zero_lt_one zero_lt_one ha,integralAt]
  simp only [line] at he ⊢
  simp only [he]

theorem lambda_bound (hGRH : Goldbach.GRH) {d e : ℝ}
    (hd : 0 < d) (he : 0 < e) (he' : 2*e ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (m : ℕ) [NeZero m], m ≤ N →
      ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 → ∀ w : ℂ, 1/2+d ≤ w.re → w.re ≤ 1 →
      ∀ X ≤ N, ‖lambdaPrefix χ w X‖ ≤ C * power N (4*e) * H w.im^e := by
  obtain ⟨A,hA,ha⟩ := strip_bound hGRH hd he
  have hC := cutFactor_nonneg he e
  refine ⟨cutFactor e e*A,mul_nonneg hC hA.le,?_⟩
  intro N m _ hm χ hc w hw hw' X hx
  have hN := (NeZero.pos m).trans_le hm
  have ht := H_pos w.im
  by_cases hp : 0 < X
  case neg =>
    rw [Nat.eq_zero_of_not_pos hp,lambdaPrefix,Ioc_self,sum_empty,norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC hA.le) (power_nonneg _ _)) (by positivity)
  have hb := ha m χ hc w hw hw'
  have he1 : e ≤ 1 := by linarith
  have hB : 0 ≤ A*power m e*H w.im^e :=
    mul_nonneg (mul_nonneg hA.le (power_nonneg _ _)) (by positivity)
  rw [lambda_vertical χ hp (by linarith),
    move_kernel he he1 (Nat.cast_pos.mpr hp) he he' hB
      (fun _ hs => shifted_diff hGRH hc (by linarith) hs) hb]
  apply (integralAt_mono hp hx he he1 he he' hB (hb e he he1)).trans
  have hm' : power m e ≤ power N e :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) he.le
  calc
    _ = (cutFactor e e*A)*(power m e*power N (e+2*e))*H w.im^e := by ring
    _ ≤ (cutFactor e e*A)*(power N e*power N (e+2*e))*H w.im^e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hm' (power_nonneg _ _)) (mul_nonneg hC hA.le)) (by positivity)
    _ = _ := by rw [power_mul hN,show e+(e+2*e)=4*e by ring]

end K3.Mellin
end

/-! The part of the shifted Mangoldt sum coming from proper prime
powers costs at most 4 log³ N in the estimates below. -/
noncomputable section
open Complex ArithmeticFunction Chebyshev Finset GoldbachSmoothing
namespace K3.Mellin

def properPower (w : ℂ) (n : ℕ) : ℝ :=
  if n.Prime then 0 else vonMangoldt n * power n (-w.re)

theorem proper_nonneg (w : ℂ) (n : ℕ) : 0 ≤ properPower w n :=
  ite_nonneg le_rfl (mul_nonneg vonMangoldt_nonneg (power_nonneg _ _))

theorem higher_point {w : ℂ} (hw : 1/2 ≤ w.re) {N p k : ℕ}
    (hp : p.Prime) (h : p ≤ N) (hk : 1 ≤ k) :
    properPower w (p^k) ≤ logn N*(p:ℝ)⁻¹ := by
  have hl : 0 ≤ logn N := Real.log_natCast_nonneg _
  rw [properPower]
  split
  · positivity
  next hn =>
    have hk' : 2 ≤ k := by
      by_contra! h'
      rw [show k = 1 by omega,pow_one] at hn
      exact hn hp
    rw [vonMangoldt_apply_pow (Nat.ne_of_gt hk),vonMangoldt_apply_prime hp]
    refine mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr h))
      ?_ (power_nonneg _ _) hl
    unfold power
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
      ← Real.rpow_neg_one (p:ℝ)]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le)
    have ht : (2:ℝ) ≤ k := by exact_mod_cast hk'
    nlinarith only [ht,hw]

theorem higher_row {N : ℕ} (hN : 0 < N) (hl : 1 ≤ logn N) {w : ℂ}
    (hw : 1/2 ≤ w.re) {k : ℕ} (hk : 1 ≤ k) :
    (∑ p ∈ (Ioc 0 ⌊(N:ℝ)^((1:ℝ)/k)⌋₊).filter Nat.Prime, properPower w (p^k)) ≤
      2 * logn N^2 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hx := Real.rpow_le_self_of_one_le hn ((div_le_one (zero_lt_one.trans_le h')).mpr h')
  have hu : ⌊(N:ℝ)^((1:ℝ)/k)⌋₊ ≤ N := Nat.floor_le_of_le hx
  have hs : (Ioc 0 ⌊(N:ℝ)^((1:ℝ)/k)⌋₊).filter Nat.Prime ⊆ Icc 1 N := by
    intro p hp
    obtain ⟨a,b⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨a,b.trans hu⟩
  have h0 := zero_lt_one.trans_le hl
  apply (sum_le_sum fun p hp => higher_point hw (mem_filter.mp hp).2
    (mem_Icc.mp (hs hp)).2 hk).trans
  apply (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by positivity)).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (harmonic_le_log le_rfl hl) h0.le).trans_eq (by ring)

theorem higher_sum {N : ℕ} (hN : 0 < N) (hl : 1 ≤ logn N) {w : ℂ}
    (hw : 1/2 ≤ w.re) :
    (∑ n ∈ Ioc 0 N, properPower w n) ≤ 4*logn N^3 := by
  have he : (∑ n ∈ (Ioc 0 N).filter IsPrimePow, properPower w n) =
      ∑ n ∈ Ioc 0 N, properPower w n := by
    apply sum_subset (filter_subset _ _)
    intro n hn h
    have hz : vonMangoldt n = 0 := vonMangoldt_eq_zero_iff.mpr
      (fun hi => h (mem_filter.mpr ⟨hn,hi⟩))
    simp [properPower,hz]
  have hs := sum_PrimePow_eq_sum_sum (properPower w) (Nat.cast_nonneg N)
  rw [Nat.floor_natCast] at hs
  rw [← he,hs]
  apply (sum_le_sum fun k hk => higher_row hN hl hw (mem_Icc.mp hk).1).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have h2 : 1/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hu : (↑⌊Real.log N / Real.log 2⌋₊:ℝ) ≤ 2*logn N := by
    apply (Nat.floor_le (div_nonneg (Real.log_natCast_nonneg _) (by linarith))).trans
    rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
    change logn N ≤ _
    linarith only [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hl)]
  exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2*logn N^2)).trans_eq (by ring)

def point {m : ℕ} (χ : DirichletCharacter ℂ m) (w : ℂ) (n : ℕ) : ℂ :=
  χ n * (n:ℂ)^(-w)

def thetaPrefix {m : ℕ} (χ : DirichletCharacter ℂ m) (w : ℂ) (X : ℕ) :=
  ∑ p ∈ X.primesLE, (logn p:ℂ) * point χ w p

theorem lambda_theta_gap {m N X : ℕ} (χ : DirichletCharacter ℂ m)
    (hN : 0 < N) (hl : 1 ≤ logn N) (hx : X ≤ N) {w : ℂ} (hw : 1/2 ≤ w.re) :
    ‖lambdaPrefix χ w X - thetaPrefix χ w X‖ ≤ 4*logn N^3 := by
  have ht : X.primesLE = (Ioc 0 X).filter Nat.Prime := by
    ext n
    simp only [Nat.mem_primesLE,mem_filter,mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  rw [lambdaPrefix,thetaPrefix,ht,sum_filter,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ ((sum_le_sum_of_subset_of_nonneg
    (Ioc_subset_Ioc_right (a:=0) hx) (fun n _ _ => proper_nonneg w n)).trans
      (higher_sum hN hl hw))
  refine sum_le_sum fun n hn => ?_
  simp only [tilt,twistedCoefficient,Pi.mul_apply,point,properPower]
  split
  next hp =>
    rw [vonMangoldt_apply_prime hp,logn,mul_comm (χ _),mul_assoc,sub_self,norm_zero]
  next =>
    rw [sub_zero,norm_mul,norm_mul,norm_real,Real.norm_eq_abs,
      abs_of_nonneg vonMangoldt_nonneg,norm_natCast_cpow_of_pos (mem_Ioc.mp hn).1,neg_re]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left vonMangoldt_nonneg
      (χ.norm_le_one _)) (power_nonneg _ _)

end K3.Mellin
end

/-! Removing the logarithm in the prime sum, by finite partial
summation with a decreasing multiplier. -/
noncomputable section
open Finset Complex
namespace K3.Mellin

theorem partial_remainder {L U : ℕ} (hLU : L < U) (v : ℕ → ℝ) (a : ℕ → ℂ)
    {D : ℝ} (hv : ∀ k, L < k → k < U → v (k+1) ≤ v k)
    (ha : ∀ k, L < k → k ≤ U → ‖∑ n ∈ Ioc L k, a n‖ ≤ D) :
    ‖(∑ n ∈ Ioc L U, (v n:ℂ) * a n) - (v U:ℂ) * (∑ n ∈ Ioc L U, a n)‖ ≤
      (v (L+1) - v U) * D := by
  induction U, hLU using Nat.le_induction with
  | base => simp
  | succ U h ih =>
    have ht : L < U := h
    have hp := sub_nonneg.mpr (hv U ht (Nat.lt_succ_self _))
    have he : ‖((v U:ℂ)-v (U+1)) * (∑ n ∈ Ioc L U, a n)‖ ≤ (v U-v (U+1))*D := by
      rw [norm_mul,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (ha U ht (Nat.le_succ U)) hp
    have hh := ih (fun k hk hx => hv k hk (Nat.lt_succ_of_lt hx))
      (fun k hk hx => ha k hk (Nat.le_succ_of_le hx))
    have hd : (∑ n ∈ Ioc L (U+1), (v n:ℂ) * a n) - v (U+1) * (∑ n ∈ Ioc L (U+1),a n) =
        ((∑ n ∈ Ioc L U, (v n:ℂ) * a n) - v U * (∑ n ∈ Ioc L U, a n)) +
        ((v U:ℂ) - v (U+1)) * (∑ n ∈ Ioc L U, a n) := by
      rw [sum_Ioc_succ_top ht.le,sum_Ioc_succ_top ht.le]
      ring
    rw [hd]
    exact (norm_add_le _ _).trans ((add_le_add hh he).trans_eq (by ring))

theorem partial_bound {L U : ℕ} (hLU : L < U) (v : ℕ → ℝ) (a : ℕ → ℂ)
    {D : ℝ} (hU : 0 ≤ v U) (hv : ∀ k, L < k → k < U → v (k+1) ≤ v k)
    (ha : ∀ k, L < k → k ≤ U → ‖∑ n ∈ Ioc L k, a n‖ ≤ D) :
    ‖∑ n ∈ Ioc L U, (v n:ℂ) * a n‖ ≤ v (L+1) * D := by
  have he := partial_remainder hLU v a hv ha
  have ht : ‖(v U:ℂ)*(∑ n ∈ Ioc L U, a n)‖ ≤ v U*D := by
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hU]
    exact mul_le_mul_of_nonneg_left (ha U hLU le_rfl) hU
  have hs := (norm_add_le _ _).trans (add_le_add he ht)
  rw [sub_add_cancel] at hs
  exact hs.trans_eq (by ring)

theorem primes_as_filter (N : ℕ) :
    N.primesLE = (Ioc 1 N).filter Nat.Prime := by
  ext n
  simp only [Nat.mem_primesLE,mem_filter,mem_Ioc]
  exact ⟨fun h => ⟨⟨h.2.one_lt,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩

theorem prime_partial {m N : ℕ} (χ : DirichletCharacter ℂ m) (w : ℂ)
    (hN : 1 < N) {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ X ≤ N, ‖thetaPrefix χ w X‖ ≤ D) :
    ‖∑ p ∈ N.primesLE, point χ w p‖ ≤ 2*D := by
  let a (n : ℕ) := if n.Prime then (logn n:ℂ)*point χ w n else 0
  let v (n : ℕ) := (logn n)⁻¹
  have he (X : ℕ) (_ : 1 < X) (hx : X ≤ N) : ‖∑ n ∈ Ioc 1 X, a n‖ ≤ D := by
    simpa only [a,thetaPrefix,primes_as_filter,sum_filter] using h X hx
  have hv (n : ℕ) (hn : 1 < n) (_ : n < N) : v (n+1) ≤ v n := by
    apply inv_anti₀ (show 0 < logn n from Real.log_pos (Nat.one_lt_cast.mpr hn))
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_succ _))
  have ht : (v 2) ≤ 2 := by
    simp only [v,logn,Nat.cast_ofNat]
    rw [inv_le_iff_one_le_mul₀ (by linarith only [Real.log_two_gt_d9] : 0 < Real.log 2)]
    linarith only [Real.log_two_gt_d9]
  have hp : 0 ≤ v N := inv_nonneg.mpr (Real.log_natCast_nonneg _)
  apply le_trans _ ((partial_bound hN v a hp hv he).trans (mul_le_mul_of_nonneg_right ht hd))
  rw [primes_as_filter,sum_filter]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro n hn
  have hl : 0 < logn n := Real.log_pos (Nat.one_lt_cast.mpr (mem_Ioc.mp hn).1)
  unfold v a
  split
  · rw [ofReal_inv,← mul_assoc,inv_mul_cancel₀ (ofReal_ne_zero.mpr hl.ne'),one_mul]
  · rw [mul_zero]

end K3.Mellin
end

/-! Uniform non-principal prime polynomials on the half strip.
In particular the height can be a sum of several independent
Mellin variables. -/
noncomputable section
open Filter Finset
namespace K3.Mellin

theorem H_pow_mono {u v a b : ℝ} (hu : H u ≤ H v) (ha : 0 ≤ a) (hb : a ≤ b) :
    H u^a ≤ H v^b :=
  (Real.rpow_le_rpow (H_pos _).le hu ha).trans
    (Real.rpow_le_rpow_of_exponent_le (H_one _) hb)

theorem H_pow_one (t : ℝ) {a : ℝ} (ha : 0 ≤ a) : 1 ≤ H t^a :=
  Real.one_le_rpow (H_one _) ha

theorem prime_height (hGRH : Goldbach.GRH) {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) [NeZero m], m ≤ N →
      ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 → ∀ w : ℂ, 1/2+d ≤ w.re → w.re ≤ 1 →
      ‖∑ p ∈ N.primesLE, point χ w p‖ ≤ power N ε * H w.im^ε := by
  let e := min (ε/8) (1/2)
  have he : 0 < e := by unfold e;positivity
  have h1 : 2*e ≤ 1 := by linarith only [show e ≤ 1/2 from min_le_right _ _]
  have h2 : 4*e ≤ ε/2 := by linarith only [show e ≤ ε/8 from min_le_left _ _]
  obtain ⟨C,hC,hh⟩ := lambda_bound hGRH hd he h1
  filter_upwards [absorb_log 3 4 (half_pos hε),const_power (2*(C+1)) (half_pos hε),
    logn_top.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1]
    with N hl hc hn hN
  intro m _ hm χ hχ w hw hw'
  have h0 := zero_lt_one.trans hN
  let V := power N (ε/2) * H w.im^ε
  have hp := H_pos w.im
  have hv : 0 ≤ V := mul_nonneg (power_nonneg _ _) (by positivity)
  have ht (X : ℕ) (hx : X ≤ N) : ‖thetaPrefix χ w X‖ ≤ (C+1)*V := by
    have ha := hh m hm χ hχ w hw hw' X hx
    have hb := (lambda_theta_gap χ h0 hn hx (show 1/2 ≤ w.re by linarith)).trans hl
    have hu : ‖lambdaPrefix χ w X‖ ≤ C*V := by
      rw [mul_assoc] at ha
      apply ha.trans
      exact mul_le_mul_of_nonneg_left (mul_le_mul (power_mono h0 h2)
        (H_pow_mono le_rfl he.le (by linarith)) (by positivity) (power_nonneg _ _)) hC
    have hi : ‖lambdaPrefix χ w X - thetaPrefix χ w X‖ ≤ V := hb.trans
      (le_mul_of_one_le_right (power_nonneg _ _) (H_pow_one _ hε.le))
    have hj := (norm_sub_le _ _).trans (add_le_add hu hi)
    rw [sub_sub_cancel] at hj
    exact hj.trans_eq (by ring)
  apply (prime_partial χ w hN (mul_nonneg (by positivity) hv) ht).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hc hv).trans
  unfold V
  rw [← mul_assoc,power_mul h0,add_halves]

end K3.Mellin
end

/-! A class of weights on prime tuples stable under finite linear
combinations. In later modules it is also closed under a restriction
on the product of any specified subset of the coordinates. -/
noncomputable section
open Filter Finset Complex
open scoped Classical
namespace K3.Mellin

def box (N k : ℕ) := Fintype.piFinset (fun _ : Fin k => N.primesLE)

theorem box_prime {N k : ℕ} {p : Fin k → ℕ} (hp : p ∈ box N k) (j : Fin k) :
    p j ≤ N ∧ (p j).Prime :=
  Nat.mem_primesLE.mp (Fintype.mem_piFinset.mp hp j)

def word {m k : ℕ} (χ : DirichletCharacter ℂ m) (z : Fin k → ℂ) (p : Fin k → ℕ) :=
  ∏ j, point χ (z j) (p j)

abbrev Weight (k : ℕ) := ℕ → (Fin k → ℕ) → ℝ

def poly {m k : ℕ} (χ : DirichletCharacter ℂ m) (z : Fin k → ℂ) (N : ℕ)
    (F : Weight k) :=
  ∑ p ∈ box N k, word χ z p * (F N p:ℂ)

structure Strip {k : ℕ} (d R : ℝ) (z : Fin k → ℂ) : Prop where
  one : 1 ≤ R
  lower : ∀ j, 1/2+d ≤ (z j).re
  upper : ∀ j, (z j).re ≤ 1-d
  height : ∀ j, H (z j).im ≤ R

def Bound {k : ℕ} (F : Weight k) : Prop :=
  ∀ d ε : ℝ, 0 < d → 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) [NeZero m], m ≤ N →
    ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
    ∀ (R : ℝ) (z : Fin k → ℂ), Strip d R z →
      ‖poly χ z N F‖ ≤ power N ε * R^ε

theorem initial_bound (hGRH : Goldbach.GRH) (k : ℕ) :
    Bound (k:=k) (fun _ _ => 1) := by
  intro d ε hd hε
  let e := ε / ((k:ℝ)+1)
  have he : 0 < e := by unfold e;positivity
  have hk : e*(k:ℝ) ≤ ε := by
    have hu : e*((k:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [hu,he]
  filter_upwards [prime_height hGRH hd he,eventually_gt_atTop 0] with N hp hn
  intro m _ hm χ hc R z hs
  have hr := zero_lt_one.trans_le hs.one
  have ht (j : Fin k) (_ : j ∈ univ) :
      ‖∑ p ∈ N.primesLE, point χ (z j) p‖ ≤ power N e * R^e :=
    (hp m hm χ hc (z j) (hs.lower j) (by linarith only [hs.upper j,hd])).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (H_pos _).le (hs.height j) he.le) (power_nonneg _ _))
  simp only [poly,word,ofReal_one,mul_one,box,
    sum_prod_piFinset N.primesLE (fun j => point χ (z j)),norm_prod]
  apply (prod_le_prod₀ (fun _ _ => norm_nonneg _) ht).trans
  rw [prod_const,card_univ,Fintype.card_fin,mul_pow,power_pow hn,
    ← Real.rpow_mul_natCast hr.le]
  exact mul_le_mul (power_mono hn hk) (Real.rpow_le_rpow_of_exponent_le hs.one hk)
    (by positivity) (power_nonneg _ _)

variable {k : ℕ} {F G : Weight k}

theorem Bound.congr (h : Bound F) (he : ∀ᶠ N : ℕ in atTop, ∀ p ∈ box N k, F N p = G N p) :
    Bound G := by
  intro d ε hd hε
  filter_upwards [h d ε hd hε,he] with N hn ht
  intro m _ hm χ hc R z hs
  apply le_trans _ (hn m hm χ hc R z hs)
  have he' : poly χ z N G = poly χ z N F := sum_congr rfl fun p hp => by rw [ht p hp]
  rw [he']

theorem Bound.zero : Bound (k:=k) (fun _ _ => 0) := by
  intro d ε hd hε
  filter_upwards with N
  intro m _ hm χ hc R z hs
  simp only [poly,ofReal_zero,mul_zero,sum_const_zero,norm_zero]
  exact mul_nonneg (power_nonneg _ _) (Real.rpow_nonneg (zero_le_one.trans hs.one) _)

theorem absorb_half {N : ℕ} {C R ε : ℝ} (hn : 0 < N) (hr : 1 ≤ R)
    (he : 0 < ε) (hc : C ≤ power N (ε/2)) :
    C * (power N (ε/2) * R^(ε/2)) ≤ power N ε * R^ε := by
  rw [← mul_assoc]
  have hp : 0 < R := zero_lt_one.trans_le hr
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hr (by linarith))
    (by positivity) (power_nonneg _ _)
  apply (mul_le_mul_of_nonneg_right hc (power_nonneg _ _)).trans
  rw [power_mul hn,add_halves]

theorem Bound.sub (h : Bound F) (g : Bound G) :
    Bound (fun N p => F N p-G N p) := by
  intro d ε hd hε
  filter_upwards [h d _ hd (half_pos hε),g d _ hd (half_pos hε),
    const_power 2 (half_pos hε),eventually_gt_atTop 0] with N hf hg ht hn
  intro m _ hm χ hc R z hs
  simp only [poly,ofReal_sub,mul_sub,sum_sub_distrib]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (hf m hm χ hc R z hs) (hg m hm χ hc R z hs)).trans
  rw [← two_mul]
  exact absorb_half hn hs.one hε ht

theorem Bound.scale (h : Bound F) (c : ℝ) :
    Bound (fun N p => c * F N p) := by
  intro d ε hd hε
  filter_upwards [h d _ hd (half_pos hε),const_power |c| (half_pos hε),
    eventually_gt_atTop 0] with N hf ht hn
  intro m _ hm χ hc R z hs
  have he : poly χ z N (fun N p => c*F N p) = (c:ℂ)*poly χ z N F := by
    rw [poly,poly,mul_sum]
    exact sum_congr rfl fun p _ => by rw [ofReal_mul,mul_left_comm]
  rw [he,norm_mul,norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hf m hm χ hc R z hs) (abs_nonneg _)).trans
    (absorb_half hn hs.one hε ht)

theorem Bound.add (h : Bound F) (g : Bound G) :
    Bound (fun N p => F N p+G N p) :=
  (h.sub (g.scale (-1))).congr (Eventually.of_forall fun _ _ _ => by ring)

theorem Bound.sum {ι : Type*} (s : Finset ι) (f : ι → Weight k) (hf : ∀ i ∈ s, Bound (f i)) :
    Bound (fun N p => ∑ i ∈ s, f i N p) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Bound.zero (k:=k))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

end K3.Mellin
end

/-! Separating an integer inequality in a finite complex sum.
At X=0 the sum is empty because the arguments are positive. -/
noncomputable section
open Finset MeasureTheory Complex GoldbachSmoothing
namespace K3.Mellin

theorem finite_inversion {ι : Type*} (s : Finset ι) (f : ι → ℂ) (n : ι → ℕ)
    (hn : ∀ i ∈ s, 0 < n i) {X : ℕ} (hx : 0 < X) {σ : ℝ} (hs : 0 < σ) :
    (∑ i ∈ s, if n i ≤ X then f i else 0) =
    integralAt X σ (fun t => ∑ i ∈ s, f i * (n i:ℂ)^(-line σ t)) := by
  have hi (i) (h : i ∈ s) :
      Integrable (fun t => (f i * (n i:ℂ)^(-line σ t))*GoldbachSmoothing.kernel X 1 (line σ t)) := by
    simpa only [mul_assoc] using (cut_integrable hx (hn i h) hs).const_mul (f i)
  simp only [integralAt,sum_mul]
  rw [integral_finsetSum _ hi,Finset.smul_sum]
  apply sum_congr rfl
  intro i h
  have he : (if n i ≤ X then f i else 0) = f i * (if n i ≤ X then (1:ℂ) else 0) := by
    split <;> simp
  rw [he,← cut_recover hx (hn i h) hs,integralAt]
  simp only [mul_assoc,integral_const_mul,mul_smul_comm]

theorem finite_bound {ι : Type*} (s : Finset ι) (f : ι → ℂ) (n : ι → ℕ)
    (hn : ∀ i ∈ s, 0 < n i) {N X : ℕ} (hx : X ≤ N) {σ B e : ℝ}
    (hs : 0 < σ) (hs' : σ ≤ 1) (he : 0 < e) (he' : 2*e ≤ 1) (hb : 0 ≤ B)
    (hf : ∀ t, ‖∑ i ∈ s, f i * (n i:ℂ)^(-line σ t)‖ ≤ B*H t^e) :
    ‖∑ i ∈ s, if n i ≤ X then f i else 0‖ ≤ cutFactor σ e * B * power N (σ+2*e) := by
  by_cases h : 0 < X
  · rw [finite_inversion s f n hn h hs]
    exact integralAt_mono h hx hs hs' he he' hb hf
  · rw [sum_eq_zero (fun i hi => ite_eq_right (not_le.mpr
      (lt_of_le_of_lt (le_of_not_gt h) (hn i hi)))),norm_zero]
    exact mul_nonneg (mul_nonneg (cutFactor_nonneg hs _) hb) (power_nonneg _ _)

end K3.Mellin
end

/-! Multiplying by a power of a partial product translates exactly
the corresponding coordinates of the polynomial. -/
noncomputable section
open Finset Complex
namespace K3.Mellin

variable {k m N : ℕ}

def translateSet (s : Finset (Fin k)) (z : Fin k → ℂ) (w : ℂ) (j : Fin k) :=
  z j + if j ∈ s then w else 0

theorem translate_strip {z : Fin k → ℂ} {d R e : ℝ} (hz : Strip d R z)
    (he : 0 < e) (he' : e ≤ d/2) (s : Finset (Fin k)) (t : ℝ) :
    Strip (d/2) (R*H t) (translateSet s z (line e t)) := by
  have hr := zero_lt_one.trans_le hz.one
  refine ⟨one_le_mul_of_one_le_of_one_le hz.one (H_one _),?_,?_,?_⟩
  · intro j
    have h := hz.lower j
    unfold translateSet
    split <;> simp only [add_re,line_re,zero_re] <;> linarith
  · intro j
    have h := hz.upper j
    unfold translateSet
    split <;> simp only [add_re,line_re,zero_re] <;> linarith
  · intro j
    unfold translateSet
    split
    · rw [add_im,line_im]
      exact (H_add _ _).trans (mul_le_mul_of_nonneg_right (hz.height j) (H_pos t).le)
    · rw [add_zero]
      exact (hz.height j).trans (le_mul_of_one_le_right hr.le (H_one _))

theorem prod_cpow {ι : Type*} (s : Finset ι) (p : ι → ℕ) (w : ℂ) :
    ((↑(∏ j ∈ s, p j):ℂ)^w) = ∏ j ∈ s, (p j:ℂ)^w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,Nat.cast_mul,natCast_mul_natCast_cpow,ih]

theorem translate_word {p : Fin k → ℕ} (hp : p ∈ box N k) (s : Finset (Fin k))
    (z : Fin k → ℂ) (w : ℂ) (χ : DirichletCharacter ℂ m) :
    word χ (translateSet s z w) p =
    word χ z p * (↑(∏ j ∈ s, p j):ℂ)^(-w) := by
  have he : s = univ.filter (fun j => j ∈ s) := by ext;simp
  rw [word,word,prod_cpow]
  conv_rhs => rhs; rw [he,prod_filter]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases h : j ∈ s
  · have hn : (p j:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (box_prime hp j).2.ne_zero
    simp only [point,translateSet,ite_eq_left h,neg_add,cpow_add _ _ hn,mul_assoc]
  · simp only [translateSet,ite_eq_right h,add_zero,mul_one]

theorem translate_poly (F : Weight k) (s : Finset (Fin k)) (N : ℕ)
    (z : Fin k → ℂ) (w : ℂ) (χ : DirichletCharacter ℂ m) :
    ∑ p ∈ box N k, (word χ z p * (F N p:ℂ)) * (↑(∏ j ∈ s, p j):ℂ)^(-w) =
      poly χ (translateSet s z w) N F := by
  exact sum_congr rfl fun p hp => by rw [translate_word hp,mul_right_comm]

theorem box_product_pos {p : Fin k → ℕ} (hp : p ∈ box N k) (s : Finset (Fin k)) :
    0 < ∏ j ∈ s, p j :=
  prod_pos fun j _ => (box_prime hp j).2.pos

end K3.Mellin
end

/-! A restriction on a partial product of primes preserves all the
non-principal estimates. Its endpoint can vary with N. -/
noncomputable section
open Filter Finset
open scoped Classical
namespace K3.Mellin

variable {k : ℕ} {F : Weight k}

theorem restrict_size {N : ℕ} {e ε R : ℝ} (hn : 0 < N) (hr : 1 ≤ R)
    (he : 0 < e) (hε : 0 < ε) (hh : 4*e ≤ ε/2) (hc : cutFactor e e ≤ power N (ε/2)) :
    cutFactor e e * (power N e * R^e) * power N (e+2*e) ≤ power N ε * R^ε := by
  apply le_trans _ (absorb_half hn hr hε hc)
  have hR := zero_lt_one.trans_le hr
  rw [mul_assoc (cutFactor e e),mul_right_comm (power N e),power_mul hn]
  apply mul_le_mul_of_nonneg_left _ (cutFactor_nonneg he _)
  exact mul_le_mul (power_mono hn (by linarith))
    (Real.rpow_le_rpow_of_exponent_le hr (by linarith)) (by positivity) (power_nonneg _ _)

theorem Bound.cut (h : Bound F) (s : Finset (Fin k)) (X : ℕ → ℕ)
    (hx : ∀ᶠ N : ℕ in atTop, X N ≤ N) :
    Bound (fun N p => if (∏ j ∈ s, p j) ≤ X N then F N p else 0) := by
  intro d ε hd hε
  let e := min (d/2) (min (ε/8) (1/2))
  have he : 0 < e := by unfold e;positivity
  have hd' : e ≤ d/2 := min_le_left _ _
  have h1 : e ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
  have h2 : e ≤ ε/8 := (min_le_right _ _).trans (min_le_left _ _)
  filter_upwards [h _ e (half_pos hd) he,hx,eventually_gt_atTop 0,
    const_power (cutFactor e e) (half_pos hε)] with N ht hX hn hC
  intro m _ hm χ hc R z hs
  have hr := zero_lt_one.trans_le hs.one
  have hu (t : ℝ) :
      ‖∑ p ∈ box N k, (word χ z p * (F N p:ℂ)) * (↑(∏ j ∈ s, p j):ℂ)^(-line e t)‖ ≤
        power N e * R^e * H t^e := by
    rw [translate_poly,mul_assoc,← Real.mul_rpow hr.le (H_pos t).le]
    exact ht m hm χ hc _ _ (translate_strip hs he hd' s t)
  have hf := finite_bound (box N k) (fun p => word χ z p * (F N p:ℂ))
    (fun p => ∏ j ∈ s, p j) (fun _ hp => box_product_pos hp s) hX
    he (by linarith) he (by linarith) (mul_nonneg (power_nonneg _ _) (by positivity)) hu
  simp only [poly,apply_ite Complex.ofReal,Complex.ofReal_zero,mul_ite,mul_zero]
  exact hf.trans (restrict_size hn hs.one he hε (by linarith) hC)

theorem strict_product {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (n:ℝ) < a ↔ n ≤ ⌈a⌉₊-1 := by
  rw [← Nat.lt_ceil]
  have h : 0 < ⌈a⌉₊ := Nat.ceil_pos.mpr ha
  omega

theorem Bound.lt (h : Bound F) (s : Finset (Fin k)) {r : ℝ} (hr : r ≤ 1) :
    Bound (fun N p => if (↑(∏ j ∈ s, p j):ℝ) < power N r then F N p else 0) := by
  have hx : ∀ᶠ N : ℕ in atTop, ⌈power N r⌉₊ - 1 ≤ N := by
    filter_upwards [eventually_gt_atTop 0] with N hn
    exact (Nat.sub_le _ _).trans (Nat.ceil_le.mpr ((power_mono hn hr).trans_eq (Real.rpow_one _)))
  apply (h.cut s _ hx).congr
  filter_upwards [eventually_gt_atTop 0] with N hn
  intro p _
  exact if_congr (strict_product (power_pos hn _) _).symm rfl rfl

theorem Bound.ge (h : Bound F) (s : Finset (Fin k)) {r : ℝ} (hr : r ≤ 1) :
    Bound (fun N p => if power N r ≤ (↑(∏ j ∈ s, p j):ℝ) then F N p else 0) := by
  apply (h.sub (h.lt s hr)).congr
  exact Eventually.of_forall fun N p _ => by
    by_cases hs : (↑(∏ j ∈ s, p j):ℝ) < power N r
    · rw [ite_eq_left hs,ite_eq_right hs.not_ge,sub_self]
    · rw [ite_eq_right hs,ite_eq_left (not_lt.mp hs),sub_zero]

end K3.Mellin
end
