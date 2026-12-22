import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part039


/- Source module R10Laplace

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Complex Set
open scoped ContDiff Topology
namespace R10K
variable {s z : ℂ} {x : ℝ}

def phi (s z : ℂ) (x : ℝ) := (x:ℂ)^(s-1) * Complex.exp (-z*x)

theorem norm_phi (s z : ℂ) (hx : 0 < x) :
    ‖phi s z x‖ = x^(s.re-1)*Real.exp (-z.re*x) := by
  rw [phi,norm_mul,norm_cpow_eq_rpow_re_of_pos hx,norm_exp]
  simp

theorem int_phi (hs : 0 < s.re) (hz : 0 < z.re) : IntegrableOn (phi s z) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=s.re-1) (p:=1) (by linarith) (by norm_num) hz
  simp only [Real.rpow_one] at hi
  refine hi.mono' (by unfold phi;fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (norm_phi s z hx).le

theorem analytic_phi (hs : 0 < s.re) :
    AnalyticOnNhd ℂ (fun z => ∫ x in Ioi (0:ℝ), phi s z x) {z : ℂ | 0 < z.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const continuous_re)
  intro z hz
  change 0 < z.re at hz
  let S := {w : ℂ | z.re/2 < w.re}
  have hS : S ∈ 𝓝 z := (isOpen_lt continuous_const continuous_re).mem_nhds (half_lt_self hz)
  let D (w : ℂ) (x : ℝ) := phi s w x * (-(x:ℂ))
  have hd (x : ℝ) (w : ℂ) : HasDerivAt (fun w => phi s w x) (D w x) w := by
    unfold D phi
    convert (((hasDerivAt_id' w).neg.mul_const (x:ℂ)).cexp.const_mul ((x:ℂ)^(s-1))) using 1
    simp only [Pi.neg_apply]
    ring
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=s.re) (p:=1) (by linarith)
    (by norm_num) (half_pos hz)
  simp only [Real.rpow_one] at hi
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=phi s) (F':=D) hS
    (Eventually.of_forall fun _ => by unfold phi; fun_prop)
    (int_phi hs hz) (by unfold D phi;fun_prop) ?_ hi
    (Eventually.of_forall fun x w _ => hd x w)).2.differentiableAt.differentiableWithinAt
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp : 0 < x := hx
  intro w hw
  change z.re/2 < w.re at hw
  unfold D
  rw [norm_mul,norm_phi s w hp,norm_neg,norm_real,Real.norm_eq_abs,abs_of_pos hp,
    mul_right_comm,← Real.rpow_add_one hp.ne',sub_add_cancel]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hw.le) hp.le)) (by positivity)

theorem gamma_laplace (hs : 0 < s.re) (hz : 0 < z.re) :
    (∫ x in Ioi (0:ℝ), phi s z x) = z^(-s) * Gamma s := by
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => z^(-s)*Gamma s) {z | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const continuous_re)
    intro w hw
    exact ((differentiableAt_id.cpow_const (Or.inl hw : w ∈ slitPlane)).mul_const _).differentiableWithinAt
  have hh : ∃ᶠ (x : ℝ) in 𝓝[≠] 1, (∫ u in Ioi (0:ℝ), phi s x u) = (x:ℂ)^(-s) * Gamma s := by
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1))] with x hx
    have hp : 0 < x := hx
    simp only [phi,neg_mul,integral_cpow_mul_exp_neg_mul_Ioi hs hp,
      one_div,Complex.inv_cpow_ofReal_nonneg hp.le,Complex.cpow_neg]
  refine (analytic_phi hs).eqOn_of_preconnected_of_frequently_eq hg
    (convex_halfSpace_re_gt 0).isPreconnected (z₀:=((1:ℝ):ℂ)) (by simp) ?_ hz
  rw [frequently_iff_seq_forall] at hh ⊢
  obtain ⟨xs,hx,he⟩ := hh
  refine ⟨fun n => xs n,?_,he⟩
  rw [tendsto_nhdsWithin_iff] at hx ⊢
  exact ⟨tendsto_ofReal_iff.mpr hx.1,by simpa using hx.2⟩
end R10K

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10Upper

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Complex Set
open scoped ContDiff Topology
namespace R10K
variable {s z : ℂ} {x : ℝ}

def upper (s z : ℂ) := ∫ x in Ioi (1:ℝ), phi s z x

theorem int_upper (s : ℂ) (hz : 0 < z.re) : IntegrableOn (phi s z) (Ioi 1) := by
  have hh := (int_phi (s:=⟨max 1 s.re,0⟩) (by simp) hz).mono_set
    (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))
  refine hh.norm.mono' (by unfold phi;fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 < x := hx
  rw [norm_phi _ _ (zero_lt_one.trans hx1),norm_phi _ _ (zero_lt_one.trans hx1)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hx1.le (sub_le_sub (le_max_right 1 s.re) le_rfl)) (by positivity)

theorem upper_step (hs : s ≠ 0) (hz : 0 < z.re) :
    s * upper s z = z * upper (s+1) z - Complex.exp (-z) := by
  let f (x : ℝ) := (x:ℂ)^s * Complex.exp (-z*x)
  have he : phi (s+1) z = f := by ext x; simp [phi,f]
  have hd (x : ℝ) (hx : x ∈ Ici (1:ℝ)) :
      HasDerivAt f (s * phi s z x - z * phi (s+1) z x) x := by
    have hp := zero_lt_one.trans_le (show (1:ℝ) ≤ x from hx)
    unfold f phi
    convert (hasDerivAt_ofReal_cpow_const hp.ne' hs).mul
      ((Complex.ofRealCLM.hasDerivAt.const_mul (-z)).cexp) using 1
    · rfl
    simp only [add_sub_cancel_right,Complex.ofRealCLM_apply,Complex.ofReal_one]
    ring
  have hi := ((int_upper s hz).const_mul s).sub ((int_upper (s+1) hz).const_mul z)
  have ht : Tendsto f atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s.re z.re hz)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [← he,norm_phi _ _ hx,Complex.add_re,Complex.one_re,add_sub_cancel_right]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht
  rw [integral_sub ((int_upper s hz).const_mul s) ((int_upper (s+1) hz).const_mul z),
    integral_const_mul,integral_const_mul] at h
  simp only [f,Complex.ofReal_one,Complex.one_cpow,one_mul,mul_one,zero_sub] at h
  unfold upper
  linear_combination h

end R10K

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10Expansion

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Complex Set
open scoped ContDiff Topology
namespace R10K
variable {s z : ℂ} {x : ℝ}

def coeff (z : ℂ) (n : ℕ) := (-z)^n / (n.factorial:ℂ)

theorem coeff_sum (z : ℂ) : HasSum (coeff z) (Complex.exp (-z)) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp (-z)

theorem expand (z : ℂ) {μ : Measure ℝ} {f v : ℝ → ℂ}
    (hf : Integrable f μ) (hv : Measurable v) (hb : ∀ᵐ x ∂μ, ‖v x‖ ≤ 1) :
    HasSum (fun n : ℕ => coeff z n * ∫ x, f x * v x ^ n ∂μ)
      (∫ x, f x * Complex.exp (-z * v x) ∂μ) := by
  let F (n : ℕ) (x : ℝ) := coeff z n * (f x * v x ^ n)
  have hi (n : ℕ) : Integrable (F n) μ := by
    exact (hf.mul_bdd (c:=1) (hv.pow_const n).aestronglyMeasurable
      (hb.mono fun x hx => by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hx)).const_mul _
  have hs : Summable (fun n => ∫ x, ‖F n x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) ?_
      ((coeff_sum z).summable.norm.mul_right (∫ x, ‖f x‖ ∂μ))
    intro n
    rw [← integral_const_mul]
    apply integral_mono_ae (hi n).norm (hf.norm.const_mul _)
    filter_upwards [hb] with x hx
    unfold F
    rw [norm_mul,norm_mul,norm_pow]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
  have hsum : Summable (fun n => ∫ x, F n x ∂μ) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => norm_integral_le_integral_norm (F n)) hs)
  have he (x : ℝ) : ∑' n, F n x = f x * Complex.exp (-z * v x) := by
    rw [show -z*v x = -(z*v x) by ring]
    refine ((coeff_sum (z*v x)).mul_left (f x) |>.congr_fun ?_).tsum_eq
    intro n
    unfold F coeff
    rw [← neg_mul,mul_pow]
    ring
  have hh := integral_tsum_of_summable_integral_norm hi hs
  simp_rw [he] at hh
  rw [← hh]
  refine hsum.hasSum.congr_fun (fun n => ?_)
  exact (integral_const_mul _ _).symm

def lowerTerm (s z : ℂ) (n : ℕ) := coeff z n / (s + n)

theorem lower_base (hs : 0 < s.re) (hz : 0 < z.re) :
    HasSum (lowerTerm s z) (z^(-s) * Gamma s - upper s z) := by
  have hi := int_phi hs hz
  have he : (∫ x in Ioc (0:ℝ) 1, phi s z x) = z^(-s) * Gamma s - upper s z := by
    rw [← gamma_laplace hs hz,upper,eq_sub_iff_add_eq,
      ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hi.mono_set Ioc_subset_Ioi_self) (int_upper s hz),
        Ioc_union_Ioi_eq_Ioi zero_le_one]
  have hx := (intervalIntegral.intervalIntegrable_cpow' (a:=0) (b:=1) (r:=s-1)
    (by rw [sub_re,one_re];linarith)).1
  rw [← he]
  refine (expand z (v:=fun x => (x:ℂ)) hx Complex.measurable_ofReal ?_).congr_fun ?_
  swap
  · intro n
    have hsn : 0 < (s+(n:ℂ)).re := by simp; positivity
    have hn : (s+(n:ℂ)) ≠ 0 := by intro h; rw [h,zero_re] at hsn; exact lt_irrefl _ hsn
    have hr : -1 < (s-1+(n:ℂ)).re := by simp; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have ht : (∫ x in Ioc (0:ℝ) 1, (x:ℂ)^(s-1)*(x:ℂ)^n) = 1/(s+n) := by
      rw [← show (∫ x in Ioc (0:ℝ) 1, (x:ℂ)^(s-1+(n:ℂ))) = 1/(s+n) by
        rw [← intervalIntegral.integral_of_le zero_le_one,integral_cpow (Or.inl hr),
          show s-1+(n:ℂ)+1=s+n by ring, ofReal_one, ofReal_zero, one_cpow, zero_cpow hn,sub_zero]]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [cpow_add _ _ (ofReal_ne_zero.mpr hx.1.ne'),cpow_natCast]
    rw [lowerTerm,ht,mul_one_div]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2
end R10K

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10Incomplete

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Complex Set
open scoped ContDiff Topology
namespace R10K
variable {s z : ℂ} {x : ℝ}

def Good (s : ℂ) : Prop := |s.re| < 1 ∧ s ≠ 0

theorem Good.neg (h : Good s) : Good (-s) := ⟨by simpa using h.1,neg_ne_zero.mpr h.2⟩

theorem Good.gap (h : Good s) :
    ∃ d : ℝ, 0 < d ∧ ∀ m n : ℕ, d ≤ ‖s - (m:ℂ) + n‖ := by
  refine ⟨min ‖s‖ (1-|s.re|),lt_min (norm_pos_iff.mpr h.2) (sub_pos.mpr h.1),?_⟩
  intro m n
  rcases lt_trichotomy m n with hm|hm|hm
  · apply (min_le_right _ _).trans
    have hmn : (m:ℝ)+1 ≤ n := by exact_mod_cast hm
    apply le_trans _ (re_le_norm _)
    simp only [add_re,sub_re,natCast_re]
    linarith [neg_le_abs s.re]
  · rw [hm,sub_add_cancel]
    exact min_le_left _ _
  · apply (min_le_right _ _).trans
    have hmn : (n:ℝ)+1 ≤ m := by exact_mod_cast hm
    apply le_trans _ (abs_re_le_norm _)
    apply le_trans _ (neg_le_abs _)
    simp only [add_re,sub_re,natCast_re]
    linarith [le_abs_self s.re]

theorem Good.nozero (h : Good s) (m n : ℕ) : s - (m:ℂ) + n ≠ 0 := by
  obtain ⟨d,hd,he⟩ := h.gap
  exact norm_pos_iff.mp (hd.trans_le (he m n))

theorem lower_down (hz : 0 < z.re) (hs : ∀ n : ℕ, s + n ≠ 0)
    (h : HasSum (lowerTerm (s+1) z) (z^(-(s+1)) * Gamma (s+1) - upper (s+1) z)) :
    HasSum (lowerTerm s z) (z^(-s) * Gamma s - upper s z) := by
  have hs₀ : s ≠ 0 := by simpa using hs 0
  have hz₀ : z ≠ 0 := fun h => by simp [h] at hz
  let F (n : ℕ) := s*lowerTerm s z n - coeff z n
  let w := z^(-(s+1)) * Gamma (s+1) - upper (s+1) z
  have ht : HasSum (fun n => F (n+1)) (z*w) := by
    apply (h.mul_left z).congr_fun
    intro n
    have hn : s+1+(n:ℂ) ≠ 0 := by rw [add_right_comm];simpa [add_assoc] using hs (n+1)
    unfold F lowerTerm coeff
    rw [Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      show s+((n:ℂ)+1) = s+1+n by ring]
    field_simp
    ring
  have ht' : HasSum F (z*w) := by
    simpa [F,lowerTerm,coeff,hs₀] using (hasSum_nat_add_iff (f:=F) 1).mp ht
  have he : (z*w + Complex.exp (-z))/s = z^(-s)*Gamma s-upper s z := by
    rw [div_eq_iff hs₀]
    unfold w
    rw [Gamma_add_one s hs₀,show -(s+1) = -s+-1 by ring,cpow_add _ _ hz₀,cpow_neg_one]
    rw [mul_sub,← mul_assoc z,← mul_assoc z,mul_comm z (z^(-s)),mul_assoc _ z,
      mul_inv_cancel₀ hz₀,mul_one]
    linear_combination upper_step hs₀ hz
  rw [← he]
  refine ((ht'.add (coeff_sum z)).div_const s).congr_fun (fun n => ?_)
  unfold F
  field_simp
  <;> ring

theorem lower_all (hs : Good s) (hz : 0 < z.re) (m : ℕ) :
    HasSum (lowerTerm (s-m) z) (z^(-(s-m)) * Gamma (s-m) - upper (s-m) z) := by
  induction m with
  | zero =>
    apply lower_down hz (hs.nozero 0)
    apply lower_base _ hz
    simp
    linarith [(abs_lt.mp hs.1).1]
  | succ m ih =>
    apply lower_down hz (hs.nozero (m+1))
    rw [Nat.cast_succ,show s-((m:ℂ)+1)+1=s-m by ring]
    exact ih

end R10K

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10KForm

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Complex Set
open scoped ContDiff Topology
namespace R10K
variable {s z : ℂ} {x : ℝ}

def iv (s z : ℂ) := (z/2)^s * regularizedHGFun 0 ({s+1} : Multiset ℂ) ((z/2)^2)

def goodK : Prop := ∀ s : ℂ, |s.re| < 1 → s ≠ 0 → ∀ z : ℂ, 0 < z.re →
  (∫ u : ℝ, Complex.exp (s * (u:ℂ) - z * (Real.cosh u:ℂ))) =
    (Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*s)*(iv (-s) z - iv s z)

end R10K

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10Branch

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Complex Set
open scoped ContDiff Topology
namespace R10K
variable {s z : ℂ} {x : ℝ}

def branch (s z : ℂ) := ∫ t in Ioi (1:ℝ), phi s z t * Complex.exp (-z*(t:ℂ)⁻¹)

def big (s z : ℂ) (m : ℕ) := coeff z m * upper (s-m) z
def small (s z : ℂ) (m n : ℕ) := coeff z m * lowerTerm (s-m) z n

theorem branch_sum (s : ℂ) (hz : 0 < z.re) : HasSum (big s z) (branch s z) := by
  have h : ∀ᵐ x : ℝ ∂volume.restrict (Ioi (1:ℝ)), ‖(x:ℂ)⁻¹‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h1 : 1 < x := hx
    rw [norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans h1)]
    exact inv_le_one_of_one_le₀ h1.le
  refine (expand z (v:=fun x => (x:ℂ)⁻¹) (int_upper s hz) (by fun_prop) h).congr_fun ?_
  intro m
  unfold big upper
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp := zero_lt_one.trans (show 1 < x from hx)
  rw [phi,phi,show s-(m:ℂ)-1=s-1-m by ring,cpow_sub _ _ (ofReal_ne_zero.mpr hp.ne'),
    cpow_natCast,inv_pow,div_eq_mul_inv]
  ring

theorem small_sum (hs : Good s) (z : ℂ) :
    Summable (fun p : ℕ × ℕ => small s z p.1 p.2) := by
  obtain ⟨d,hd,he⟩ := hs.gap
  have h := (coeff_sum z).summable.norm
  have h' := h.mul_of_nonneg h (fun m => norm_nonneg _) (fun n => norm_nonneg _)
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (h'.div_const d)
  rintro ⟨m,n⟩
  simp only [small,lowerTerm,norm_mul,norm_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) hd (he m n)

theorem small_cancel (hs : Good s) (z : ℂ) :
    (∑' m, ∑' n, small (-s) z m n) = -(∑' m, ∑' n, small s z m n) := by
  refine (small_sum hs.neg z).tsum_comm.symm.trans ?_
  rw [← tsum_neg]
  apply tsum_congr
  intro m
  rw [← tsum_neg]
  apply tsum_congr
  intro n
  unfold small lowerTerm
  rw [show -s-(n:ℂ)+m = -(s-m+n) by ring,div_neg]
  ring

def seriesTerm (s z : ℂ) (m : ℕ) := coeff z m * (z^(-(s-m)) * Gamma (s-m))

theorem branch_formula (hs : Good s) (hz : 0 < z.re) :
    branch s z + (∑' m, ∑' n, small s z m n) = ∑' m, seriesTerm s z m := by
  have hi := branch_sum s hz
  rw [← hi.tsum_eq,← hi.summable.tsum_add (small_sum hs z).prod]
  apply tsum_congr
  intro m
  have he := ((lower_all hs hz m).mul_left (coeff z m)).tsum_eq
  unfold small big seriesTerm
  dsimp only
  rw [he]
  ring
end R10K

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10Reflection

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Complex Set
open scoped ContDiff Topology
namespace R10K
variable {s z : ℂ} {x : ℝ}

theorem sin_shift (s : ℂ) (m : ℕ) :
    Complex.sin ((Real.pi:ℂ)*(s-m)) = (-1:ℂ)^m * Complex.sin ((Real.pi:ℂ)*s) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,show (Real.pi:ℂ)*(s-((m:ℂ)+1)) =
      (Real.pi:ℂ)*(s-m)-Real.pi by ring, Complex.sin_sub_pi,ih,pow_succ]
    ring

theorem gamma_shift (hs : Good s) (m : ℕ) :
    Gamma (s-m) =
      (Real.pi:ℂ) / Complex.sin ((Real.pi:ℂ)*s) * (-1:ℂ)^m / Gamma (-s+1+m) := by
  have hm : 0 < (-s+1+(m:ℂ)).re := by
    simp
    linarith [(abs_lt.mp hs.1).2,Nat.cast_nonneg (α:=ℝ) m]
  rw [eq_div_iff (Gamma_ne_zero_of_re_pos hm),show -s+1+(m:ℂ) = 1-(s-m) by ring,
    Gamma_mul_Gamma_one_sub,sin_shift]
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv,← inv_pow,inv_neg,inv_one]
  ring

theorem iv_sum (hs : Good s) (hz : 0 < z.re) :
    (∑' m, seriesTerm s z m) = (Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*s) * iv (-s) (2*z) := by
  unfold iv regularizedHGFun regularizedHGFunSeries
  rw [mul_div_cancel_left₀ z (by norm_num : (2:ℂ) ≠ 0),
    ← FormalMultilinearSeries.ofScalarsSum,FormalMultilinearSeries.ofScalars_sum_eq,
    ← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro m
  have hz₀ : z ≠ 0 := fun h => by simp [h] at hz
  rw [seriesTerm,coeff,gamma_shift hs,show -(s-(m:ℂ)) = -s+m by ring,
    cpow_add _ _ hz₀,cpow_natCast,show -z = -1*z by ring,mul_pow]
  simp only [regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton,smul_eq_mul]
  have h1 : (-1:ℂ)^m * (-1:ℂ)^m = 1 := by rw [← mul_pow];simp
  rw [pow_right_comm z 2 m]
  generalize (-1:ℂ)^m = a at *
  generalize z^m = v
  linear_combination (v^2*z^(-s)*((Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*s))/
    ((m.factorial:ℂ)*Gamma (-s+1+m))) * h1

theorem two_branches (hs : Good s) (hz : 0 < z.re) :
    branch s z + branch (-s) z =
      (Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*s) * (iv (-s) (2*z) - iv s (2*z)) := by
  have hp := (branch_formula hs hz).trans (iv_sum hs hz)
  have hm := (branch_formula hs.neg hz).trans (iv_sum hs.neg hz)
  rw [small_cancel hs,neg_neg,mul_neg,Complex.sin_neg,div_neg] at hm
  linear_combination hp+hm
end R10K

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10Split

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Complex Set
open scoped ContDiff Topology
namespace R10K
variable {s z : ℂ} {x : ℝ}

def kernel (s z : ℂ) (u : ℝ) := Complex.exp (s * (u:ℂ) - z * (Real.cosh u:ℂ))

theorem kernel_branch (s z : ℂ) : (∫ u in Ioi (0:ℝ), kernel s z u) = branch s (z/2) := by
  let f (t : ℝ) := phi s (z/2) t * Complex.exp (-(z/2)*(t:ℂ)⁻¹)
  have he (u : ℝ) : kernel s z u = Real.exp u • f (Real.exp u) := by
    have hw : ((Real.exp u:ℝ):ℂ)^s = Complex.exp (s*(u:ℂ)) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
        ← ofReal_log (Real.exp_pos u).le,Real.log_exp,mul_comm]
    have h := ofReal_ne_zero.mpr (Real.exp_pos u).ne'
    unfold kernel f phi
    rw [Complex.real_smul,cpow_sub _ _ h,cpow_one,← mul_assoc,← mul_assoc,
      mul_div_cancel₀ _ h,hw,← Complex.exp_add,← Complex.exp_add]
    congr 1
    rw [Real.cosh_eq,Real.exp_neg,ofReal_div,ofReal_add,ofReal_inv,ofReal_ofNat]
    ring
  simp_rw [he]
  rw [integral_comp_exp_Ioi,Real.exp_zero]
  rfl

theorem kernel_int (hs : Good s) (hz : 0 < z.re) : Integrable (kernel s z) := by
  have hG : Integrable (fun u => (4 / z.re) * Real.exp (-(z.re / 2) * Real.cosh u)) := by
    simpa only [pow_zero, one_mul] using
      (integrable_cosh_pow_exp_neg_mul_cosh 0 (half_pos hz)).const_mul (4 / z.re)
  refine hG.mono' (by unfold kernel;fun_prop) (Eventually.of_forall fun u => ?_)
  rw [kernel,norm_exp,sub_re]
  simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  exact strip_exp_le_cosh_majorant hs.1.le hz

theorem kernel_split (hs : Good s) (hz : 0 < z.re) :
    (∫ u, kernel s z u) = branch s (z/2) + branch (-s) (z/2) := by
  rw [← integral_add_compl (measurableSet_Ioi (a:=(0:ℝ))) (kernel_int hs hz),compl_Ioi,
    kernel_branch,← kernel_branch (-s)]
  have he (u : ℝ) : kernel (-s) z u = kernel s z (-u) := by
    simp [kernel,Real.cosh_neg,neg_mul,mul_neg]
  simp_rw [he]
  rw [integral_comp_neg_Ioi,neg_zero]
end R10K

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10K

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Complex Set
open scoped ContDiff Topology
namespace R10K
variable {s z : ℂ} {x : ℝ}

theorem proved : goodK := by
  intro s hs h0 z hz
  have hh : Good s := ⟨hs,h0⟩
  have h := (kernel_split hh hz).trans
    (two_branches hh (z:=z/2) (by simp; positivity))
  rw [mul_div_cancel₀ z (by norm_num : (2:ℂ) ≠ 0)] at h
  exact h
end R10K

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10ZeroLeft

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
variable {a b : ℝ} {g : ℝ → ℂ}

def r10CoshTest (g : ℝ → ℂ) (a b u : ℝ) :=
  ∫ x in Icc a b, g x * (Real.cos (x * Real.cosh u) : ℂ)

theorem r10_cosh_int (hg : ContDiff ℝ ∞ g) (ha : 0 < a) (hab : a ≤ b)
    (hSupp : ∀ x ∉ Icc a b, g x = 0) : Integrable (r10CoshTest g a b) := by
  let l := a / 2
  let u := b + a
  have hl : 0 < l := by dsimp [l]; positivity
  have hlu : l ≤ u := by dsimp [l, u]; linarith
  have hla : l < a := by dsimp [l]; linarith
  have hbu : b < u := by dsimp [u]; linarith
  have hG' : ContDiff ℝ ∞ (deriv g) := (show ContDiff ℝ (∞ + 1) g by simpa using hg).deriv'
  have hG'' : Continuous (deriv (deriv g)) :=
    (show ContDiff ℝ (1 + 1) (deriv g) from hG'.of_le (by simp)).deriv'.continuous
  have hDer (x : ℝ) : HasDerivAt g (deriv g x) x := (hg.differentiable (by simp) x).hasDerivAt
  have hDer' (x : ℝ) : HasDerivAt (deriv g) (deriv (deriv g) x) x :=
    (hG'.differentiable (by simp) x).hasDerivAt
  have h₀l : g l = 0 := hSupp l (fun h => (not_le_of_gt hla) h.1)
  have h₀u : g u = 0 := hSupp u (fun h => (not_le_of_gt hbu) h.2)
  have hel : g =ᶠ[𝓝 l] (fun _ => 0) := by
    filter_upwards [gt_mem_nhds hla] with x hx
    exact hSupp x (fun h => (not_le_of_gt hx) h.1)
  have heu : g =ᶠ[𝓝 u] (fun _ => 0) := by
    filter_upwards [lt_mem_nhds hbu] with x hx
    exact hSupp x (fun h => (not_le_of_gt hx) h.2)
  have hI (v : ℝ) (hv : |v| = 1) : Integrable (kuzPositiveLaplaceLine l u g 0 0 v) := by
    have hC : Continuous (kuzPositiveLaplaceLine l u g 0 0 v) := by
      have hL := (differentiable_compactLaplaceTest l u hg.continuous).continuous
      have hInput : Continuous (fun r : ℝ => ((0 : ℂ) + (v : ℂ) * I) * (Real.cosh r : ℂ)) :=
        (Complex.continuous_ofReal.comp Real.continuous_cosh).const_mul _
      change Continuous (fun r => kuzPositiveLaplaceLine l u g 0 0 v r)
      simpa only [kuzPositiveLaplaceLine,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,
        Function.comp_def] using hL.comp hInput
    refine (integrable_exp_neg_absolute.const_mul
      (4 * ∫ x in l..u, ‖deriv (deriv g) x‖)).mono' hC.aestronglyMeasurable ?_
    exact Eventually.of_forall (norm_kuzPositiveLaplaceLine_le hl.le hlu hDer hDer' hG'' h₀l h₀u
      (hel.deriv_eq.trans (deriv_const l 0)) (heu.deriv_eq.trans (deriv_const u 0))
      (by simp) hv le_rfl)
  refine (((hI 1 (by norm_num)).add (hI (-1) (by norm_num))).const_mul (1 / 2 : ℂ)).congr ?_
  filter_upwards with r
  have he := compactLaplaceTest_cosine l u hg.continuous (Real.cosh r)
  rw [r10_compact hab hSupp hla.le hbu.le] at he
  simpa only [r10CoshTest,Pi.add_apply,kuzPositiveLaplaceLine,Complex.ofReal_zero,Complex.ofReal_one,
    Complex.ofReal_neg,neg_mul,one_mul,zero_mul,Complex.exp_zero,zero_add,mul_comm I] using he.symm

theorem r10_cosh_zero (hg : ContDiff ℝ ∞ g) (ha : 0 < a) (hab : a ≤ b)
    (hSupp : ∀ x ∉ Icc a b, g x = 0) :
    Tendsto (fun t : ℝ => (4:ℂ) * ∫ u : ℝ, Complex.exp ((2*I*(t:ℂ))*(u:ℂ)) *
      r10CoshTest g a b u) (𝓝[>] 0)
      (𝓝 ((4:ℂ) * ∫ u : ℝ, Complex.exp ((2*I*0)*(u:ℂ)) * r10CoshTest g a b u)) := by
  have hint := r10_cosh_int hg ha hab hSupp
  apply Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖r10CoshTest g a b u‖)
  · filter_upwards with t
    exact (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.const_mul _)).aestronglyMeasurable.mul hint.aestronglyMeasurable
  · filter_upwards with t
    filter_upwards with u
    simp [Complex.norm_exp,Complex.mul_re]
  · exact hint.norm
  · filter_upwards with u
    have hc : Continuous (fun t : ℝ => Complex.exp ((2*I*(t:ℂ))*(u:ℂ)) *
        r10CoshTest g a b u) := by fun_prop
    simpa only [ContinuousWithinAt,ofReal_zero] using (hc.continuousAt (x := 0)).continuousWithinAt
      (s := Ioi 0)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10ZeroRight

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section

theorem r10_test_j_zero {a b : ℝ} {g : ℝ → ℂ} (hg : Continuous g) (ha : 0 < a) :
    Tendsto (fun t : ℝ => ∫ x in Icc a b, g x * r7BesselJ (t:ℂ) x) (𝓝[>] 0)
      (𝓝 (∫ x in Icc a b, g x * r7BesselJ 0 x)) := by
  obtain ⟨A,_,hA⟩ := r7_bessel_j_ordinary
  have hl : ContinuousOn Real.log (Icc a b) :=
    fun _ hx => (Real.continuousAt_log (ha.trans_le hx.1).ne').continuousWithinAt
  have hc : ContinuousOn (fun x => ‖g x‖ * (A * (1 + |Real.log x|))) (Icc a b) :=
    hg.norm.continuousOn.mul (continuousOn_const.mul (continuousOn_const.add hl.abs))
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [ContinuousWithinAt,Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖ * (A * (1 + |Real.log x|)))
  · filter_upwards with t
    exact (hg.measurable.mul (r7_measurable_J measurable_const measurable_id)).aestronglyMeasurable
  · filter_upwards with t
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [Real.exp_zero,mul_one] using hA x (ha.trans_le hx.1) 0 (by norm_num) t
  · exact hc.integrableOn_compact isCompact_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact ((tendsto_kuznetsovPositiveJKernel_zero (ha.trans_le hx.1)).comp ht).const_mul (g x)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10Zero

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section

def R10Nonzero : Prop :=
  ∀ (g : ℝ → ℂ) (a b : ℝ), ContDiff ℝ ∞ g → 0 < a → a ≤ b → (∀ x ∉ Set.Icc a b, g x = 0) →
    ∀ t : ℂ, t ≠ 0 → |(2*Complex.I*t).re| < 1 →
    4 * (∫ u : ℝ, Complex.exp ((2*Complex.I*t)*(u:ℂ)) *
      ∫ x in Set.Icc a b, g x * (Real.cos (x * Real.cosh u) : ℂ)) =
      ∫ x in Set.Icc a b, g x*r7BesselJ t x

theorem r10_positive_zero (h : R10Nonzero) : R10Positive := by
  intro g a b hg ha hab hs t ht
  by_cases h0 : t = 0
  · subst t
    apply tendsto_nhds_unique (r10_cosh_zero hg ha hab hs)
    refine (r10_test_j_zero hg.continuous ha).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (h g a b hg ha hab hs r (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)) (by simp)).symm
  · exact h g a b hg ha hab hs t h0 ht

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10BoundaryDamped

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R10K
open Set Complex MeasureTheory Filter BilateralLocal.Petersson.Window BilateralLocal.Petersson
open scoped Topology ContDiff
noncomputable section

def kRep (s z : ℂ) :=
  (Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*s)*(iv (-s) z - iv s z)

def dampArg (d v x : ℝ) := ((d:ℂ)+(v:ℂ)*I)*(x:ℂ)

theorem dampArg_re (d v x : ℝ) : (dampArg d v x).re = d*x := by
  simp [dampArg,mul_re]

theorem damped (h : goodK) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℂ} (hf : Continuous f) {s : ℂ} (hs : |s.re| < 1) (h₀ : s ≠ 0)
    (v : ℝ) {d : ℝ} (hd : 0 < d) :
    (∫ u : ℝ, kuzPositiveLaplaceLine a b f s d v u) =
      ∫ x in Icc a b, f x * kRep s (dampArg d v x) := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let P (p : ℝ × ℝ) := f p.1 * Complex.exp (s * (p.2 : ℂ) - dampArg d v p.1 * (Real.cosh p.2:ℂ))
  let G (u : ℝ) := (4 / (d*a)) * Real.exp (-(d*a / 2) * Real.cosh u)
  have hG : Integrable G := by
    simpa only [G, pow_zero, one_mul] using
      (integrable_cosh_pow_exp_neg_mul_cosh 0 (half_pos (mul_pos hd ha))).const_mul (4 / (d*a))
  have hF : Integrable (fun x => ‖f x‖) μ := hf.norm.continuousOn.integrableOn_compact isCompact_Icc
  have hP : Continuous P := (hf.comp continuous_fst).mul (by unfold dampArg; fun_prop)
  have hPi : Integrable P (μ.prod volume) := by
    refine (hF.mul_prod hG).mono' hP.aestronglyMeasurable ?_
    have hAE : ∀ᵐ p : ℝ × ℝ ∂(μ.prod volume), p.1 ∈ Icc a b := by
      apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)).mpr
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact Eventually.of_forall (fun _ => hx)
    filter_upwards [hAE] with p hp
    change ‖P p‖ ≤ ‖f p.1‖ * G p.2
    simp only [P, norm_mul, Complex.norm_exp, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero,dampArg_re]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (Real.exp_le_exp.mpr ?_).trans (strip_exp_le_cosh_majorant hs.le (mul_pos hd ha))
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp.1 hd.le)
      (Real.cosh_pos _).le) _
  have hRow (u : ℝ) : kuzPositiveLaplaceLine a b f s d v u = ∫ x, P (x, u) ∂μ := by
    rw [kuzPositiveLaplaceLine, compactLaplaceTest, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
    apply integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [P,dampArg]
    rw [← mul_assoc,mul_comm _ (f x),mul_assoc,← Complex.exp_add]
    congr 2
    ring
  simp_rw [hRow]
  rw [← integral_prod_symm _ hPi, integral_prod _ hPi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hx' : 0 < (dampArg d v x).re := by rw [dampArg_re]; exact mul_pos hd (ha.trans_le hx.1)
  change (∫ u : ℝ, P (x, u)) = f x * kRep s (dampArg d v x)
  simp only [P,integral_const_mul,h s hs h₀ _ hx',kRep]

end
end Goldbach.Dyadic2k.HighModulus.R10K
end

/- Source module R10BoundaryAngles

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R10K
open Set Complex MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section

theorem rotate_iv (s p : ℂ) (hp : p^2 = -1) {x : ℝ} (hx : 0 < x) :
    iv s (p*x) = Complex.exp (Complex.log p * s) * besselJ s (x:ℂ) := by
  have hp₀ : p ≠ 0 := by intro h; simp [h] at hp
  have h₁ : (x:ℂ) / 2 ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') (by norm_num)
  have he : Complex.log (p * ((x:ℂ)/2)) = Complex.log p + Complex.log ((x:ℂ)/2) := by
    rw [show (x:ℂ)/2 = ((x/2:ℝ):ℂ) by push_cast; rfl,Complex.log_mul_ofReal _ (half_pos hx) _ hp₀,
      ← Complex.ofReal_log (half_pos hx).le,add_comm]
  rw [iv,besselJ,mul_div_assoc,mul_pow,hp,neg_one_mul,
    Complex.cpow_def_of_ne_zero (mul_ne_zero hp₀ h₁),Complex.cpow_def_of_ne_zero h₁,
    he,add_mul,Complex.exp_add,mul_assoc]

theorem both_iv (s : ℂ) {x : ℝ} (hx : 0 < x) :
    iv s (I*x) + iv s (-I*x) =
      2 * Complex.cos ((Real.pi:ℂ)*s/2) * besselJ s (x:ℂ) := by
  rw [rotate_iv s _ I_sq hx,rotate_iv s _ (by rw [neg_sq,I_sq]) hx,log_I,log_neg_I,Complex.cos]
  ring_nf

theorem cos_half_nonzero (s : ℂ) (hs : |s.re| < 1) :
    Complex.cos ((Real.pi:ℂ)*s/2) ≠ 0 := by
  let z := (Real.pi:ℂ)*s/2
  have hr : z.re = Real.pi*s.re/2 := by simp [z,Complex.div_ofNat_re]
  have hcos : 0 < Real.cos z.re := by
    rw [hr]
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos,(abs_lt.mp hs).1],
      by nlinarith [Real.pi_pos,(abs_lt.mp hs).2]⟩
  have hre : (Complex.cos z).re = Real.cos z.re * Real.cosh z.im := by
    rw [Complex.cos_eq]
    simp [Complex.mul_re,Complex.mul_im]
    exact Or.inl rfl
  intro h
  have he : 0 < (Complex.cos z).re := hre.symm ▸ mul_pos hcos (Real.cosh_pos _)
  change Complex.cos z = 0 at h
  rw [h,zero_re] at he
  exact lt_irrefl _ he

theorem kernel_pair (s : ℂ) (hs : |s.re| < 1) {x : ℝ} (hx : 0 < x) :
    2 * (kRep s (dampArg 0 1 x) + kRep s (dampArg 0 (-1) x)) =
      (2*(Real.pi:ℂ) / Complex.sin ((Real.pi:ℂ)*s/2)) *
        (besselJ (-s) (x:ℂ) - besselJ s (x:ℂ)) := by
  let z := (Real.pi:ℂ)*s/2
  have hc : Complex.cos z ≠ 0 := cos_half_nonzero s hs
  have he : Complex.sin ((Real.pi:ℂ)*s) = 2 * Complex.sin z * Complex.cos z := by
    rw [← Complex.sin_two_mul,show 2*z = (Real.pi:ℂ)*s by unfold z; ring]
  have hp := both_iv s hx
  have hm := both_iv (-s) hx
  rw [mul_neg,neg_div,Complex.cos_neg] at hm
  simp only [kRep,dampArg,ofReal_zero,ofReal_one,ofReal_neg,zero_add,one_mul,neg_mul]
  rw [← mul_add,show ∀ a b c d : ℂ, a - b + (c-d) = a+c-(b+d) by intros;ring]
  simp only [neg_mul] at hm hp
  rw [hm,hp,he]
  rw [div_eq_mul_inv,mul_inv, mul_inv,div_eq_mul_inv]
  change 2 * ((Real.pi:ℂ) * (2⁻¹ * (Complex.sin z)⁻¹ * (Complex.cos z)⁻¹) *
    (2*Complex.cos z*besselJ (-s) (x:ℂ) - 2*Complex.cos z*besselJ s (x:ℂ))) =
      2*(Real.pi:ℂ)*(Complex.sin z)⁻¹*(besselJ (-s) (x:ℂ)-besselJ s (x:ℂ))
  linear_combination (2 * (Real.pi:ℂ) * (Complex.sin z)⁻¹ *
    (besselJ (-s) (x:ℂ)-besselJ s (x:ℂ))) * (inv_mul_cancel₀ hc)

theorem positive_kernel (t : ℂ) (ht : t ≠ 0) (hs : |(2*I*t).re| < 1) {x : ℝ} (hx : 0 < x) :
    2 * (kRep (2*I*t) (dampArg 0 1 x) + kRep (2*I*t) (dampArg 0 (-1) x)) =
      r7BesselJ t x := by
  rw [kernel_pair _ hs hx,show (Real.pi:ℂ)*(2*I*t)/2 = ((Real.pi:ℂ)*t)*I by ring,
    Complex.sin_mul_I,r7BesselJ,kuznetsovPositiveJKernel,ite_eq_right ht,div_eq_mul_inv,
    mul_inv,Complex.inv_I,div_eq_mul_inv]
  ring

end
end Goldbach.Dyadic2k.HighModulus.R10K
end

/- Source module R10BoundaryLimit

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R10K
open Set Complex MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section

theorem iv_cont_at (s : ℂ) {z : ℂ} (hz : z.im ≠ 0) : ContinuousAt (iv s) z := by
  have hs : z/2 ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simpa using hz))
  have hc : Continuous (regularizedHGFun 0 ({s+1} : Multiset ℂ)) :=
    continuous_iff_continuousAt.mpr fun w => (analyticAt_regularizedHGFun_zero w).continuousAt
  have hd : Continuous (fun z : ℂ => z/2) := by fun_prop
  have he : ContinuousAt (fun w => (w/2)^s) z :=
    (continuousAt_cpow_const (b := s) hs).comp (f := fun w : ℂ => w/2) hd.continuousAt
  exact he.mul (hc.comp (hd.pow 2)).continuousAt

theorem kRep_cont_at (s : ℂ) {z : ℂ} (hz : z.im ≠ 0) : ContinuousAt (kRep s) z :=
  continuousAt_const.mul ((iv_cont_at (-s) hz).sub (iv_cont_at s hz))

theorem kRep_clip {a : ℝ} (ha : 0 < a) {v : ℝ} (hv : |v| = 1)
    (s : ℂ) {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (fun p : ℝ × ℝ => f p.2 * kRep s (dampArg p.1 v (max a p.2))) := by
  have hv₀ : v ≠ 0 := by intro h; simp [h] at hv
  have hc : Continuous (fun q : ℝ × ℝ => dampArg q.1 v (max a q.2)) := by
    unfold dampArg
    fun_prop
  refine (hf.comp continuous_snd).mul (continuous_iff_continuousAt.mpr fun p => ?_)
  have hx₀ := (ha.trans_le (le_max_left a p.2)).ne'
  have hi : (dampArg p.1 v (max a p.2)).im ≠ 0 := by simp [dampArg,mul_im,hv₀,hx₀]
  exact (kRep_cont_at s hi).comp (f := fun q : ℝ × ℝ => dampArg q.1 v (max a q.2)) (hc.continuousAt (x := p))

theorem kRep_slice {a b : ℝ} (ha : 0 < a) {v : ℝ} (hv : |v| = 1)
    (s : ℂ) {f : ℝ → ℂ} (hf : Continuous f) (d : ℝ) :
    ContinuousOn (fun x => f x * kRep s (dampArg d v x)) (Icc a b) := by
  have hc := (kRep_clip ha hv s hf).comp
    (show Continuous (fun x : ℝ => (d,x)) from continuous_const.prodMk continuous_id)
  exact hc.continuousOn.congr fun x hx => by simp only [Function.comp_apply,max_eq_right hx.1]

theorem kRep_limit {a b : ℝ} (ha : 0 < a) {v : ℝ} (hv : |v| = 1)
    (s : ℂ) {f : ℝ → ℂ} (hf : Continuous f) :
    Tendsto (fun d => ∫ x in Icc a b, f x * kRep s (dampArg d v x)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in Icc a b, f x * kRep s (dampArg 0 v x))) := by
  let H (d x : ℝ) := f x * kRep s (dampArg d v (max a x))
  have hc : Continuous (fun d => ∫ x in Icc a b, H d x) :=
    continuous_parametric_integral_of_continuous (f := H) (kRep_clip ha hv s hf) isCompact_Icc
  have he (d : ℝ) : (∫ x in Icc a b, H d x) = ∫ x in Icc a b, f x * kRep s (dampArg d v x) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    simp only [H,max_eq_right hx.1]
  simp_rw [he] at hc
  exact hc.continuousAt.continuousWithinAt

end
end Goldbach.Dyadic2k.HighModulus.R10K
end

/- Source module R10Boundary

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R10K
open Set Complex MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section

theorem tested (h : goodK) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f f' f'' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'')
    (ha₀ : f a = 0) (hb₀ : f b = 0) (ha₁ : f' a = 0) (hb₁ : f' b = 0)
    {t : ℂ} (ht : t ≠ 0) (hs : |(2*I*t).re| < 1) :
    4 * (∫ u : ℝ, Complex.exp ((2*I*t)*(u:ℂ)) *
      ∫ x in a..b, f x * (Real.cos (x * Real.cosh u) : ℂ)) =
      ∫ x in a..b, f x*r7BesselJ t x := by
  let s := 2*I*t
  have hs₀ : s ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) ht
  have hfC : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  let F (v u : ℝ) := kuzPositiveLaplaceLine a b f s 0 v u
  let G (v x : ℝ) := f x * kRep s (dampArg 0 v x)
  have hI (v : ℝ) (hv : |v| = 1) : Integrable (F v) := by
    have hL := (differentiable_compactLaplaceTest a b hfC).continuous
    have hInput : Continuous (fun u : ℝ => ((0 : ℂ) + (v : ℂ) * I) * (Real.cosh u : ℂ)) :=
      (Complex.continuous_ofReal.comp Real.continuous_cosh).const_mul _
    apply (integrable_exp_neg_absolute.const_mul (4 * ∫ x in a..b, ‖f'' x‖)).mono'
    · exact ((Complex.continuous_exp.comp (Complex.continuous_ofReal.const_mul _)).mul
        (hL.comp hInput)).aestronglyMeasurable
    · exact Eventually.of_forall (norm_kuzPositiveLaplaceLine_le ha.le hab hf hf' hf'' ha₀ hb₀
        ha₁ hb₁ hs.le hv le_rfl)
  have hJ (v : ℝ) (hv : |v| = 1) : IntegrableOn (G v) (Icc a b) volume :=
    (kRep_slice ha hv s hfC 0).integrableOn_compact isCompact_Icc
  have hB (v : ℝ) (hv : |v| = 1) :
      (∫ u : ℝ, F v u) = (∫ x in Icc a b, G v x) := by
    have hl := tendsto_integral_kuzPositiveLaplaceLine ha.le hab hf hf' hf'' ha₀ hb₀ ha₁ hb₁ hs.le hv
    refine tendsto_nhds_unique hl ((kRep_limit ha hv s hfC).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact (damped h ha hab hfC hs hs₀ v hd).symm
  have hPair (u : ℝ) : Complex.exp ((2*I*t) * (u : ℂ)) *
      (∫ x in a..b, f x * (Real.cos (x * Real.cosh u) : ℂ)) =
      (1 / 2 : ℂ) * (F 1 u + F (-1) u) := by
    rw [compactLaplaceTest_cosine a b hfC]
    simp only [F,s,kuzPositiveLaplaceLine,Complex.ofReal_zero,Complex.ofReal_one,Complex.ofReal_neg,
      zero_add,one_mul,neg_mul,mul_comm I (Real.cosh u:ℂ)]
    ring
  simp_rw [hPair]
  rw [integral_const_mul,integral_add (hI 1 (by norm_num)) (hI (-1) (by norm_num)),
    hB 1 (by norm_num),hB (-1) (by norm_num),
    ← integral_add (hJ 1 (by norm_num)) (hJ (-1) (by norm_num)),
    ← mul_assoc,show (4:ℂ)*(1/2) = 2 by norm_num,← integral_const_mul,
    intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  dsimp only [G,s]
  rw [← positive_kernel t ht hs (ha.trans_le hx.1)]
  ring

theorem nonzero (h : goodK) : R10Nonzero := by
  intro g a b hg ha hab hSupp t ht hs
  let l := a / 2
  let u := b + a
  have hl : 0 < l := by dsimp [l]; positivity
  have hlu : l ≤ u := by dsimp [l, u]; linarith
  have hla : l < a := by dsimp [l]; linarith
  have hbu : b < u := by dsimp [u]; linarith
  have hG' : ContDiff ℝ ∞ (deriv g) := (show ContDiff ℝ (∞ + 1) g by simpa using hg).deriv'
  have hG'' : Continuous (deriv (deriv g)) :=
    (show ContDiff ℝ (1 + 1) (deriv g) from hG'.of_le (by simp)).deriv'.continuous
  have hDer (x : ℝ) : HasDerivAt g (deriv g x) x := (hg.differentiable (by simp) x).hasDerivAt
  have hDer' (x : ℝ) : HasDerivAt (deriv g) (deriv (deriv g) x) x :=
    (hG'.differentiable (by simp) x).hasDerivAt
  have h₀l : g l = 0 := hSupp l (fun h => (not_le_of_gt hla) h.1)
  have h₀u : g u = 0 := hSupp u (fun h => (not_le_of_gt hbu) h.2)
  have hel : g =ᶠ[𝓝 l] (fun _ => 0) := by
    filter_upwards [gt_mem_nhds hla] with x hx
    exact hSupp x (fun h => (not_le_of_gt hx) h.1)
  have heu : g =ᶠ[𝓝 u] (fun _ => 0) := by
    filter_upwards [lt_mem_nhds hbu] with x hx
    exact hSupp x (fun h => (not_le_of_gt hx) h.2)
  have he := tested h hl hlu hDer hDer' hG'' h₀l h₀u
    (hel.deriv_eq.trans (deriv_const l 0)) (heu.deriv_eq.trans (deriv_const u 0)) ht hs
  simp_rw [r10_compact hab hSupp hla.le hbu.le] at he
  exact he

theorem positive (h : goodK) : R10Positive := r10_positive_zero (nonzero h)

end
end Goldbach.Dyadic2k.HighModulus.R10K
end

/- Source module R10LocalNewton

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def r10Hom (a : ι → ℂ) (l : ℕ) :=
  ∑ d ∈ (univ : Finset ι).piAntidiag l, ∏ i, a i ^ d i

theorem r10_coord_reindex (a : ι → ℂ) {k l : ℕ} (hk : k ≤ l) (i : ι) :
    a i ^ k * r10Hom a (l-k) =
      ∑ d ∈ (univ : Finset ι).piAntidiag l with k ≤ d i, ∏ j, a j ^ d j := by
  let inc (d : ι → ℕ) (j : ι) := d j + if j = i then k else 0
  let dec (d : ι → ℕ) (j : ι) := d j - if j = i then k else 0
  have hinc (d : ι → ℕ) : ∑ j, inc d j = (∑ j, d j) + k := by
    simp [inc,sum_add_distrib]
  have hrec (d : ι → ℕ) (hd : k ≤ d i) : inc (dec d) = d := by
    funext j
    by_cases h : j=i
    · simp [inc,dec,h,Nat.sub_add_cancel hd]
    · simp [inc,dec,h]
  rw [r10Hom,mul_sum]
  apply sum_bij' (fun d _ => inc d) (fun d _ => dec d)
  · intro d hd
    apply mem_filter.mpr
    exact ⟨mem_piAntidiag.mpr ⟨by rw [hinc,(mem_piAntidiag.mp hd).1,Nat.sub_add_cancel hk],
      fun _ _ => mem_univ _⟩, by simp [inc]⟩
  · intro d hd
    obtain ⟨hm,hk'⟩ := mem_filter.mp hd
    have he := hinc (dec d)
    rw [hrec d hk',(mem_piAntidiag.mp hm).1] at he
    exact mem_piAntidiag.mpr ⟨by rw [he,Nat.add_sub_cancel],fun _ _ => mem_univ _⟩
  · intro d hd
    funext j
    simp [dec,inc]
  · exact fun d hd => hrec d (mem_filter.mp hd).2
  · intro d hd
    simp only [inc,pow_add,prod_mul_distrib]
    rw [mul_comm]
    congr 1
    rw [prod_eq_single_of_mem i (mem_univ _)]
    · simp
    · intro j hj h
      simp [h]

theorem r10_coord_sum (a : ι → ℂ) (l : ℕ) (i : ι) :
    (∑ k ∈ Ioc 0 l, a i^k * r10Hom a (l-k)) =
      ∑ d ∈ (univ : Finset ι).piAntidiag l, (d i:ℂ) * ∏ j, a j ^ d j := by
  calc
    _ = ∑ k ∈ Ioc 0 l, ∑ d ∈ (univ : Finset ι).piAntidiag l,
          if k ≤ d i then ∏ j, a j ^ d j else 0 := by
      refine sum_congr rfl fun k hk => ?_
      rw [r10_coord_reindex a (mem_Ioc.mp hk).2, sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      have hdi : d i ≤ l :=
        (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq
          (mem_piAntidiag.mp hd).1
      have he : (Ioc 0 l).filter (fun k => k ≤ d i) = Ioc 0 (d i) := by
        ext k
        simp only [mem_filter,mem_Ioc]
        omega
      rw [← sum_filter,he,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]

theorem r10_newton (a : ι → ℂ) (l : ℕ) :
    (l:ℂ)*r10Hom a l = ∑ k ∈ Ioc 0 l, (∑ i, a i^k) * r10Hom a (l-k) := by
  symm
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [r10_coord_sum a l]
  rw [sum_comm,r10Hom,mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [← sum_mul,← Nat.cast_sum,(mem_piAntidiag.mp hd).1]

theorem r10_hom_zero (a : ι → ℂ) : r10Hom a 0 = 1 := by
  rw [r10Hom, sum_eq_single_of_mem (fun _ => 0) (by simp; rfl)]
  · simp
  intro d hd h
  exfalso
  apply h
  funext i
  exact Nat.eq_zero_of_le_zero
    ((single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq
      (mem_piAntidiag.mp hd).1)

theorem r10_trace_rankin (x : Fin 5 → ℂ) (k : ℕ) :
    (∑ p : R8Pair, r8Rankin x p ^ k) = ((‖∑ i, x i ^ k‖^2:ℝ):ℂ) := by
  rw [Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul_sum,Fintype.sum_prod_type]
  simp [r8Rankin,mul_pow]

theorem r10_rankin_pos (x : Fin 5 → ℂ) (l : ℕ) :
    r8Coeff (r8Rankin x) l = (‖r8Coeff (r8Rankin x) l‖:ℂ) := by
  change r10Hom (r8Rankin x) l = (‖r10Hom (r8Rankin x) l‖:ℂ)
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    by_cases hl : l=0
    · simp [hl,r10_hom_zero]
    let F (k : ℕ) := ‖∑ i, x i^k‖^2 * ‖r10Hom (r8Rankin x) (l-k)‖
    have he : r10Hom (r8Rankin x) l = (((∑ k ∈ Ioc 0 l, F k) / l:ℝ):ℂ) := by
      rw [Complex.ofReal_div,Complex.ofReal_natCast,eq_div_iff (by exact_mod_cast hl),mul_comm,
        r10_newton,Complex.ofReal_sum]
      apply sum_congr rfl
      intro k hk
      rw [r10_trace_rankin]
      dsimp only [F]
      rw [Complex.ofReal_mul,← ih (l-k) (by have := (mem_Ioc.mp hk).1; omega)]
    have hn : 0 ≤ (∑ k ∈ Ioc 0 l, F k) / (l:ℝ) :=
      div_nonneg (sum_nonneg fun _ _ => by unfold F; positivity) (by positivity)
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10LocalBeta

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

private theorem norm_complex_betaIntegral_le (u v : ℂ) :
    ‖Complex.betaIntegral u v‖ ≤ ‖Complex.betaIntegral (u.re : ℂ) (v.re : ℂ)‖ := by
  let f (x : ℝ) := (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)
  have hPos : (0 : ℝ) ≤ 1 := zero_le_one
  have hEq : ((∫ x in Ioo (0 : ℝ) 1, ‖f x‖ : ℝ) : ℂ) = Complex.betaIntegral (u.re : ℂ) (v.re : ℂ) := by
    have hOf : ((∫ x in Ioo (0 : ℝ) 1, ‖f x‖ : ℝ) : ℂ) =
        ∫ x in Ioo (0 : ℝ) 1, (‖f x‖ : ℂ) := (integral_ofReal (𝕜 := ℂ)).symm
    rw [hOf, Complex.betaIntegral, intervalIntegral.integral_of_le hPos, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have hx' : 0 < 1 - x := sub_pos.mpr hx.2
    change (‖f x‖ : ℂ) = (x : ℂ) ^ ((u.re : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v.re : ℂ) - 1)
    have hb : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
    have hu' : (u.re : ℂ) - 1 = ((u.re - 1 : ℝ) : ℂ) := by push_cast; rfl
    have hv' : (v.re : ℂ) - 1 = ((v.re - 1 : ℝ) : ℂ) := by push_cast; rfl
    unfold f
    rw [hb, hu', hv', norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
      Complex.norm_cpow_eq_rpow_re_of_pos hx', Complex.sub_re, Complex.sub_re, Complex.one_re,
      Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow hx'.le]
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, ‖f x‖ := intervalIntegral.norm_integral_le_integral_norm hPos
    _ = _ := by
      rw [intervalIntegral.integral_of_le hPos, integral_Ioc_eq_integral_Ioo, ← hEq,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]

 
 
theorem r10_norm_Gamma_div_shift_le {u : ℂ} (hu : 0 < u.re) {v : ℝ} (hv : 0 < v) :
    ‖Gamma u‖ / ‖Gamma (u + v)‖ ≤ Real.Gamma u.re / Real.Gamma (u.re + v) := by
  have hvC : 0 < (v : ℂ).re := by simpa only [Complex.ofReal_re] using hv
  have h := norm_complex_betaIntegral_le u (v : ℂ)
  have hReal : 0 < (u.re : ℂ).re := by simpa only [Complex.ofReal_re] using hu
  have h₀ : 0 < Real.Gamma v := Real.Gamma_pos_of_pos hv
  simp only [Complex.ofReal_re] at h
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hu hvC,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ hReal hvC] at h
  simp only [norm_div, norm_mul, ← Complex.ofReal_add, Complex.Gamma_ofReal,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos h₀,
    abs_of_pos (Real.Gamma_pos_of_pos hu), abs_of_pos (Real.Gamma_pos_of_pos (add_pos hu hv)),
    mul_div_right_comm _ (Real.Gamma v)] at h
  exact le_of_mul_le_mul_right h h₀

theorem r10_gamma_upper {z : ℂ} (hz : 0 < z.re) : ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz,Complex.GammaIntegral,Real.Gamma_eq_integral hz]
  apply norm_integral_le_of_norm_le (Real.GammaIntegral_convergent hz)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.sub_re,Complex.one_re]

theorem r10_gamma_quotient {z : ℂ} {h : ℝ} (h₁ : 0 < (z+h).re) (h₂ : h < 1) :
    ‖Gamma (z+h) / Gamma z‖ ≤
      Real.Gamma (z.re+h) / Real.Gamma (z.re+1) * ‖z‖ := by
  have hb := r10_norm_Gamma_div_shift_le h₁ (sub_pos.mpr h₂)
  rw [show z+(h:ℂ)+↑(1-h:ℝ) = z+1 by push_cast; ring,
    Complex.add_re,Complex.ofReal_re,show z.re+h+(1-h) = z.re+1 by ring] at hb
  rw [div_eq_mul_inv,Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one,
    norm_mul,norm_mul,norm_inv,mul_comm ‖z‖,← mul_assoc,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

theorem r10_gamma_real_norm (z : ℂ) :
    ‖Gammaℝ z‖ = Real.pi ^ (-z.re/2) * ‖Gamma (z/2)‖ := by
  rw [Gammaℝ_def,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    Complex.div_ofNat_re,Complex.neg_re]

theorem r10_gamma_real_dual (ρ : ℂ) (δ t : ℝ) :
    ‖Gammaℝ (conj ρ + r9Line (1+δ) (-t))‖ =
      ‖Gammaℝ (ρ + r9Line (1+δ) t)‖ := by
  have he : conj ρ + r9Line (1+δ) (-t) = conj (ρ + r9Line (1+δ) t) := by
    simp [r9Line]
  rw [he,r10_gamma_real_norm,r10_gamma_real_norm,Complex.conj_re,
    show conj (ρ+r9Line (1+δ) t)/2 = conj ((ρ+r9Line (1+δ) t)/2) by rw [map_div₀,map_ofNat],
    Gamma_conj,Complex.norm_conj]

def r10DualGamma (ρ : ℂ) (δ t : ℝ) := Gammaℝ (conj ρ + r9Line (1+δ) (-t))

def r10GammaRatio (ρ : ℂ) (δ t : ℝ) :=
  r10DualGamma ρ δ t / Gammaℝ (ρ + r9Line (-δ) t)

theorem r10_gamma_ratio_bound {ρ : ℂ} (hρ : -1 ≤ ρ.re) {δ : ℝ} (hd : 0 < δ)
    (hd' : δ < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖r10GammaRatio ρ δ t‖ ≤ C*(1+|t|) := by
  let A := Real.pi ^ (-(ρ.re+(1+δ))/2) / Real.pi ^ (-(ρ.re + -δ)/2)
  let b := (ρ.re + -δ)/2
  let h := 1/2+δ
  let B := Real.Gamma (b+h) / Real.Gamma (b+1)
  let U := |b|+|ρ.im|+1
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := div_nonneg (Real.Gamma_pos_of_pos (by unfold b h; linarith)).le
    (Real.Gamma_pos_of_pos (by unfold b; linarith)).le
  have hU : 0 ≤ U := by unfold U; positivity
  refine ⟨A*B*U, by positivity,?_⟩
  intro t
  let z := (ρ+r9Line (-δ) t)/2
  have he : z.re = b := by simp [z,b]
  have hz : (ρ+r9Line (1+δ) t)/2 = z+h := by
    unfold z h r9Line
    push_cast
    ring
  have hg := r10_gamma_quotient (z := z) (h := h)
    (by rw [Complex.add_re,Complex.ofReal_re,he]; unfold b h; linarith) (by unfold h; linarith)
  rw [he] at hg
  have hnorm : ‖z‖ ≤ U*(1+|t|) := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    have hi : z.im = (ρ.im+t)/2 := by simp [z]
    rw [he,hi,abs_div (ρ.im+t) 2,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    unfold U
    nlinarith [abs_add_le ρ.im t,abs_nonneg ρ.im,abs_nonneg b,abs_nonneg t]
  rw [r10GammaRatio,r10DualGamma,norm_div,r10_gamma_real_dual,
    r10_gamma_real_norm,r10_gamma_real_norm,Complex.add_re,Complex.add_re,
    r9_line_re,r9_line_re,hz,mul_div_mul_comm,← norm_div]
  change A * _ ≤ _
  rw [mul_assoc (A*B),mul_assoc A]
  exact mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left hnorm hB)) hA

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10LocalArch

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open Complex MeasureTheory

theorem r10_gamma_square {z : ℂ} (hz : 0 < z.re) :
    ‖z‖^2 * ‖Gamma z‖ ≤ Real.Gamma (z.re+2) := by
  have he : ‖z‖ ≤ ‖z+1‖ := by
    apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (norm_nonneg _)
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [add_re,add_im,one_re,one_im,add_zero]
    nlinarith
  have hm : 0 < (z+1).re := by simp; linarith
  have hn : 0 < (z+1+1).re := by simp; linarith
  have hu := r10_gamma_upper hn
  rw [Gamma_add_one _ (ne_zero_of_re_pos hm),Gamma_add_one _ (ne_zero_of_re_pos hz),
    norm_mul,norm_mul,← mul_assoc,show (z+1+1).re = z.re+2 by simp;ring] at hu
  rw [sq]
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (norm_nonneg _)) hu

def R10Vertical (a b : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖Gamma (r9Line a ((b+t)/2))‖ * (1+t^2) ≤ C

theorem r10_vertical_pos {a : ℝ} (ha : 0 < a) (b : ℝ) : R10Vertical a b := by
  refine ⟨Real.Gamma a * (1+2*b^2) + 8*Real.Gamma (a+2),?_ ,?_⟩
  · have hp := Real.Gamma_pos_of_pos ha
    have hp' := Real.Gamma_pos_of_pos (show 0 < a+2 by positivity)
    positivity
  intro t
  let z := r9Line a ((b+t)/2)
  have hz : 0 < z.re := by simpa [z]
  have hh : (b+t)^2/4 ≤ ‖z‖^2 := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm z) 2
    rw [sq_abs, show z.im = (b+t)/2 from r9_line_im _ _] at hs
    linarith
  have he : 1+t^2 ≤ (1+2*b^2)+8*‖z‖^2 := by nlinarith [sq_nonneg (2*b+t)]
  have hu := r10_gamma_upper hz
  have hv := r10_gamma_square hz
  rw [show z.re = a from r9_line_re _ _] at hu hv
  change ‖Gamma z‖ * _ ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left he (norm_nonneg (Gamma z)),hv,
    mul_le_mul_of_nonneg_right hu (show 0 ≤ 1+2*b^2 by positivity)]

theorem R10Vertical.down {a b : ℝ} (ha : a ≠ 0) (h : R10Vertical (a+1) b) :
    R10Vertical a b := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C/|a|,by positivity,?_⟩
  intro t
  let z := r9Line a ((b+t)/2)
  have hv : |a| ≤ ‖z‖ := by simpa [z] using Complex.abs_re_le_norm z
  have hz : z ≠ 0 := norm_pos_iff.mp ((abs_pos.mpr ha).trans_le hv)
  have ht := h t
  rw [show r9Line (a+1) ((b+t)/2) = z+1 by unfold z r9Line; push_cast;ring,
    Gamma_add_one _ hz,norm_mul,mul_assoc] at ht
  rw [le_div_iff₀ (abs_pos.mpr ha),mul_comm]
  exact (mul_le_mul_of_nonneg_right hv (by positivity)).trans ht

theorem r10_vertical {a : ℝ} (hp : ∀ m : ℕ, a+(m:ℝ) ≠ 0) (b : ℝ) :
    R10Vertical a b := by
  obtain ⟨m,hm⟩ := exists_nat_gt (-a)
  have hs : R10Vertical (a+m) b := r10_vertical_pos (by linarith) b
  clear hm
  induction m with
  | zero => simpa using hs
  | succ m ih =>
    rw [Nat.cast_succ,← add_assoc] at hs
    exact ih (hs.down (hp m))

def R10NoPole (ρ : ℂ) (δ : ℝ) : Prop :=
  ∀ m : ℕ, (ρ.re+(1+δ))/2+(m:ℝ) ≠ 0

theorem r10_dual_envelope {ρ : ℂ} {δ : ℝ} (hp : R10NoPole ρ δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖r10DualGamma ρ δ t‖ ≤ C*(1+t^2)⁻¹ := by
  obtain ⟨C,hC,h⟩ := r10_vertical hp ρ.im
  refine ⟨Real.pi^(-(ρ.re+(1+δ))/2) * C,by positivity,?_⟩
  intro t
  have he : (ρ+r9Line (1+δ) t)/2 = r9Line ((ρ.re+(1+δ))/2) ((ρ.im+t)/2) := by
    apply Complex.ext <;> simp
  rw [r10DualGamma,r10_gamma_real_dual,r10_gamma_real_norm,he,
    Complex.add_re,r9_line_re,mul_assoc,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr (h t)) (by positivity)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10LocalCompact

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff

def r10FiniteLog (σ y : ℝ) :=
  (r5DispersionTest (Real.exp (-y)):ℂ) * (Real.exp (-(σ*y)):ℂ)

def r10FiniteKernel (σ : ℝ) := r9DensityKernel (r10FiniteLog σ)

theorem r10_finite_schwartz (σ : ℝ) :
    ∃ f : 𝓢(ℝ,ℂ), ∀ t, f t = r10FiniteKernel σ t := by
  have hc : HasCompactSupport (r10FiniteLog σ) := by
    apply HasCompactSupport.of_support_subset_isCompact r9_finite_log_compact
    intro y hy
    have hn : r5DispersionTest (Real.exp (-y)) ≠ 0 := by
      intro hz
      exact hy (by simp [r10FiniteLog,hz])
    apply subset_tsupport r9FiniteLog
    exact mul_ne_zero (by exact_mod_cast hn) (by exact_mod_cast (Real.exp_pos (-(5*y))).ne')
  have hd : ContDiff ℝ ∞ (r10FiniteLog σ) := by
    unfold r10FiniteLog
    exact (Complex.ofRealCLM.contDiff.comp
      (r5DispersionTest_contDiff.comp (f := fun y : ℝ => Real.exp (-y)) (by fun_prop))).mul
        (Complex.ofRealCLM.contDiff.comp (f := fun y : ℝ => Real.exp (-(σ*y))) (by fun_prop))
  let f : 𝓢(ℝ,ℂ) := hc.toSchwartzMap hd
  let b := 1/(2*Real.pi)
  obtain ⟨g,hg⟩ := exists_schwartz_dilate (𝓕 f) (by unfold b; positivity : 0 < b)
  refine ⟨(b:ℂ) • g,?_⟩
  intro t
  change (b:ℂ)*g t = (b:ℂ)*𝓕 (f : ℝ → ℂ) (b*t)
  rw [hg,SchwartzMap.fourier_coe]

theorem r10_moment (σ : ℝ) (n : ℕ) :
    Integrable (fun t => (1+|t|)^n * ‖r10FiniteKernel σ t‖) := by
  obtain ⟨f,hf⟩ := r10_finite_schwartz σ
  simp_rw [← hf]
  have hi := (f.integrable.norm.add (f.integrable_pow_mul volume n)).const_mul ((2:ℝ)^n)
  apply hi.mono' (by fun_prop)
  apply ae_of_all
  intro t
  rw [Real.norm_of_nonneg (by positivity)]
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs t]
  rcases le_total |t| 1 with h|h
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show 1+|t| ≤ 2 by linarith) n) (norm_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show 1+|t| ≤ 2*|t| by linarith) n) (norm_nonneg _)).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)

def R10Envelope (G : ℝ → ℂ) : Prop := ∃ g : ℝ → ℝ, Integrable g ∧ ∀ t, ‖G t‖ ≤ g t

variable {ι : Type} [Fintype ι]

def r10CompactFactor (ρ : ι → ℂ) (δ t : ℝ) :=
  r10FiniteKernel (-δ) t * ∏ i, r10GammaRatio (ρ i) δ t

theorem r10_compact_envelope {ρ : ι → ℂ} (hρ : ∀ i, -1 ≤ (ρ i).re)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1/2) :
    R10Envelope (r10CompactFactor ρ δ) := by
  choose C hC h using fun i => r10_gamma_ratio_bound (hρ i) hd hd'
  refine ⟨_,(r10_moment (-δ) (Fintype.card ι)).const_mul (∏ i, C i),?_⟩
  intro t
  rw [r10CompactFactor,norm_mul,norm_prod]
  refine (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h i t)) (norm_nonneg _)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ]
  ring

def r10RealFactor (ρ : ι → ℂ) (δ t : ℝ) := ∏ i, r10DualGamma (ρ i) δ t

theorem r10_real_envelope [Nonempty ι] {ρ : ι → ℂ} {δ : ℝ}
    (hp : ∀ i, R10NoPole (ρ i) δ) : R10Envelope (r10RealFactor ρ δ) := by
  choose C hC h using fun i => r10_dual_envelope (hp i)
  refine ⟨_,integrable_inv_one_add_sq.const_mul (∏ i, C i),?_⟩
  intro t
  rw [r10RealFactor,norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h i t)).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => hC i)
  simpa using pow_le_pow_of_le_one (show 0 ≤ (1+t^2)⁻¹ by positivity)
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg t))) (Fintype.card_pos (α := ι))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10LocalBad

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open MeasureTheory

structure R10Bad where
  I : Finset ℕ
  p : ℕ → ℕ
  α : ℕ → ℂ
  hp : ∀ i ∈ I, 1 < p i
  ha : ∀ i ∈ I, ‖α i‖ ≤ p i

variable {q : ℕ}

def r10Removed (p : ℕ) (a : ℂ) (δ t : ℝ) :=
  (1-a*r9Exp p (r9Line δ (-t))) /
    (1-conj a*r9Exp p (r9Line (-1-δ) t))

def r10Euler (b : R10Bad) (χ : DirichletCharacter ℂ q) (δ t : ℝ) :=
  ∏ i ∈ b.I, r10Removed (b.p i) (b.α i*χ (b.p i)) δ t

theorem r10_removed_bound {p : ℕ} (hp : 1 < p) {a : ℂ} (ha : ‖a‖ ≤ p)
    {δ : ℝ} (hd : 0 < δ) (t : ℝ) :
    ‖r10Removed p a δ t‖ ≤ (1+(p:ℝ)*(p:ℝ)^δ)/(1-(p:ℝ)^(-δ)) := by
  have h₁ : (1:ℝ) < p := by exact_mod_cast hp
  have h₂ : 0 < p := by omega
  have h₃ : 0 < 1-(p:ℝ)^(-δ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg h₁ (by linarith))
  have hl : 1-(p:ℝ)^(-δ) ≤ ‖1-conj a*r9Exp p (r9Line (-1-δ) t)‖ := by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_one,norm_mul,Complex.norm_conj,r9_exp_norm h₂,r9_line_re]
    apply sub_le_sub_left
    refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq ?_
    rw [mul_comm,← Real.rpow_add_one (by positivity),show -1-δ+1 = -δ by ring]
  rw [r10Removed,norm_div]
  refine div_le_div₀ (by positivity) ?_ h₃ hl
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,norm_mul,r9_exp_norm h₂,r9_line_re]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ha (by positivity))

theorem r10_euler_bound (b : R10Bad) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ), ‖r10Euler b χ δ t‖ ≤ C := by
  let c := fun p : ℕ => (1+(p:ℝ)*(p:ℝ)^δ)/(1-(p:ℝ)^(-δ))
  have hc {p : ℕ} (hp : 1 < p) : 0 ≤ c p := by
    exact div_nonneg (by positivity) (sub_nonneg.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp) (by linarith : -δ < 0)).le)
  refine ⟨∏ i ∈ b.I, c (b.p i),prod_nonneg fun i hi => hc (b.hp i hi),?_⟩
  intro q χ t
  rw [r10Euler,norm_prod]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i hi
  refine r10_removed_bound (b.hp i hi) ?_ hd t
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans (b.ha i hi)

theorem r10_removed_measurable (p : ℕ) (a : ℂ) (δ : ℝ) :
    Measurable (r10Removed p a δ) := by
  have h₁ : Continuous (fun t : ℝ => (1:ℂ) - a * r9Exp p (r9Line δ (-t))) := by
    unfold r9Exp r9Line; fun_prop
  have h₂ : Continuous (fun t : ℝ => (1:ℂ) - conj a * r9Exp p (r9Line (-1-δ) t)) := by
    unfold r9Exp r9Line; fun_prop
  exact h₁.measurable.div h₂.measurable

theorem r10_euler_measurable (b : R10Bad) (χ : DirichletCharacter ℂ q) (δ : ℝ) :
    Measurable (r10Euler b χ δ) :=
  Finset.measurable_fun_prod (f := fun i => r10Removed (b.p i) (b.α i * χ (b.p i)) δ)
    b.I (fun _ _ => r10_removed_measurable _ _ _)

theorem r10_conductor_bound {M A : ℕ} (hM : 0 < M) (h : M ≤ A*q^15)
    {δ : ℝ} (hd : 0 < δ) (t : ℝ) :
    ‖r9Exp M (r9Line (1/2+δ) (-t))‖ ≤
      (A:ℝ)^(1/2+δ) * (q:ℝ)^(15*(1/2+δ)) := by
  rw [r9_exp_norm hM,r9_line_re,Real.rpow_mul (by positivity : 0 ≤ (q:ℝ)),
    show (q:ℝ)^(15:ℝ) = (q:ℝ)^15 by norm_cast,← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by positivity)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10LocalMeasurable

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open Complex MeasureTheory

theorem r10_gamma_measurable : Measurable Gamma := by
  have h := Complex.differentiable_one_div_Gamma.continuous.measurable.inv
  simpa only [Pi.inv_def,inv_inv] using h

theorem r10_gamma_real_measurable : Measurable Gammaℝ := by
  have h₁ : Continuous (fun z : ℂ => (Real.pi:ℂ)^(-z/2)) :=
    (show Continuous (fun z : ℂ => -z/2) by fun_prop).const_cpow
      (Or.inl (by exact_mod_cast Real.pi_pos.ne'))
  have h₂ : Continuous (fun z : ℂ => z/2) := by fun_prop
  have he : Gammaℝ = (fun z : ℂ => (Real.pi:ℂ)^(-z/2) * Gamma (z/2)) :=
    funext Gammaℝ_def
  rw [he]
  exact h₁.measurable.mul (r10_gamma_measurable.comp h₂.measurable)

theorem r10_dual_measurable (ρ : ℂ) (δ : ℝ) :
    Measurable (r10DualGamma ρ δ) :=
  r10_gamma_real_measurable.comp
    (show Continuous (fun t => conj ρ + r9Line (1+δ) (-t)) by unfold r9Line; fun_prop).measurable

theorem r10_ratio_measurable (ρ : ℂ) (δ : ℝ) :
    Measurable (r10GammaRatio ρ δ) :=
  (r10_dual_measurable ρ δ).div (r10_gamma_real_measurable.comp
    (show Continuous (fun t => ρ + r9Line (-δ) t) by unfold r9Line; fun_prop).measurable)

variable {ι : Type} [Fintype ι]

theorem r10_real_measurable (ρ : ι → ℂ) (δ : ℝ) :
    Measurable (r10RealFactor ρ δ) :=
  Finset.measurable_fun_prod (f := fun i => r10DualGamma (ρ i) δ) univ
    (fun i _ => r10_dual_measurable (ρ i) δ)

theorem r10_compact_measurable (ρ : ι → ℂ) (δ : ℝ) :
    Measurable (r10CompactFactor ρ δ) := by
  obtain ⟨f,hf⟩ := r10_finite_schwartz (-δ)
  have hk : Measurable (r10FiniteKernel (-δ)) := by rw [← funext hf]; exact f.continuous.measurable
  exact hk.mul (Finset.measurable_fun_prod (f := fun i => r10GammaRatio (ρ i) δ) univ
    (fun i _ => r10_ratio_measurable (ρ i) δ))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10LocalFunctional

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open MeasureTheory

variable {q N A M : ℕ} {a : ℕ → R8Pair → ℂ} {K : ℝ → ℂ}

def r10Multiplier (G : ℝ → ℂ) (δ : ℝ) (b : R10Bad) (χ : DirichletCharacter ℂ q)
    (M : ℕ) (w : ℂ) (t : ℝ) :=
  w * r9Exp M (r9Line (1/2+δ) (-t)) * r10Euler b χ δ t * G t

theorem r10_multiplier_measurable {G : ℝ → ℂ} (hG : Measurable G) (δ : ℝ) (b : R10Bad)
    (χ : DirichletCharacter ℂ q) (M : ℕ) (w : ℂ) :
    Measurable (r10Multiplier G δ b χ M w) := by
  have hf : Continuous (fun t => w * r9Exp M (r9Line (1/2+δ) (-t))) := by
    unfold r9Exp r9Line; fun_prop
  exact (hf.measurable.mul (r10_euler_measurable b χ δ)).mul hG

theorem r10_multiplier_l1 {G : ℝ → ℂ} (hG : Measurable G) (he : R10Envelope G)
    {δ : ℝ} (hd : 0 < δ) (b : R10Bad) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (M : ℕ) (w : ℂ),
      0 < M → M ≤ A*q^15 → ‖w‖ ≤ 1 →
      Integrable (r10Multiplier G δ b χ M w) ∧
      (∫ t : ℝ, ‖r10Multiplier G δ b χ M w t‖) ≤ C*(q:ℝ)^(15*(1/2+δ)) := by
  obtain ⟨g,hg,hg'⟩ := he
  obtain ⟨B,hB,hb⟩ := r10_euler_bound b hd
  have hp : 0 ≤ ∫ t, g t := integral_nonneg (fun t => (norm_nonneg _).trans (hg' t))
  refine ⟨(A:ℝ)^(1/2+δ)*B*(∫ t, g t),by positivity,?_⟩
  intro q χ M w hM hM' hw
  let D := (A:ℝ)^(1/2+δ) * (q:ℝ)^(15*(1/2+δ)) * B
  have h (t : ℝ) : ‖r10Multiplier G δ b χ M w t‖ ≤ D*g t := by
    rw [r10Multiplier,norm_mul,norm_mul,norm_mul]
    apply mul_le_mul _ (hg' t) (norm_nonneg _) (by unfold D; positivity)
    exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hw).trans
      (r10_conductor_bound hM hM' hd t)) (hb q χ t) (norm_nonneg _) (by positivity)
  have hi := (hg.const_mul D).mono' (r10_multiplier_measurable hG δ b χ M w).aestronglyMeasurable
    (ae_of_all _ h)
  refine ⟨hi,(integral_mono hi.norm (hg.const_mul D) h).trans_eq ?_⟩
  rw [integral_const_mul]
  unfold D
  ring

def R10Functional (N : ℕ) (a : ℕ → R8Pair → ℂ) (K G : ℝ → ℂ) (δ : ℝ)
    (b : R10Bad) (A : ℕ) (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ (Φ : ℂ → ℂ) (M : ℕ) (w : ℂ), R9Regular δ Φ ∧ 0 < M ∧ M ≤ A*q^15 ∧ ‖w‖ ≤ 1 ∧
    (∀ t : ℝ, Φ (r9Line 5 t) = K t * r9L N a χ (r9Line 5 t)) ∧
    (∀ t : ℝ, Φ (r9Line (-δ) t) = r10Multiplier G δ b χ M w t *
      conj (r9L N a χ (r9Line (1+δ) t)))

def R10Equations (N : ℕ) (a : ℕ → R8Pair → ℂ) (K : ℝ → ℂ)
    (G : ℝ → ℝ → ℂ) (S : ℝ → Prop) : Prop :=
  ∃ (b : R10Bad) (A : ℕ), ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    δ < 1/2 ∧ δ ≤ ε ∧ S δ ∧
    ∀ᶠ q : ℕ in atTop, q.Prime → ∀ χ : DirichletCharacter ℂ q, χ^4 ≠ 1 →
      R10Functional N a K (G δ) δ b A (χ^4)

theorem R10Equations.out {G : ℝ → ℝ → ℂ} {S : ℝ → Prop}
    (h : R10Equations N a K G S) (hm : ∀ δ, Measurable (G δ))
    (he : ∀ δ : ℝ, 0 < δ → δ < 1/2 → S δ → R10Envelope (G δ)) : R9Equations N a K := by
  obtain ⟨b,A,h⟩ := h
  intro ε hε
  obtain ⟨δ,hd,hd',hdε,hS,hq⟩ := h ε hε
  obtain ⟨C,hC,hB⟩ := r10_multiplier_l1 (hm δ) (he δ hd hd' hS) hd b A
  refine ⟨δ,C,hd,hdε,hC,?_⟩
  filter_upwards [hq] with q hq
  intro hp χ hχ
  obtain ⟨Φ,M,w,hΦ,hM,hM',hw,hr,hl⟩ := hq hp χ hχ
  obtain ⟨hi,hu⟩ := hB q (χ^4) M w hM hM' hw
  exact ⟨Φ,_,hΦ,hi,hu,hr,hl⟩

theorem r10_compact_equations {ι : Type} [Fintype ι] {ρ : ι → ℂ} (hρ : ∀ i, -1 ≤ (ρ i).re)
    (h : R10Equations N a r9FiniteKernel (r10CompactFactor ρ) (fun _ => True)) :
    R9Equations N a r9FiniteKernel :=
  h.out (r10_compact_measurable _) (fun _ hd hd' _ => r10_compact_envelope hρ hd hd')

def r10ScaledReal {ι : Type} [Fintype ι] (ρ : ι → ℂ) (δ t : ℝ) :=
  (1/(8*Real.pi):ℂ) * r10RealFactor ρ δ t

theorem r10_real_equations {ι : Type} [Fintype ι] [Nonempty ι] {ρ : ι → ℂ}
    (h : R10Equations N a K (r10ScaledReal ρ) (fun δ => ∀ i, R10NoPole (ρ i) δ)) :
    R9Equations N a K := by
  apply h.out
  · exact fun δ => measurable_const.mul (r10_real_measurable _ δ)
  intro δ _ _ hp
  obtain ⟨g,hg,hg'⟩ := r10_real_envelope hp
  refine ⟨_,hg.const_mul ‖(1/(8*Real.pi):ℂ)‖,?_⟩
  intro t
  rw [r10ScaledReal,norm_mul]
  exact mul_le_mul_of_nonneg_left (hg' t) (norm_nonneg _)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10LocalLandau

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped NNReal ENNReal Topology

variable {ι : Type}

def r10Mom (u v : ι → ℝ) (i : ι) (n : ℕ) := u i * (v i ^ n / n.factorial)
def r10Taylor (u v : ι → ℝ) (n : ℕ) := ∑' i, r10Mom u v i n

variable {u v : ι → ℝ}

theorem r10_mom_pos (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (i : ι) (n : ℕ) :
    0 ≤ r10Mom u v i n := mul_nonneg (hu i) (div_nonneg (pow_nonneg (hv i) _) (by positivity))

theorem r10_mom_real (u v : ι → ℝ) (i : ι) (y : ℝ) :
    HasSum (fun n : ℕ => r10Mom u v i n * y^n) (u i * Real.exp (v i*y)) := by
  rw [Real.exp_eq_exp_ℝ]
  convert (NormedSpace.expSeries_div_hasSum_exp (v i*y)).mul_left (u i) using 1
  funext n
  rw [r10Mom,mul_pow]
  ring

theorem r10_mom_complex (u v : ι → ℝ) (i : ι) (y : ℂ) :
    HasSum (fun n : ℕ => (r10Mom u v i n:ℂ) * y^n) ((u i:ℂ) * Complex.exp (v i*y)) := by
  rw [Complex.exp_eq_exp_ℂ]
  convert (NormedSpace.expSeries_div_hasSum_exp ((v i:ℂ)*y)).mul_left (u i:ℂ) using 1
  funext n
  rw [r10Mom,mul_pow]
  push_cast
  ring

theorem r10_mom_summable (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hs : Summable (fun i => u i * Real.exp (v i))) :
    Summable (fun p : ι × ℕ => r10Mom u v p.1 p.2) := by
  have he (i : ι) : HasSum (r10Mom u v i) (u i * Real.exp (v i)) := by
    simpa using r10_mom_real u v i 1
  apply (summable_prod_of_nonneg (fun p => r10_mom_pos hu hv p.1 p.2)).mpr
  exact ⟨fun i => (he i).summable,hs.congr fun i => (he i).tsum_eq.symm⟩

theorem r10_mom_expand (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hs : Summable (fun i => u i * Real.exp (v i))) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    HasSum (fun n => (r10Taylor u v n:ℂ) * y^n)
      (∑' i, (u i:ℂ) * Complex.exp (v i*y)) := by
  let a (i : ι) (n : ℕ) := (r10Mom u v i n:ℂ) * y^n
  have hm : Summable (Function.uncurry a) := by
    apply Summable.of_norm_bounded (r10_mom_summable hu hv hs)
    intro p
    simp only [Function.uncurry,a,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (r10_mom_pos hu hv p.1 p.2),norm_pow]
    exact mul_le_of_le_one_right (r10_mom_pos hu hv _ _) (pow_le_one₀ (norm_nonneg _) hy)
  have he (n : ℕ) : (r10Taylor u v n:ℂ)*y^n = ∑' i, a i n := by
    rw [r10Taylor,Complex.ofReal_tsum,← tsum_mul_right]
  simp_rw [he]
  rw [← show ∑' i, ∑' n, a i n = ∑' i, (u i:ℂ) * Complex.exp (v i*y)
    from tsum_congr fun i => (r10_mom_complex u v i y).tsum_eq,← hm.tsum_comm]
  exact hm.prod_symm.prod.hasSum

theorem r10_mom_germ (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hs : Summable (fun i => u i * Real.exp (v i))) {G : ℂ → ℂ}
    (he : ∀ y : ℂ, ‖y‖ < 1 → G y = ∑' i, (u i:ℂ) * Complex.exp (v i*y)) :
    HasFPowerSeriesAt G (FormalMultilinearSeries.ofScalars ℂ
      (fun n => (r10Taylor u v n:ℂ))) 0 := by
  let c (n : ℕ) := (r10Taylor u v n:ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hm := (r10_mom_summable hu hv hs).prod_symm.prod
  have hnorm : Summable (fun n => ‖p n‖ * (((1:ℝ≥0):ℝ))^n) := by
    have hh : Summable (r10Taylor u v) := hm
    simpa only [p,c,FormalMultilinearSeries.ofScalars_norm,Complex.norm_real,NNReal.coe_one,
      one_pow,mul_one] using hh.norm
  refine ⟨↑(1:ℝ≥0),p.le_radius_of_summable hnorm,by positivity,?_⟩
  intro y hy
  rw [Metric.eball_coe,Metric.mem_ball,dist_zero_right,NNReal.coe_one] at hy
  rw [zero_add,he y hy]
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] using
    r10_mom_expand hu hv hs hy.le

theorem r10_landau (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hs : Summable (fun i => u i * Real.exp (v i))) {G : ℂ → ℂ}
    (he : ∀ y : ℂ, ‖y‖ < 1 → G y = ∑' i, (u i:ℂ) * Complex.exp (v i*y))
    {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) (hd : DifferentiableOn ℂ G (Metric.closedBall 0 R)) :
    Summable (fun i => u i * Real.exp (v i*r)) := by
  let R' : ℝ≥0 := ⟨R,hr.trans hR.le⟩
  have hG := DifferentiableOn.hasFPowerSeriesOnBall (R := R') hd (hr.trans_lt hR)
  have hh := (r10_mom_germ hu hv hs he).eq_formalMultilinearSeries hG.hasFPowerSeriesAt
  rw [← hh] at hG
  have hmem : (r:ℂ) ∈ Metric.eball (0:ℂ) (R':ℝ≥0∞) := by
    rw [Metric.eball_coe,Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hr]
    exact hR
  have ht := (hG.hasSum hmem).summable
  simp only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.summable_ofReal] at ht
  have hsR : Summable (fun n => r10Taylor u v n * r^n) := ht
  have hcol (n : ℕ) : Summable (fun i => r10Mom u v i n) :=
    (r10_mom_summable hu hv hs).prod_symm.prod_factor n
  let a (p : ℕ × ι) := r10Mom u v p.2 p.1 * r^p.1
  have ha : Summable a := by
    apply (summable_prod_of_nonneg (f := a)
      (fun p => mul_nonneg (r10_mom_pos hu hv p.2 p.1) (pow_nonneg hr _))).mpr
    refine ⟨fun n => (hcol n).mul_right (r^n),?_⟩
    apply hsR.congr
    intro n
    simp only [r10Taylor,a,tsum_mul_right]
  exact ha.prod_symm.prod.congr fun i => (r10_mom_real u v i r).tsum_eq

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10LocalAxis

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {N : ℕ} {a : ℕ → R8Pair → ℂ}

 
 
def R10HalfPlane (N : ℕ) (a : ℕ → R8Pair → ℂ) : Prop :=
  ∃ (c : ℝ) (F : ℂ → ℂ), DifferentiableOn ℂ F {s : ℂ | 1 < s.re} ∧
    ∀ s : ℂ, c < s.re →
      HasSum (fun v : R8Factors N => r8Dirichlet a v * r9Exp (r8Number v) (-s)) (F s)

theorem r10_rankin_global (x : ℕ → Fin 5 → ℂ) (v : R8Factors N) :
    r8Dirichlet (fun p => r8Rankin (x p)) v =
      (‖r8Dirichlet (fun p => r8Rankin (x p)) v‖:ℂ) := by
  rw [r8Dirichlet,norm_prod,Complex.ofReal_prod]
  exact prod_congr rfl fun _ _ => r10_rankin_pos _ _

theorem R10HalfPlane.converges (h : R10HalfPlane N a)
    (hn : ∀ v : R8Factors N, r8Dirichlet a v = (‖r8Dirichlet a v‖:ℂ)) {σ : ℝ} (hs : 1 < σ) :
    Summable (fun v : R8Factors N => ‖r8Dirichlet a v‖ / (r8Number v:ℝ)^σ) := by
  obtain ⟨c,F,hF,he⟩ := h
  let b := max c σ + 2
  have hc : c < b-1 := by unfold b; linarith [le_max_left c σ]
  have hb : σ < b := by unfold b; linarith [le_max_right c σ]
  let r := b-σ
  let R := b-(1+σ)/2
  have hr : 0 ≤ r := (sub_pos.mpr hb).le
  have hR : r < R := by unfold r R; linarith
  let u (v : R8Factors N) := ‖r8Dirichlet a v‖ / (r8Number v:ℝ)^b
  let w (v : R8Factors N) := Real.log (r8Number v)
  have hw (v : R8Factors N) : 0 ≤ w v := Real.log_natCast_nonneg _
  have hx (v : R8Factors N) (t : ℝ) :
      u v * Real.exp (w v*t) = ‖r8Dirichlet a v‖ / (r8Number v:ℝ)^(b-t) := by
    have hp : 0 < (r8Number v:ℝ) := by exact_mod_cast r8_number_pos v
    unfold u w
    rw [← Real.rpow_def_of_pos hp,Real.rpow_sub hp]
    field_simp
  have hi : Summable (fun v => u v * Real.exp (w v)) := by
    have hh := (he (↑(b-1:ℝ)) (by simpa)).summable.norm
    apply hh.congr
    intro v
    rw [norm_mul,r9_exp_norm (r8_number_pos v),Complex.neg_re,Complex.ofReal_re,
      Real.rpow_neg (by positivity),← div_eq_mul_inv,← hx,mul_one]
  let G (z : ℂ) := F ((b:ℂ)-z)
  have hG : DifferentiableOn ℂ G (Metric.closedBall 0 R) := by
    apply hF.comp (f := fun z : ℂ => (b:ℂ) - z) (by fun_prop)
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    change 1 < ((b:ℂ)-z).re
    rw [Complex.sub_re,Complex.ofReal_re]
    unfold R at hz
    linarith [Complex.re_le_norm z]
  have hg (z : ℂ) (hz : ‖z‖ < 1) :
      G z = ∑' v, (u v:ℂ) * Complex.exp (w v*z) := by
    have h₀ : c < ((b:ℂ)-z).re := by
      rw [Complex.sub_re,Complex.ofReal_re]
      linarith [Complex.re_le_norm z]
    refine (he _ h₀).tsum_eq.symm.trans (tsum_congr fun v => ?_)
    have hp : 0 < (r8Number v:ℝ) := by exact_mod_cast r8_number_pos v
    unfold u w r9Exp
    rw [Real.rpow_def_of_pos hp,Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_mul,← hn v,
      div_eq_mul_inv,← Complex.exp_neg,mul_assoc,← Complex.exp_add]
    congr 2
    ring
  have ht := r10_landau (u := u) (fun _ => by dsimp [u]; positivity) hw hi hg hr hR hG
  apply ht.congr
  intro v
  rw [hx,show b-r = σ by unfold r; ring]

def r10Singleton (z : R8Good N × ℕ) : R8Factors N := ⟨{z},by simp⟩

theorem R10HalfPlane.to_absolute (h : R10HalfPlane N a)
    (hn : ∀ v : R8Factors N, r8Dirichlet a v = (‖r8Dirichlet a v‖:ℂ)) :
    R8Absolute N a := by
  intro σ hs
  have hi : Function.Injective (r10Singleton (N := N)) := by
    intro x y hxy
    simpa only [r10Singleton,singleton_inj] using congrArg Subtype.val hxy
  apply ((h.converges hn hs).comp_injective hi).congr
  intro z
  simp only [Function.comp_apply,r8Dirichlet,r10Singleton,prod_singleton,r8Number,Nat.cast_pow]
  rw [← Real.rpow_natCast_mul (by positivity),mul_comm,Real.rpow_mul_natCast (by positivity)]

structure R10FourthSystem (N : ℕ) (t : ℝ) where
  α : ℕ → ℂ
  β : ℕ → ℂ
  det : ∀ p : R8Good N, α p.1 * β p.1 = 1
  real : ∀ p : R8Good N, conj (α p.1+β p.1) = α p.1+β p.1
  trace : α 2+β 2 = (t:ℂ)
  continuation : R10HalfPlane N (fun p => r8Rankin (r8Fourth (α p) (β p)))

def R10FourthSystem.out {t : ℝ} (x : R10FourthSystem N t) : R8FourthSystem N t :=
  ⟨x.α,x.β,x.det,x.real,x.trace,
    x.continuation.to_absolute (r10_rankin_global (fun p => r8Fourth (x.α p) (x.β p)))⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10Local

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped UpperHalfPlane
open BilateralLocal BilateralLocal.Petersson

 

 
def r10ArchParameters (u : ℝ) (w : Finset (Fin 5)) : Option (r8ArchTail w) → ℂ
  | none => -8*(u:ℂ)
  | some i => -2*(r8ArchRoot u w i:ℂ)

def R10FiniteTransfer (N : ℕ) (t : ℝ) : Prop :=
  2 < |t| → ∃ (x : R10FourthSystem N t) (s : ℕ → Finset (Fin 5))
    (m : ℕ) (ρ : Fin m → ℂ),
    r8Extreme (x.α 2) (x.β 2) ∈ s 2 ∧ (∀ i, -1 ≤ (ρ i).re) ∧
    (R8Absolute N (x.out.second s) → R8LogAbsolute N (x.out.second s) →
      R10Equations N (x.out.second s) r9FiniteKernel (r10CompactFactor ρ) (fun _ => True))

def R10ArchTransfer (N : ℕ) (t u : ℝ) : Prop :=
  0 < u → ∃ (x : R10FourthSystem N t) (s : ℕ → Finset (Fin 5)) (w : Finset (Fin 5)),
    0 ∈ w ∧ (R8Absolute N (x.out.second s) → R8LogAbsolute N (x.out.second s) →
      R10Equations N (x.out.second s) (r9ArchKernel (4*u) (r8ArchRoot u w))
        (r10ScaledReal (r10ArchParameters u w))
        (fun δ => ∀ i, R10NoPole (r10ArchParameters u w i) δ))

structure R10Transfer : Prop where
  hol : ∀ N k : ℕ, Odd N → 2 ≤ k → ∀ f : PeterssonCuspSpace N k, f ≠ 0 →
    ∀ t : ℝ, holEigen f t → R10FiniteTransfer N t
  maass : ∀ N : ℕ, Odd N → ∀ (f : ℍ → ℂ) (t u s : ℝ),
    R7Cusp N f t u s → R10FiniteTransfer N t ∧ R10ArchTransfer N t s

theorem R10FiniteTransfer.out {N : ℕ} {t : ℝ} (h : R10FiniteTransfer N t) :
    R9FiniteTransfer N t := by
  intro ht
  obtain ⟨x,s,m,ρ,hi,hρ,h'⟩ := h ht
  exact ⟨x.out,s,hi,fun ha hl => r10_compact_equations hρ (h' ha hl)⟩

theorem R10ArchTransfer.out {N : ℕ} {t u : ℝ} (h : R10ArchTransfer N t u) :
    R9ArchTransfer N t u := by
  intro hu
  obtain ⟨x,s,w,hw,h'⟩ := h hu
  exact ⟨x.out,s,w,hw,fun ha hl => r10_real_equations (h' ha hl)⟩

theorem R10Transfer.out (h : R10Transfer) : R9Transfer where
  hol N k hn hk f hf t he := (h.hol N k hn hk f hf t he).out
  maass N hn f t u s h' := by
    obtain ⟨h₁,h₂⟩ := h.maass N hn f t u s h'
    exact ⟨h₁.out,h₂.out⟩

theorem r10_local_of_transfer (h : R10Transfer) : R9Local :=
  r9_local_of_transfer h.out

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10Closure

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

theorem r10_positive : R10Positive := R10K.positive R10K.proved

theorem frozen_of_physical (hl : R10Transfer) (ht : R10Inputs R9MS.PhysicalPair) : Frozen :=
  frozen_of_weak_inversion (r10_local_of_transfer hl)
    (r9_trace_of_green (fun _ _ _ _ h => R9MS.PhysicalPair.greenPair h) (ht.trace r10_positive))

theorem frozen_of_physical_local (hl : R9Local) (ht : R10Inputs R9MS.PhysicalPair) : Frozen :=
  frozen_of_weak_inversion hl
    (r9_trace_of_green (fun _ _ _ _ h => R9MS.PhysicalPair.greenPair h) (ht.trace r10_positive))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11Norm

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set Complex BilateralLocal.Petersson.Window

def r11Regular (t u : ℝ) :=
  (↑(8 * Real.cosh (Real.pi*t) / Real.pi):ℂ) * kuzCommonRegularKernel t u

def r11Exceptional (a u : ℝ) :=
  (↑(8 * Real.cos (Real.pi*a) / Real.pi):ℂ) * kuzCommonMaassKernel (a:ℂ) u

theorem r11_reg (t : ℝ) {u : ℝ} (hu : 0 < u) :
    r11Regular t u = (8/(Real.pi:ℂ))*(ordinaryK t (2*Real.pi*u):ℂ)^2 := by
  unfold r11Regular kuzCommonRegularKernel ordinaryK
  rw [eisensteinBesselK_imaginary _ (by positivity),← ofReal_pow,← ofReal_pow,mul_pow,Real.sq_sqrt (Real.cosh_pos _).le]
  push_cast
  ring

theorem r11_exc {a : ℝ} (ha : |a| < 1/2) {u : ℝ} (hu : 0 < u) :
    r11Exceptional a u = (8/(Real.pi:ℂ))*(exceptionalK a (2*Real.pi*u):ℂ)^2 := by
  unfold r11Exceptional kuzCommonMaassKernel exceptionalK
  rw [eisensteinBesselK_realOrder (by linarith : |a| ≤ 1) (by positivity),← ofReal_pow,← ofReal_pow,
    mul_pow,Real.sq_sqrt (real_cos_pi_mul_pos_of_abs_lt_half ha).le]
  push_cast
  ring

theorem r11_reg_one (t : ℝ) : (∫ u in Ioi (0:ℝ), r11Regular t u) = 1 := by
  unfold r11Regular kuzCommonRegularKernel
  rw [integral_const_mul,integral_eisensteinBesselK_imaginary_sq_two_pi,
    ← ofReal_mul,← ofReal_one]
  congr 1
  field_simp [Real.cosh_pos,Real.pi_ne_zero]

theorem r11_reg_norm (t : ℝ) : (∫ u in Ioi (0:ℝ), ‖r11Regular t u‖) = 1 := by
  simp only [r11Regular,norm_mul,integral_const_mul,integral_norm_kuzCommonRegularKernel,
    norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 8*Real.cosh (Real.pi*t)/Real.pi)]
  field_simp [Real.cosh_pos,Real.pi_ne_zero]

theorem r11_exc_one {a : ℝ} (ha : |a| < 1/2) :
    (∫ u in Ioi (0:ℝ), r11Exceptional a u) = 1 := by
  unfold r11Exceptional kuzCommonMaassKernel
  rw [integral_const_mul,integral_eisensteinBesselK_exceptional_sq_two_pi ha,
    ← ofReal_mul,← ofReal_one]
  congr 1
  field_simp [(real_cos_pi_mul_pos_of_abs_lt_half ha).ne',Real.pi_ne_zero]

theorem r11_reg_int (t : ℝ) : IntegrableOn (r11Regular t) (Ioi (0:ℝ)) := by
  by_contra hn
  exact one_ne_zero ((r11_reg_one t).symm.trans (integral_undef hn))

theorem r11_exc_int {a : ℝ} (ha : |a| < 1/2) : IntegrableOn (r11Exceptional a) (Ioi (0:ℝ)) := by
  by_contra hn
  exact one_ne_zero ((r11_exc_one ha).symm.trans (integral_undef hn))

theorem r11_reg_meas : Measurable (Function.uncurry r11Regular) :=
  (by fun_prop : Measurable fun p : ℝ × ℝ => (↑(8*Real.cosh (Real.pi*p.1)/Real.pi):ℂ)).mul
    measurable_kuzCommonRegularKernel

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11Fubini

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set
variable {Ω : Type} [MeasurableSpace Ω]

theorem R9Plane.sfinite {ν : Measure Ω} (p : R9Plane ν) : SFinite ν := by
  let _ := p.finite
  rw [p.push]
  infer_instance

theorem R8Spectrum.countableI (p : R8Spectrum Ω) : Countable p.I := by
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion (fun n : ℕ => (p.discrete n).countable)).mono
  intro i _
  obtain ⟨n,hn⟩ := exists_nat_gt |p.u (p.ord i)|
  exact Set.mem_iUnion.mpr ⟨n,hn.le⟩

theorem r11_cont {ν : Measure Ω} [SFinite ν] {A : Ω → ℂ} (hA : Integrable A ν)
    {t : Ω → ℝ} (ht : Measurable t) :
    let f := fun u => ∫ i, A i * r11Regular (t i) u ∂ν
    IntegrableOn f (Ioi (0:ℝ)) ∧ (∫ u in Ioi (0:ℝ), f u) = ∫ i, A i ∂ν := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let F (p : Ω × ℝ) := A p.1 * r11Regular (t p.1) p.2
  have hm : AEStronglyMeasurable F (ν.prod μ) :=
    (hA.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (r11_reg_meas.comp ((ht.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
  have hi : Integrable F (ν.prod μ) := by
    rw [integrable_prod_iff hm]
    refine ⟨Eventually.of_forall fun i => (r11_reg_int (t i)).const_mul (A i),?_⟩
    simp only [F,μ,norm_mul,integral_const_mul,r11_reg_norm,mul_one]
    exact hA.norm
  refine ⟨hi.integral_prod_right,?_⟩
  dsimp only
  change (∫ u, (∫ i, F (i,u) ∂ν) ∂μ) = _
  rw [← integral_prod_symm F hi,integral_prod F hi]
  simp only [F,μ,integral_const_mul,r11_reg_one,mul_one]

theorem r11_disc {ι : Type} [Countable ι] {A : ι → ℂ} (hA : Summable (fun i => ‖A i‖))
    (t : ι → ℝ) :
    let f := fun u => ∑' i, A i * r11Regular (t i) u
    IntegrableOn f (Ioi (0:ℝ)) ∧ (∫ u in Ioi (0:ℝ), f u) = ∑' i, A i := by
  let F (i : ι) (u : ℝ) := A i * r11Regular (t i) u
  have hi (i) : IntegrableOn (F i) (Ioi (0:ℝ)) := (r11_reg_int _).const_mul _
  have hs : Summable (fun i => ∫ u in Ioi (0:ℝ), ‖F i u‖) := by
    simpa only [F,norm_mul,integral_const_mul,r11_reg_norm,mul_one] using hA
  dsimp only
  constructor
  · apply integrable_tsum_of_finite_sum_eNorm (fun i => (hi i).aestronglyMeasurable)
    simp_rw [← fun i => ofReal_integral_norm_eq_lintegral_eNorm (hi i)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hs]
    exact ENNReal.ofReal_lt_top
  · change (∫ u in Ioi (0:ℝ), ∑' i, F i u) = _
    rw [← integral_tsum_of_summable_integral_norm hi hs]
    simp only [F,integral_const_mul,r11_reg_one,mul_one]

theorem r11_exc_sum {ι : Type} [Fintype ι] (A : ι → ℂ)
    {t : ι → ℝ} (ht : ∀ i, |t i| < 1/2) :
    let f := fun u => ∑ i, A i * r11Exceptional (t i) u
    IntegrableOn f (Ioi (0:ℝ)) ∧ (∫ u in Ioi (0:ℝ), f u) = ∑ i, A i := by
  have hi (i) (_ : i ∈ (Finset.univ : Finset ι)) :=
    (r11_exc_int (ht i)).const_mul (A i)
  refine ⟨integrable_finsetSum _ hi,?_⟩
  dsimp only
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul,fun i => r11_exc_one (ht i),mul_one]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11Rows

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set Complex R9MS
open scoped ContDiff Topology
namespace R8Spectrum
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
  {r s m n : ℕ} {ε : ℤ} {B B' : Ω → ℕ → ℂ}
  {a b : ℝ} {g : ℝ → ℂ}

def r11Common (p : R8Spectrum Ω) (B B' : Ω → ℕ → ℂ) (P : 𝓢(ℂ,ℂ))
    (ε : ℤ) (m n : ℕ) (u : ℝ) :=
  let V := r10Product ε P B B' m n
  (∑' i : p.I, V (p.u (p.ord i)) (p.ord i) * r11Regular (p.u (p.ord i)) u) +
  (∑ i : p.E, V ((p.a (p.exc i):ℂ)*Complex.I) (p.exc i) * r11Exceptional (p.a (p.exc i)) u) +
  (∫ i, V (p.u i) i * r11Regular (p.u i) u ∂p.ν)

def R11Abs (p : R8Spectrum Ω) (B B' : Ω → ℕ → ℂ) (P : 𝓢(ℂ,ℂ))
    (ε : ℤ) (m n : ℕ) : Prop :=
  let V := r10Product ε P B B' m n
  Summable (fun i : p.I => ‖V (p.u (p.ord i)) (p.ord i)‖) ∧
    Integrable (fun i => V (p.u i) i) p.ν

theorem R11Abs.common (he : ∀ i, p.a (p.exc i) < 1/2) (q : R9Plane p.ν)
    {P : 𝓢(ℂ,ℂ)} (h : p.R11Abs B B' P ε m n) :
    IntegrableOn (p.r11Common B B' P ε m n) (Ioi (0:ℝ)) ∧
      (∫ u in Ioi (0:ℝ), p.r11Common B B' P ε m n u) = p.radialSeries B B' P ε m n := by
  let _ := p.countableI
  let _ := q.sfinite
  let V := r10Product ε P B B' m n
  have ho := r11_disc h.1 (fun i => p.u (p.ord i))
  have hx := r11_exc_sum (fun i => V ((p.a (p.exc i):ℂ)*Complex.I) (p.exc i))
    (t:=fun i => p.a (p.exc i)) (fun i => by rw [abs_of_nonneg (p.excData i).2.2];exact he i)
  have hc := r11_cont h.2 p.mu
  refine ⟨(ho.1.add hx.1).add hc.1,?_⟩
  unfold r11Common radialSeries
  dsimp only
  exact (integral_add (ho.1.add hx.1) hc.1).trans (congrArg₂ (·+·)
    ((integral_add ho.1 hx.1).trans (congrArg₂ (·+·) ho.2 hx.2)) hc.2)

end R8Spectrum

def r11Diagonal (P : 𝓢(ℂ,ℂ)) (r m n : ℕ) (ε : ℤ) (u : ℝ) :=
  if ε = 1 then R8Spectrum.r9Delta r m n * (2 * ∫ t : ℝ,
    kuzRadialFromPlane (P : ℂ → ℂ) (t^2/4+1) *
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(u:ℂ)*(t:ℂ))) else 0

theorem r11_diagonal (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ))
    (r m n : ℕ) (ε : ℤ) :
    IntegrableOn (r11Diagonal P r m n ε) (Ioi (0:ℝ)) ∧
      (∫ u in Ioi (0:ℝ), r11Diagonal P r m n ε u) =
       if ε = 1 then R8Spectrum.r9Delta r m n * kuzRadialFromPlane (P : ℂ → ℂ) 1 else 0 := by
  by_cases he : ε = 1
  · unfold r11Diagonal
    simp only [he,ite_true,integral_const_mul,r11_spec_diagonal P hp]
    exact ⟨((r11_spec_diagonal_int P hp).const_mul (2:ℂ)).const_mul _,trivial⟩
  · unfold r11Diagonal
    simp [he]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11Common

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R9MS
open scoped ContDiff
namespace R8Spectrum
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
  {r s : ℕ} {ε : ℤ} {B B' : Ω → ℕ → ℂ}

def CommonTrace (p : R8Spectrum Ω) (B B' : Ω → ℕ → ℂ)
    (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s) (ε : ℤ) : Prop :=
  ∀ P : 𝓢(ℂ,ℂ), IsKuzRadial (P : ℂ → ℂ) →
    ∀ m n : ℕ, 0 < m → ∀ hn : 0 < n, ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)),
      p.r11Common B B' P ε m n u = r11Off hr hs hrs P ε m hn u + r11Diagonal P r m n ε u

theorem CommonTrace.integrate {hr : 0 < r} {hs : 0 < s} {hrs : r.Coprime s}
    (he : |ε| = 1) (hex : ∀ i, p.a (p.exc i) < 1/2) (q : R9Plane p.ν)
    (h : p.CommonTrace B B' hr hs hrs ε)
    {P : 𝓢(ℂ,ℂ)} (hp : IsKuzRadial (P : ℂ → ℂ)) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ha : p.R11Abs B B' P ε m n) :
    p.radialSeries B B' P ε m n =
      (∑' c, r10Orbital hs hrs ε P m n c) +
        if ε = 1 then r9Delta r m n * kuzRadialFromPlane (P : ℂ → ℂ) 1 else 0 := by
  have hg := r11_geo_sum hr hs hrs P he hm hn
  have hd := r11_diagonal P hp r m n ε
  rw [← (ha.common hex q).2, integral_congr_ae (h P hp m n hm hn),
    integral_add hg.1 hd.1,hg.2,hd.2]

theorem r11_log_abs [MeasurableSingletonClass Ω] [NeZero (r*s)] {εL εR : ℤ}
    (he : |ε| = 1) (j : p.Joint (r*s) ε B B') (ha : ∀ i, p.a i ≤ 1/9)
    (wL : R7Synthesis (r*s) εL p.ν p.u B) (wR : R7Synthesis (r*s) εR p.ν p.u B')
    {X : ℝ} (hx : 0 < X) {φ : ℝ → ℂ} (hd : ContDiff ℝ ∞ φ)
    (hφ : Function.support φ ⊆ Icc (-8:ℝ) 8)
    {g : ℝ → ℂ} {a b : ℝ} (hg : ContDiff ℝ ∞ g) (h0 : 0 < a) (hab : a ≤ b)
    (hg₀ : ∀ x ∉ Icc a b, g x = 0) (heq : ∀ x > 0, φ (Real.log (x/X)) = r9Profile g x)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    p.R11Abs B B' (kuzRadialTestInverse g hg h0 hg₀) ε m n := by
  have hD : ε ≠ 0 := by intro h; simp [h] at he
  have ht (K : ℝ → ℂ) : (∫ x in Icc a b, g x * K x) = r7SpectralIntegral X φ K := by
    rw [← r9_profile_transform h0 hg₀,← r9_transform_agree
      (Φ:=fun x => φ (Real.log (x/X))) heq, r8_transform_log hx hφ]
  obtain ⟨_,hh,hi⟩ := p.series_absolute ha j.d (j.right he) one_ne_zero hD wL wR ε hx hd hφ hm hn
    (T:=fun K => ∫ x in Icc a b, g x * K x) ht
  have ho (i : Ω) := r10_product r10_positive ε B B' hg h0 hab hg₀ hm hn (p.u i:ℂ)
    (by simp) i (Real.cosh_pos (Real.pi*p.u i))
  exact ⟨hh.congr fun i => congrArg norm (ho (p.ord i)).symm,
    hi.congr (Eventually.of_forall fun i => (ho i).symm)⟩

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11CommonFormula

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R9MS
open scoped ContDiff
namespace R8Spectrum
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
  {r s : ℕ} {ε : ℤ} {B B' : Ω → ℕ → ℂ}

set_option maxHeartbeats 1300000 in
theorem CommonTrace.formula [MeasurableSingletonClass Ω] [NeZero (r*s)] {εL εR : ℤ}
    {hr : 0 < r} {hs : 0 < s} {hrs : r.Coprime s}
    (he : |ε| = 1) (j : p.Joint (r*s) ε B B') (ha : ∀ i, p.a i ≤ 1/9)
    (wL : R7Synthesis (r*s) εL p.ν p.u B) (wR : R7Synthesis (r*s) εR p.ν p.u B')
    (q : R9Plane p.ν)
    (hpet : ε = 1 → R9Petersson j.d (j.right he) hs hrs)
    (h : p.CommonTrace B B' hr hs hrs ε) :
    p.Formula r s ε B B' := by
  have hD : ε ≠ 0 := by intro h; simp [h] at he
  have hex (i : p.E) : p.a (p.exc i) < 1/2 := (ha _).trans_lt (by norm_num)
  intro X hx φ hd hφ m n hm hn
  rw [← r8_matrix_geom,← p.series_eq ha j.d (j.right he) one_ne_zero hD wL wR ε hx hd hφ hm hn
    (r8_transform_log hx hφ)]
  obtain ⟨g,a,b,hg,h0,hab,hg₀,heq⟩ := (r8_test_log hx hd hφ).inverse
  have hP : IsKuzRadial (kuzRadialTestInverse g hg h0 hg₀ : ℂ → ℂ) := by
    unfold kuzRadialTestInverse
    rw [SchwartzMap.fourierInv_coe]
    exact (isKuzRadial_frequency _ _ _ _).fourierInv
  have hat := r11_log_abs he j ha wL wR hx hd hφ hg h0 hab hg₀ heq hm hn
  have hw := h.integrate he hex q hP hm hn hat
  rw [r10_series r10_positive ε B B' hg h0 hab hg₀ hm hn hex,
    (r10_orbital_sum hs hrs hr ε hm hn hg h0 hab hg₀).2,r10_center hg h0 hg₀] at hw
  rw [r9_geom_agree heq hr ε hm hn,r9_transform_agree heq]
  rw [← show r8Transform (r9Profile g) = _ from funext (r9_profile_transform h0 hg₀)] at hw
  unfold series
  rw [add_assoc,add_assoc,← add_assoc (∑' i : p.I, _)]
  change _ = _ + p.waveSeries B B' (r8Transform (r9Profile g)) ε m n
  rw [hw]
  by_cases hp : ε = 1
  · simp only [hp,ite_true]
    have hh := r9_hol_disk j.d (j.right he) hs hrs hr (hpet hp) hm hn h0 hab hg.continuous hg₀
    unfold r9Profile
    rw [hh]
    ring
  · simp [hp]

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SpecSeed

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane MatrixGroups
open BilateralLocal.Petersson R10Petersson
noncomputable section

def r11SpecProfile (P : 𝓢(ℂ,ℂ)) (ε m : ℤ) (y v : ℝ) : ℂ :=
  ∫ X : ℝ, r11DiagProfile P (if ε=1 then 1 else 0) y v X * cuspPhase m X

theorem r11_spec_seed (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ))
    (ε m : ℤ) {y : ℝ} (hy : 0 < y) (z : ℍ) :
    r11SpecMode (r11SpecKernel P ε) m z y = cuspPoincareSeed m (r11SpecProfile P ε m y) z := by
  rw [r11_spec_mode_eq P hp ε m z hy,cuspPoincareSeed,fourier_eq_cuspPhase,mul_comm]
  rfl

def R11QuadProfile (V : ℝ → ℂ) : Prop :=
  Measurable V ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, 0 < v → ‖V v‖ ≤ C*v^2

theorem r11_spec_profile_quad (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ))
    (ε m : ℤ) {y : ℝ} (hy : 0 < y) :
    R11QuadProfile (r11SpecProfile P ε m y) := by
  constructor
  · unfold r11SpecProfile r11DiagProfile kuzRadialFromPlane cuspPhase
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    have hP : Measurable (P : ℂ → ℂ) := P.continuous.measurable
    fun_prop
  obtain ⟨C,hC,h⟩ := r11_spec_mode_le P hp ε m hy
  refine ⟨C,hC,fun v hv => ?_⟩
  have hh := h (horocyclePoint 0 v hv)
  rw [r11_spec_seed P hp ε m hy,cuspPoincareSeed,fourier_eq_cuspPhase,norm_mul,cuspPhase_norm,mul_one] at hh
  exact hh

def r11SpecPoint (N : ℕ) (p : EisensteinOrientedPrimitiveRow N) (w : ℍ) :=
  (orientedPrimitiveRowRepresentative N p).val • w

def r11SpecSeries (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (w : ℍ) :=
  ∑' p : EisensteinOrientedPrimitiveRow N, cuspPoincareSeed m V (r11SpecPoint N p w)

theorem r11_spec_height (N : ℕ) (w : ℍ) (p : EisensteinOrientedPrimitiveRow N) :
    (r11SpecPoint N p w).im ^ 2 = ‖eisensteinLatticeTerm w 2 p.val‖ := by
  let g := (orientedPrimitiveRowRepresentative N p).val
  have hBottom : (g 1 0, g 1 1) = p.val := orientedPrimitiveRowRepresentative_bottom N p
  have hHeight : (g • w).im = w.im / Complex.normSq (R10Petersson.latticeDenominator w p.val) := by
    have h₀ : g 1 0 = p.val.1 := congrArg Prod.fst hBottom
    have h₁ : g 1 1 = p.val.2 := congrArg Prod.snd hBottom
    rw [ModularGroup.im_smul_eq_div_normSq, R10Petersson.modular_denominator, h₀, h₁, R10Petersson.latticeDenominator]
  rw [eisensteinLatticeTerm,← hHeight,Complex.cpow_two,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (g • w).im_pos.le]
  rfl

theorem r11_spec_summable (N : ℕ) (m : ℤ) {V : ℝ → ℂ} (hV : R11QuadProfile V) (w : ℍ) :
    Summable (fun p => ‖cuspPoincareSeed m V (r11SpecPoint N p w)‖) := by
  obtain ⟨C,_,h⟩ := hV.2
  have hs' : Summable (fun p : EisensteinOrientedPrimitiveRow N => C*‖eisensteinLatticeTerm w 2 p.val‖) :=
    ((summable_norm_eisensteinLatticeTerm w (s:=2) (by norm_num)).comp_injective Subtype.val_injective).mul_left C
  refine hs'.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
  rw [cuspPoincareSeed,fourier_eq_cuspPhase,norm_mul,cuspPhase_norm,mul_one,← r11_spec_height]
  exact h _ (r11SpecPoint N p w).im_pos

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SpecFiber

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane MatrixGroups
open BilateralLocal.Petersson R10Petersson
noncomputable section

theorem r11_spec_line (m : ℤ) {V : ℝ → ℂ} (hV : R11QuadProfile V)
    {y : ℝ} (hy : 0 < y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ℝ, 0 < q →
      Integrable (realCuspPoincareKernel q m V y) ∧
      (∫ x : ℝ, ‖realCuspPoincareKernel q m V y x‖) ≤ (q^4)⁻¹ * B := by
  obtain ⟨C,hC,h⟩ := hV.2
  let b (x : ℝ) := (C * y^2) * ‖(((y : ℂ) + (x : ℂ) * I)^4)⁻¹‖
  have hb : Integrable b := (integrable_peterssonLinePower (by decide : 2 ≤ 4) hy).norm.const_mul _
  refine ⟨∫ x : ℝ, b x,integral_nonneg (fun x => by unfold b; positivity),fun q hq => ?_⟩
  have hM : Measurable (realCuspPoincareKernel q m V y) := by
    have hv := hV.1
    unfold realCuspPoincareKernel cuspPhase
    fun_prop
  have hL (x : ℝ) : ‖realCuspPoincareKernel q m V y x‖ ≤ (q^4)⁻¹ * b x := by
    unfold realCuspPoincareKernel
    dsimp only
    rw [norm_mul,cuspPhase_norm,mul_one]
    refine (h _ (by positivity)).trans_eq ?_
    unfold b
    rw [norm_inv,norm_pow,show 4=2*2 by decide,pow_mul,pow_mul,
      ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      mul_zero,sub_zero,add_zero,zero_add,mul_one]
    simp only [mul_pow,div_eq_mul_inv,mul_inv,inv_pow]
    ring
  have hb' := hb.const_mul ((q^4)⁻¹)
  have hi := hb'.mono' hM.aestronglyMeasurable (Eventually.of_forall hL)
  refine ⟨hi,?_⟩
  rw [← integral_const_mul]
  exact integral_mono hi.norm hb' hL

def r11SpecFiber {r s c : ℕ} [NeZero (s*c)] (cell : (ZMod (s*c))ˣ → CrossCuspCell r s c)
    (b m : ℤ) (V : ℝ → ℂ) (y x : ℝ) : ℂ :=
  ∑ u, cuspPhase m (((cell u).top : ℝ) / (s*c:ℕ)) *
    ∑' j : ℤ, realCuspPoincareKernel (Real.sqrt r * (s*c:ℕ)) m V y
      (x + ((((b : ℝ) + ((cell u).bottom : ℝ) / (s*c:ℕ)) / r) + (j:ℝ)))

def r11SpecFibers {r s : ℕ} (hs : 0 < s) (hrs : r.Coprime s)
    {b d : ℤ} (hBez : (r:ℤ)*d - (s:ℤ)*b = 1) (m : ℤ) (V : ℝ → ℂ) (y x : ℝ) : ℂ :=
  ∑' c : CrossCuspModulus r,
    letI : NeZero (s*c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
    r11SpecFiber (crossCuspCanonicalCell hs hrs hBez c) b m V y x

theorem r11_spec_fiber_bound {r s c : ℕ} [NeZero (s*c)]
    (cell : (ZMod (s*c))ˣ → CrossCuspCell r s c) (b m : ℤ) (V : ℝ → ℂ) (y : ℝ)
    (hF : Integrable (realCuspPoincareKernel (Real.sqrt r * (s*c:ℕ)) m V y)) :
    IntegrableOn (r11SpecFiber cell b m V y) (Ico (0:ℝ) 1) ∧
      (∫ x in Ico (0:ℝ) 1, ‖r11SpecFiber cell b m V y x‖) ≤
      ((s*c:ℕ):ℝ) * ∫ x : ℝ, ‖realCuspPoincareKernel (Real.sqrt r * (s*c:ℕ)) m V y x‖ := by
  let F := realCuspPoincareKernel (Real.sqrt r * (s*c:ℕ)) m V y
  let shift (u : (ZMod (s * c))ˣ) := ((b : ℝ) + ((cell u).bottom : ℝ) / (s * c : ℕ)) / r
  let T (u : (ZMod (s * c))ˣ) (x : ℝ) := cuspPhase m (((cell u).top : ℝ) / (s * c : ℕ)) *
    ∑' l : ℤ, F (x + (shift u + (l : ℝ)))
  have hI (u : (ZMod (s * c))ˣ) : IntegrableOn (T u) (Ico (0 : ℝ) 1) volume :=
    (integrable_periodized_shift F hF (shift u)).const_mul _
  have hNorm (u : (ZMod (s * c))ˣ) :
      (∫ x in Ico (0 : ℝ) 1, ‖T u x‖) ≤ ∫ x : ℝ, ‖F x‖ := by
    simpa only [T, norm_mul, cuspPhase_norm, one_mul] using
      (periodized_shift_integrable_integral_norm F hF (shift u)).2.2
  have hFiber : IntegrableOn (r11SpecFiber cell b m V y) (Ico (0 : ℝ) 1) volume :=
    integrable_finsetSum Finset.univ (fun u _ => hI u)
  refine ⟨hFiber, ?_⟩
  have hFin : IntegrableOn (fun x : ℝ => ∑ u, ‖T u x‖) (Ico (0 : ℝ) 1) volume :=
    integrable_finsetSum Finset.univ (fun u _ => (hI u).norm)
  calc
    _ ≤ ∫ x in Ico (0 : ℝ) 1, ∑ u, ‖T u x‖ :=
      integral_mono hFiber.norm hFin (fun x => norm_sum_le _ _)
    _ = ∑ u, ∫ x in Ico (0 : ℝ) 1, ‖T u x‖ := integral_finsetSum _ (fun u _ => (hI u).norm)
    _ ≤ ∑ _u : (ZMod (s * c))ˣ, ∫ x : ℝ, ‖F x‖ := Finset.sum_le_sum (fun u _ => hNorm u)
    _ = ((s * c).totient : ℝ) * ∫ x : ℝ, ‖F x‖ := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
    _ ≤ ((s * c : ℕ) : ℝ) * ∫ x : ℝ, ‖F x‖ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le (s * c))
        (integral_nonneg fun x => norm_nonneg (F x))
theorem r11_spec_modulus_mass_le {r s c k : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hk : 3 ≤ k) :
    ((s * c : ℕ) : ℝ) * ((Real.sqrt r * (s * c : ℕ)) ^ k)⁻¹ ≤ ((c : ℝ) ^ 2)⁻¹ := by
  let q := Real.sqrt r * (s * c : ℕ)
  have hRoot : 1 ≤ Real.sqrt (r : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ r by exact_mod_cast hr)
  have hscq : ((s * c : ℕ) : ℝ) ≤ q := by
    simpa only [q, one_mul] using mul_le_mul_of_nonneg_right hRoot (show 0 ≤ ((s * c : ℕ) : ℝ) by positivity)
  have hcs : (c : ℝ) ≤ ((s * c : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ s by exact_mod_cast hs)
      (show 0 ≤ (c : ℝ) by positivity)
  have hq : 0 < q := (show 0 < (c : ℝ) by exact_mod_cast hc).trans_le (hcs.trans hscq)
  have hq₁ : 1 ≤ q := (show (1 : ℝ) ≤ c by exact_mod_cast hc).trans (hcs.trans hscq)
  change ((s * c : ℕ) : ℝ) * (q ^ k)⁻¹ ≤ _
  calc
    _ ≤ q * (q ^ k)⁻¹ := mul_le_mul_of_nonneg_right hscq (by positivity)
    _ ≤ q * (q ^ 3)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hq₁ hk)) hq.le
    _ = (q ^ 2)⁻¹ := by field_simp [hq.ne']
    _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (hcs.trans hscq) 2)

end
end Goldbach.Dyadic2k.HighModulus
end

