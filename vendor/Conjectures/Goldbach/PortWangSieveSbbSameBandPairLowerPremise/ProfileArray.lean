import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileArrayDefs
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SelBound

/- ProfileBasis -/
section

/-! Compact log bump and fourth-derivative estimate for modulated translates. -/

open Finset MeasureTheory Goldbach.Dyadic2k.HighModulus
open scoped ContDiff FourierTransform
noncomputable section
namespace BB.Profile

private def bump (h : ℝ) : ℂ :=
  ((Real.smoothTransition (h + 1) - Real.smoothTransition h : ℝ) : ℂ)

private theorem bump_smooth : ContDiff ℝ ∞ bump := by
  unfold bump
  exact Complex.ofRealCLM.contDiff.comp
    ((Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
      Real.smoothTransition.contDiff)

private theorem crossCuspExp_shift_smooth (i : ℤ) (t : ℝ) :
    ContDiff ℝ ∞ (fun h : ℝ => crossCuspExp (t * (h + i))) := by
  unfold crossCuspExp
  apply ContDiff.cexp
  exact contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const)))

theorem basis_sum (t : ℝ) {h : ℝ} (hh : h ∈ Set.Icc (-60:ℝ) 60) :
    (∑ i ∈ shifts, basis i t (h-i)) = crossCuspExp (t*h) := by
  have hterm : ∀ i : ℤ, basis i t (h - i) =
      ((Real.smoothTransition (h - (i : ℝ) + 1) - Real.smoothTransition (h - (i : ℝ)) : ℝ) : ℂ) *
        crossCuspExp (t * h) := by
    intro i
    simp only [basis, sub_add_cancel]
  simp_rw [hterm, ← Finset.sum_mul]
  suffices hsum :
      (∑ i ∈ shifts,
        (Real.smoothTransition (h - (i : ℝ) + 1) - Real.smoothTransition (h - (i : ℝ)))) = 1 by
    rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]
  let g : ℤ → ℝ := fun k => Real.smoothTransition (h - (k : ℝ))
  have hrew : ∀ i : ℤ,
      Real.smoothTransition (h - (i : ℝ) + 1) - Real.smoothTransition (h - (i : ℝ)) =
        g (i - 1) - g i := by
    intro i
    simp only [g, Int.cast_sub, Int.cast_one]
    congr 2
    ring
  simp_rw [hrew]
  rw [shifts, Finset.sum_sub_distrib]
  have hshift :
      (∑ i ∈ Icc (-60 : ℤ) 60, g (i - 1)) = ∑ j ∈ Icc (-61 : ℤ) 59, g j := by
    refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_Icc] at hi ⊢
      omega
    · intro i₁ _ i₂ _ h12
      omega
    · intro j hj
      refine ⟨j + 1, ?_, by omega⟩
      simp only [mem_Icc] at hj ⊢
      omega
    · intro _ _
      rfl
  rw [hshift]
  have h1 : Icc (-61 : ℤ) 59 = insert (-61) (Icc (-60 : ℤ) 59) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have h2 : Icc (-60 : ℤ) 60 = insert 60 (Icc (-60 : ℤ) 59) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hg1 : g (-61) = 1 := by
    simp only [g]
    apply Real.smoothTransition.one_of_one_le
    push_cast
    linarith [hh.1]
  have hg2 : g 60 = 0 := by
    simp only [g]
    apply Real.smoothTransition.zero_of_nonpos
    push_cast
    linarith [hh.2]
  rw [hg1, hg2]
  ring

theorem basis_smooth (i : ℤ) (t : ℝ) : ContDiff ℝ ∞ (basis i t) :=
  bump_smooth.mul (crossCuspExp_shift_smooth i t)

theorem basis_supp (i : ℤ) (t : ℝ) :
    Function.support (basis i t) ⊆ Set.Icc (-8:ℝ) 8 := by
  intro h hh
  rw [Function.mem_support] at hh
  constructor
  · by_contra! hlt
    apply hh
    rw [basis,
      Real.smoothTransition.zero_of_nonpos (by linarith : h + 1 ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : h ≤ 0),
      sub_self, Complex.ofReal_zero, zero_mul]
  · by_contra! hgt
    apply hh
    rw [basis,
      Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ h + 1),
      Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ h),
      sub_self, Complex.ofReal_zero, zero_mul]

private theorem norm_crossCuspExp (x : ℝ) : ‖crossCuspExp x‖ = 1 := by
  rw [crossCuspExp]
  have harg : (2 : ℂ) * ↑Real.pi * Complex.I * (x : ℂ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private theorem basis_eq_const_mul (i : ℤ) (t : ℝ) :
    basis i t = fun h : ℝ => crossCuspExp (t * i) * (bump h * crossCuspExp (t * h)) := by
  funext h
  have hexp : crossCuspExp (t * (h + i)) = crossCuspExp (t * i) * crossCuspExp (t * h) := by
    simp only [crossCuspExp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [basis, bump, hexp]
  ring

private theorem iteratedDeriv_cexp_mul (c : ℂ) (m : ℕ) (h : ℝ) :
    iteratedDeriv m (fun x : ℝ => Complex.exp (c * (x : ℂ))) h =
      c ^ m * Complex.exp (c * (h : ℂ)) := by
  induction m generalizing h with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun x : ℝ => Complex.exp (c * (x : ℂ))) =
        fun x : ℝ => c ^ m * Complex.exp (c * (x : ℂ)) := funext ih
    rw [hfun]
    have hd : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c h := by
      simpa using (hasDerivAt_id h).ofReal_comp.const_mul c
    have hcexp : HasDerivAt (fun x : ℝ => c ^ m * Complex.exp (c * (x : ℂ)))
        (c ^ m * (Complex.exp (c * (h : ℂ)) * c)) h := hd.cexp.const_mul (c ^ m)
    rw [hcexp.deriv]
    ring

private theorem norm_iteratedDeriv_crossCuspExp_mul (t : ℝ) (m : ℕ) (h : ℝ) :
    ‖iteratedDeriv m (fun x : ℝ => crossCuspExp (t * x)) h‖ = (2 * Real.pi * |t|) ^ m := by
  let c : ℂ := 2 * ↑Real.pi * Complex.I * (t : ℂ)
  have hfun : (fun x : ℝ => crossCuspExp (t * x)) = fun x : ℝ => Complex.exp (c * (x : ℂ)) := by
    funext x
    simp only [crossCuspExp, c]
    congr 1
    push_cast
    ring
  rw [hfun, iteratedDeriv_cexp_mul, norm_mul, norm_pow]
  have hnorm_exp : ‖Complex.exp (c * (h : ℂ))‖ = 1 := by
    have h1 : Complex.exp (c * (h : ℂ)) = crossCuspExp (t * h) := by
      simpa using (congrFun hfun h).symm
    rw [h1, norm_crossCuspExp]
  have hnorm_c : ‖c‖ = 2 * Real.pi * |t| := by
    simp only [c, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, abs_of_pos Real.pi_pos]
  rw [hnorm_exp, hnorm_c, mul_one]

private theorem norm_iteratedDeriv_crossCuspExp_le (t : ℝ) {m : ℕ} (hm : m ≤ 4) (h : ℝ) :
    ‖iteratedDeriv m (fun x : ℝ => crossCuspExp (t * x)) h‖ ≤
      (2 * Real.pi) ^ 4 * (1 + |t|) ^ 4 := by
  rw [norm_iteratedDeriv_crossCuspExp_mul, mul_pow]
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have h1 : (2 * Real.pi) ^ m ≤ (2 * Real.pi) ^ 4 := pow_le_pow_right₀ hpi hm
  have h2 : |t| ^ m ≤ (1 + |t|) ^ 4 :=
    (pow_le_pow_left₀ (abs_nonneg t) (by linarith : |t| ≤ 1 + |t|) m).trans
      (pow_le_pow_right₀ ht1 hm)
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

private theorem bump_deriv_bound_one (k : ℕ) :
    ∃ M : ℝ, ∀ h ∈ Set.Icc (-8 : ℝ) 8, ‖iteratedDeriv k bump h‖ ≤ M := by
  have hcont : Continuous (fun h => ‖iteratedDeriv k bump h‖) :=
    (bump_smooth.continuous_iteratedDeriv k (by simp)).norm
  obtain ⟨h₀, _, hh₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by norm_num⟩ : (Set.Icc (-8 : ℝ) 8).Nonempty) hcont.continuousOn
  exact ⟨‖iteratedDeriv k bump h₀‖, fun h hh => hh₀ hh⟩

theorem basis_bound : ∃ C : ℝ, 0 < C ∧ ∀ (i : ℤ), i ∈ shifts → ∀ (t : ℝ),
    ∀ h ∈ Set.Icc (-8:ℝ) 8, ∀ n : ℕ, n ≤ 4 →
      ‖iteratedDeriv n (basis i t) h‖ ≤ C*(1+|t|)^4 := by
  choose f hf using bump_deriv_bound_one
  let M : ℝ := max 1 ((Finset.range 5).sup' ⟨0, by simp⟩ f)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM : ∀ k ≤ 4, ∀ h ∈ Set.Icc (-8 : ℝ) 8, ‖iteratedDeriv k bump h‖ ≤ M := by
    intro k hk h hh
    exact (hf k h hh).trans
      ((Finset.le_sup' f (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _))
  refine ⟨16 * M * (2 * Real.pi) ^ 4, by positivity, ?_⟩
  intro i _ t h hh n hn
  rw [basis_eq_const_mul, iteratedDeriv_const_mul_field, norm_mul, norm_crossCuspExp, one_mul]
  have hE : ContDiff ℝ ∞ (fun x : ℝ => crossCuspExp (t * x)) := by
    unfold crossCuspExp
    apply ContDiff.cexp
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))
  rw [iteratedDeriv_fun_mul (bump_smooth.of_le (by simp)).contDiffAt
    (hE.of_le (by simp)).contDiffAt]
  calc
    ‖∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * iteratedDeriv k bump h *
          iteratedDeriv (n - k) (fun x : ℝ => crossCuspExp (t * x)) h‖
      ≤ ∑ k ∈ Finset.range (n + 1),
          ‖(n.choose k : ℂ) * iteratedDeriv k bump h *
            iteratedDeriv (n - k) (fun x : ℝ => crossCuspExp (t * x)) h‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (M * ((2 * Real.pi) ^ 4 * (1 + |t|) ^ 4)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact mul_le_mul (hM k (by omega) h hh)
          (norm_iteratedDeriv_crossCuspExp_le t (by omega) h)
          (norm_nonneg _) hMpos.le
    _ = ((∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) * M * (2 * Real.pi) ^ 4) *
          (1 + |t|) ^ 4 := by
        rw [← Finset.sum_mul]
        ring
    _ = ((2 : ℝ) ^ n * M * (2 * Real.pi) ^ 4) * (1 + |t|) ^ 4 := by
        have hbin : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) = (2 : ℝ) ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [hbin]
    _ ≤ (16 * M * (2 * Real.pi) ^ 4) * (1 + |t|) ^ 4 := by
        have hpow : (2 : ℝ) ^ n ≤ 16 := by
          calc (2 : ℝ) ^ n ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hn
            _ = 16 := by norm_num
        gcongr

end BB.Profile
end

end

/- ProfileGeo -/
section

/-! Fourier decomposition in the logarithm of the geometric argument. -/
open Finset Filter MeasureTheory
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open BB.Spectrum
open scoped FourierTransform

noncomputable section
namespace BB.Profile

def scaled (D : ℝ) (i : ℤ) := D * Real.exp i

variable {D R : ℝ} {f : ℝ → ℂ} {r s : ℕ} {i : ℤ}

private theorem shift_identity (hd : 0 < D) (i : ℤ) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    logTest (scaled D i) (basis i t) x =
      basis i 0 (Real.log (x/D)-i) * crossCuspExp (t * Real.log (x/D)) := by
  rw [logTest, ite_eq_left hx, scaled, ← div_div,
    Real.log_div (div_pos hx hd).ne' (Real.exp_pos _).ne', Real.log_exp]
  simp [basis,crossCuspExp]

private theorem test_integrable (hd : 0 < D) (hi : Integrable (𝓕 f)) (i : ℤ) (x : ℝ) :
    Integrable (fun t : ℝ => 𝓕 f t * logTest (scaled D i) (basis i t) x) := by
  by_cases hx : 0 < x
  · simp_rw [shift_identity hd i _ hx]
    refine hi.mul_bdd (c:=‖basis i 0 (Real.log (x/D)-i)‖)
      (by apply Continuous.aestronglyMeasurable; unfold crossCuspExp; fun_prop) ?_
    exact Eventually.of_forall fun t => by
      rw [norm_mul]
      simp [crossCuspExp, Complex.norm_exp]
  · simp [logTest,hx]

private theorem test_identity (hd : 0 < D) (hf : Regular f R)
    (hi : ∀ h : ℝ, (∫ t : ℝ, 𝓕 f t * crossCuspExp (t*h)) = f h)
    (hb : ∀ {h : ℝ}, h ∈ Set.Icc (-60:ℝ) 60 →
      (∑ i ∈ shifts, basis i 0 (h-i)) = crossCuspExp (0*h))
    (x : ℝ) :
    logTest D f x = ∑ i ∈ shifts, ∫ t : ℝ, 𝓕 f t * logTest (scaled D i) (basis i t) x := by
  by_cases hx : 0 < x
  · rw [logTest,ite_eq_left hx]
    have ht (i : ℤ) :
        (∫ t : ℝ, 𝓕 f t * logTest (scaled D i) (basis i t) x) =
          basis i 0 (Real.log (x/D)-i) * f (Real.log (x/D)) := by
      simp_rw [shift_identity hd i _ hx, mul_left_comm (𝓕 f _) (basis i 0 _)]
      rw [integral_const_mul, hi]
    simp_rw [ht]
    rw [← sum_mul]
    by_cases ho : f (Real.log (x/D)) = 0
    · rw [ho,mul_zero]
    · rw [hb (hf.supp ho)]
      simp [crossCuspExp]
  · simp [logTest,hx]

private theorem log_cut (hd : 0 < D) (hs : Function.support f ⊆ Set.Icc (-60:ℝ) 60)
    {x : ℝ} (hx : x < Real.exp (-70)*D) : logTest D f x = 0 := by
  unfold logTest
  split
  · rename_i h
    by_contra he
    have hh := (Real.log_lt_iff_lt_exp (div_pos h hd)).2 ((div_lt_iff₀ hd).2 hx)
    linarith [(hs he).1]
  · rfl

private theorem basis_cut (hd : 0 < D) (hi : i ∈ shifts)
    (hb : ∀ t : ℝ, Function.support (basis i t) ⊆ Set.Icc (-8:ℝ) 8)
    (t : ℝ) {x : ℝ} (hx : x < Real.exp (-70)*D) :
    logTest (scaled D i) (basis i t) x = 0 := by
  have h₀ : (-60:ℝ) ≤ i := by
    exact_mod_cast (mem_Icc.mp hi).1
  have he : Real.exp (-70) * D ≤ Real.exp (-8) * scaled D i := by
    rw [scaled,mul_left_comm,← Real.exp_add,mul_comm D]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hd.le
  have hp : 0 < scaled D i := by unfold scaled; positivity
  unfold logTest
  split
  · rename_i h
    by_contra hne
    exact (not_lt_of_ge ((hb t hne).1)) ((Real.log_lt_iff_lt_exp (div_pos h hp)).2
      ((div_lt_iff₀ hp).2 (hx.trans_le he)))
  · rfl

theorem geom_short {Φ : ℝ → ℂ} {m n N : ℕ} {δ : ℝ} (ε : ℤ)
    (h : ∀ c ∉ range N, argument r s c m n < δ) (hv : ∀ x < δ, Φ x = 0) :
    geom r s ε Φ m n = ∑ c ∈ range N,
      Φ (argument r s c m n) * geomTerm r s c ε (fun _ => 1) m n := by
  unfold geom
  have he : ∀ c ∉ range N, geomTerm r s c ε Φ m n = 0 := fun c hc => by
    rw [geomTerm_split,hv _ (h c hc), zero_mul]
  rw [tsum_eq_sum he]
  exact sum_congr rfl fun c _ => geomTerm_split r s c ε Φ m n

theorem geom_test_integrable (hr : 0 < r) (hs : 0 < s) (hd : 0 < D) (hi : i ∈ shifts)
    (hI : Integrable (𝓕 f))
    (hb : ∀ t : ℝ, Function.support (basis i t) ⊆ Set.Icc (-8:ℝ) 8)
    (ε : ℤ) (m n : ℕ) :
    Integrable (fun t : ℝ => 𝓕 f t * geom r s ε (logTest (scaled D i) (basis i t)) m n) := by
  obtain ⟨N,hN⟩ := available_moduli hr hs
    (by positivity : 0 < Real.exp (-70)*D) m n
  simp_rw [fun t => geom_short ε hN (fun _ hx => basis_cut hd hi hb t hx), mul_sum,← mul_assoc]
  exact integrable_finsetSum _ (fun c _ => (test_integrable hd hI i _).mul_const _)

theorem geom_expansion (hr : 0 < r) (hs : 0 < s) (hd : 0 < D) (hf : Regular f R)
    (hI : Integrable (𝓕 f))
    (hi : ∀ h : ℝ, (∫ t : ℝ, 𝓕 f t * crossCuspExp (t*h)) = f h)
    (hb : ∀ {h : ℝ}, h ∈ Set.Icc (-60:ℝ) 60 →
      (∑ i ∈ shifts, basis i 0 (h-i)) = crossCuspExp (0*h))
    (ht : ∀ (i : ℤ) (t : ℝ), Function.support (basis i t) ⊆ Set.Icc (-8:ℝ) 8)
    (ε : ℤ) (m n : ℕ) :
    geom r s ε (logTest D f) m n =
      ∑ i ∈ shifts, ∫ t : ℝ, 𝓕 f t * geom r s ε (logTest (scaled D i) (basis i t)) m n := by
  obtain ⟨N,hN⟩ := available_moduli hr hs
    (by positivity : 0 < Real.exp (-70)*D) m n
  rw [geom_short ε hN (fun _ hx => log_cut hd hf.supp hx)]
  simp_rw [test_identity hd hf hi hb, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hmi => ?_
  simp_rw [fun t => geom_short ε hN (fun _ hx => basis_cut hd hmi (ht i) t hx), mul_sum,← mul_assoc]
  rw [integral_finsetSum _ (fun c _ => (test_integrable hd hI i _).mul_const _)]
  simp_rw [integral_mul_const]

end BB.Profile
end

end

/- ProfilePacket -/
section

/-! Applying the geometric bound after modulation in one log coordinate. -/
open Finset Filter MeasureTheory
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open BB.Spectrum
open scoped FourierTransform

noncomputable section
namespace BB.Profile

def decay (t : ℝ) : ℝ := ((1+|t|)^2)⁻¹

theorem decay_integrable : Integrable decay := by
  have hw := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
  refine hw.congr (Eventually.of_forall fun t => ?_)
  simp only [decay,Real.rpow_neg (show 0 ≤ 1+|t| by positivity),Real.rpow_ofNat,
    Real.norm_eq_abs]

def packet (r s L : ℕ) (ε : ℤ) (D : ℝ) (S T : Finset ℕ)
    (F : ℕ → ℕ → ℝ → ℂ) (b : ℕ → ℂ) (i : ℤ) (t : ℝ) : ℂ :=
  ∑ m ∈ S, ∑ n ∈ T, b m * (𝓕 (F m n) t *
    geom r s ε (logTest (scaled D i) (basis i t)) m (L*n))

def charge (H : ℕ) (δ R D M N P B Y : ℝ) : ℝ :=
  R * max 1 D⁻¹ * (H:ℝ)^(1/4+δ:ℝ) * Real.sqrt (M*N/P) *
    (B + Real.sqrt (N/P) * Real.sqrt Y)

variable {H r s L : ℕ} {D δ R M N B Y C A P : ℝ} {ε i : ℤ} {S T : Finset ℕ}
  {F : ℕ → ℕ → ℝ → ℂ} {b : ℕ → ℂ}

private theorem exp_bound (hi : i ∈ shifts) :
    (Real.exp (60:ℝ))⁻¹ ≤ Real.exp i ∧ Real.exp i ≤ Real.exp (60:ℝ) := by
  have hm := mem_Icc.mp hi
  rw [← Real.exp_neg,Real.exp_le_exp,Real.exp_le_exp]
  exact ⟨by exact_mod_cast hm.1,by exact_mod_cast hm.2⟩

theorem scale_band (hi : i ∈ shifts) (hH : Real.exp 60 ≤ (H:ℝ))
    (hz : Real.exp 60 ≤ (H:ℝ)^(δ/80))
    (hl : (H:ℝ)^(-(9:ℝ)) ≤ D) (hu : D ≤ (H:ℝ)^(δ/80:ℝ)) :
    (H:ℝ)^(-(10:ℝ)) ≤ scaled D i ∧ scaled D i ≤ (H:ℝ)^(δ/2/20:ℝ) := by
  have hp : 0 < (H:ℝ) := (Real.exp_pos _).trans_le hH
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hi₁,hi₂⟩ := exp_bound hi
  unfold scaled
  constructor
  · calc
      _ = (H:ℝ)^(-(9:ℝ)) * (H:ℝ)⁻¹ := by
        rw [show -(10:ℝ) = -9+ -1 by norm_num, Real.rpow_add hp,Real.rpow_neg_one]
      _ ≤ _ := mul_le_mul hl ((inv_anti₀ (Real.exp_pos _) hH).trans hi₁) (by positivity) hd.le
  · refine (mul_le_mul hu (hi₂.trans hz) (Real.exp_pos _).le (by positivity)).trans_eq ?_
    rw [←Real.rpow_add hp,show δ/80+δ/80 = δ/2/20 by ring]

private theorem inv_bound (hi : i ∈ shifts) (hd : 0 < D) :
    max 1 (scaled D i)⁻¹ ≤ Real.exp 60 * max 1 D⁻¹ := by
  have hu : 1 ≤ Real.exp 60 := Real.one_le_exp (by norm_num)
  refine max_le (one_le_mul_of_one_le_of_one_le hu (le_max_left ..)) ?_
  rw [scaled, mul_inv_rev]
  refine mul_le_mul ?_ (le_max_right ..) (by positivity) (by positivity)
  rw [←Real.exp_neg, Real.exp_le_exp]
  have he : (-60:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
  linarith

private theorem scaled_coeff (hA : 0 ≤ A) :
    Real.sqrt (coeffSq S (fun m => b m * (A:ℂ))) = Real.sqrt (coeffSq S b) * A := by
  simp only [coeffSq,norm_mul,Complex.norm_real,Real.norm_of_nonneg hA,mul_pow,←sum_mul]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hA]

private theorem charge_bound (hH : 0 < (H:ℝ)) (hi : i ∈ shifts) (hd : 0 < D)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hc : 0 < C) (ha : 0 < A) (t : ℝ) :
    let π₀ := R * (C/(1+|t|)^6)
    A * (1+|t|)^4 * max 1 (scaled D i)⁻¹ * (H:ℝ)^(1/4+δ/2:ℝ) *
      Real.sqrt (M*N/P) * (B * π₀ + Real.sqrt (N/P) * (Real.sqrt Y * π₀)) ≤
      A * C * Real.exp 60 * charge H (δ/2) R D M N P B Y * decay t := by
  dsimp only
  calc
    _ ≤ A * (1+|t|)^4 * (Real.exp 60 * max 1 D⁻¹) * (H:ℝ)^(1/4+δ/2:ℝ) *
        Real.sqrt (M*N/P) * (B * (R * (C/(1+|t|)^6)) +
          Real.sqrt (N/P) * (Real.sqrt Y * (R * (C/(1+|t|)^6)))) := by
      have hu := inv_bound hi hd
      gcongr
    _ = _ := by
      unfold charge decay
      have h₁ : 0 < 1+|t| := by positivity
      field_simp

theorem packet_bound (hc : 0 < C) (ha : 0 < A)
    (hf : ∀ m ∈ S, ∀ n ∈ T, ∀ t : ℝ, ‖𝓕 (F m n) t‖ ≤ R * (C/(1+|t|)^6))
    (h : DoubleAt H (δ/2)) (hH : Real.exp 60 ≤ (H:ℝ))
    (hz : Real.exp 60 ≤ (H:ℝ)^(δ/80))
    (hr : Odd r) (hs : Odd s) (hrs : r.Coprime s)
    (hL : 0 < L) (hLH : L ≤ H) (hp : ((r*s:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ))
    (hg : L.Coprime (r*s)) (he : |ε| = 1)
    (hd : (H:ℝ)^(-(9:ℝ)) ≤ D) (hu : D ≤ (H:ℝ)^(δ/80:ℝ))
    (hm : M ≤ (H:ℝ)^10) (hn : N ≤ (H:ℝ)^10)
    (hS : freqBox S M) (hT : freqBox T N) (hR : 0 ≤ R)
    (hB : 0 ≤ B) (hb : ∀ m ∈ S, ‖b m‖ ≤ B) (hi : i ∈ shifts)
    (t : ℝ) (hc' : ∀ x ∈ Set.Icc (-8:ℝ) 8, ∀ n : ℕ, n ≤ 4 →
      ‖iteratedDeriv n (basis i t) x‖ ≤ A*(1+|t|)^4) :
    ‖packet r s L ε D S T F b i t‖ ≤
      A * C * Real.exp 60 * charge H (δ/2) R D M N ((r*s:ℕ):ℝ) B (coeffSq S b) * decay t := by
  have hh : 0 < (H:ℝ) := (Real.exp_pos _).trans_le hH
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hsc := scale_band hi hH hz hd hu
  let θ := R * (C/(1+|t|)^6)
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hf₀ (m : ℕ) (hm' : m ∈ S) (n : ℕ) (hn' : n ∈ T) :
      ‖b m * 𝓕 (F m n) t‖ ≤ ‖b m * (θ:ℂ)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ]
    exact mul_le_mul_of_nonneg_left (hf m hm' n hn' t) (norm_nonneg _)
  have hb₀ (m : ℕ) (hm' : m ∈ S) : ‖b m * (θ:ℂ)‖ ≤ B * θ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ]
    exact mul_le_mul_of_nonneg_right (hb m hm') hθ
  have hgeo := h r s L hr hs hrs hL hLH hp hg ε he (scaled D i) M N hsc.1 hsc.2 hm hn
    S T hS hT (basis i t) (A*(1+|t|)^4) (basis_smooth i t) (basis_supp i t) (by positivity)
    hc' _ _ _ (mul_nonneg hB hθ) hf₀ hb₀
  rw [scaled_coeff hθ] at hgeo
  unfold packet
  simp_rw [← mul_assoc]
  exact hgeo.trans (charge_bound hh hi hD hR hB hc ha t)

end BB.Profile
end

end

/- ProfileFourier -/
section

/-! L¹ envelope of the real Fourier transform from six derivatives
and inverse integral against `crossCuspExp`. -/

open Finset MeasureTheory Goldbach.Dyadic2k.HighModulus
open scoped ContDiff FourierTransform
noncomputable section
namespace BB.Profile

private theorem supp_iteratedDeriv {f : ℝ → ℂ} {R : ℝ} (hf : Regular f R) (n : ℕ) :
    Function.support (iteratedDeriv n f) ⊆ Set.Icc (-60:ℝ) 60 := by
  induction n with
  | zero => simpa using hf.supp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact support_deriv_subset.trans (closure_minimal ih isClosed_Icc)

private theorem integrable_iteratedDeriv {f : ℝ → ℂ} {R : ℝ} (hf : Regular f R) (n : ℕ) :
    Integrable (iteratedDeriv n f) :=
  (hf.smooth.continuous_iteratedDeriv n (by simp)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (supp_iteratedDeriv hf n))

private theorem integral_norm_iteratedDeriv_le {f : ℝ → ℂ} {R : ℝ} (hf : Regular f R)
    {n : ℕ} (hn : n ≤ 6) :
    (∫ v : ℝ, ‖iteratedDeriv n f v‖) ≤ 120 * R := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by
    have h0 : iteratedDeriv n f v = 0 := by
      by_contra h
      exact hv (supp_iteratedDeriv hf n h)
    simp [h0]]
  refine (setIntegral_mono_on (integrable_iteratedDeriv hf n).norm.integrableOn
    (integrableOn_const (hs := by simp [Real.volume_Icc])) measurableSet_Icc
    fun v _ => hf.bound v n hn).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul]
  simp only [Measure.real, Real.volume_Icc]
  norm_num

theorem fourier_bound : ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → ℂ} {R : ℝ}, Regular f R →
    ∀ t : ℝ, ‖𝓕 f t‖ ≤ R * (C/(1+|t|)^6) := by
  refine ⟨64 * (120 * (1 + ((2 * Real.pi) ^ 6)⁻¹)), by positivity, ?_⟩
  intro f R hf t
  have h1 := Real.one_add_pow_mul_norm_fourier_le (n := 6) (hf.smooth.of_le (by simp))
    (fun k _ => integrable_iteratedDeriv hf k) t
  have h0 : (∫ v : ℝ, ‖f v‖) ≤ 120 * R := by
    simpa using integral_norm_iteratedDeriv_le hf (Nat.zero_le 6)
  have h6 : (∫ v : ℝ, ‖iteratedDeriv 6 f v‖) ≤ 120 * R :=
    integral_norm_iteratedDeriv_le hf le_rfl
  have h2 : (1 + |t| ^ 6) * ‖𝓕 f t‖ ≤ R * (120 * (1 + ((2 * Real.pi) ^ 6)⁻¹)) := by
    calc (1 + |t| ^ 6) * ‖𝓕 f t‖
      _ ≤ (∫ v, ‖f v‖) + ((2 * Real.pi) ^ 6)⁻¹ * ∫ v, ‖iteratedDeriv 6 f v‖ := h1
      _ ≤ 120 * R + ((2 * Real.pi) ^ 6)⁻¹ * (120 * R) := by gcongr
      _ = R * (120 * (1 + ((2 * Real.pi) ^ 6)⁻¹)) := by ring
  have hpow : (1 + |t|) ^ 6 ≤ 64 * (1 + |t| ^ 6) := by
    rcases le_total |t| 1 with ht | ht
    · have hle : (1 + |t|) ^ 6 ≤ (1 + 1 : ℝ) ^ 6 := by gcongr
      have hnn : 0 ≤ |t| ^ 6 := by positivity
      linarith
    · have hle : (1 + |t|) ^ 6 ≤ (|t| + |t|) ^ 6 := by gcongr
      have heq : (|t| + |t|) ^ 6 = 64 * |t| ^ 6 := by ring
      linarith
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc ‖𝓕 f t‖ * (1 + |t|) ^ 6
    _ = (1 + |t|) ^ 6 * ‖𝓕 f t‖ := mul_comm _ _
    _ ≤ (64 * (1 + |t| ^ 6)) * ‖𝓕 f t‖ := by gcongr
    _ = 64 * ((1 + |t| ^ 6) * ‖𝓕 f t‖) := by ring
    _ ≤ 64 * (R * (120 * (1 + ((2 * Real.pi) ^ 6)⁻¹))) := by gcongr
    _ = R * (64 * (120 * (1 + ((2 * Real.pi) ^ 6)⁻¹))) := by ring

theorem Regular.integrable {f : ℝ → ℂ} {R : ℝ} (hf : Regular f R) :
    Integrable (𝓕 f) := by
  obtain ⟨C, hC, hfb⟩ := fourier_bound
  have hf0 : Integrable f := by simpa using integrable_iteratedDeriv hf 0
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf0
  refine (integrable_inv_one_add_sq.const_mul (R * C)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  refine (hfb hf t).trans ?_
  rw [← mul_div_assoc, div_eq_mul_inv]
  have hR := hf.nn
  have hle : 1 + t ^ 2 ≤ (1 + |t|) ^ 6 := by
    calc 1 + t ^ 2
      _ ≤ (1 + |t|) ^ 2 := by
        have : 0 ≤ |t| := abs_nonneg t
        nlinarith [sq_abs t]
      _ ≤ (1 + |t|) ^ 6 :=
        pow_le_pow_right₀ (by linarith [abs_nonneg t] : 1 ≤ 1 + |t|) (by decide : 2 ≤ 6)
  gcongr

theorem Regular.inversion {f : ℝ → ℂ} {R : ℝ} (hf : Regular f R) (h : ℝ) :
    (∫ t : ℝ, 𝓕 f t * crossCuspExp (t*h)) = f h := by
  have hf0 : Integrable f := by simpa using integrable_iteratedDeriv hf 0
  have hinv : 𝓕⁻ (𝓕 f) h = f h :=
    hf0.fourierInv_fourier_eq hf.integrable hf.smooth.continuous.continuousAt
  rw [← hinv, Real.fourierInv_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  unfold crossCuspExp
  rw [smul_eq_mul, mul_comm]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

end BB.Profile
end

end

/- ProfileArray -/
section

/-! Spectral estimate for a different smooth test at every pair of frequencies. -/
open Finset Filter MeasureTheory
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open BB.Spectrum
open scoped FourierTransform

noncomputable section
namespace BB.Profile

variable {H r s L : ℕ} {D δ R M N B Y C A P : ℝ} {ε i : ℤ} {S T : Finset ℕ}
  {F : ℕ → ℕ → ℝ → ℂ} {b : ℕ → ℂ}

private theorem packet_eq (hr : 0 < r) (hs : 0 < s) (hd : 0 < D)
    (hF : ∀ m ∈ S, ∀ n ∈ T, Regular (F m n) R) (b : ℕ → ℂ) (ε : ℤ) (L : ℕ) :
    (∑ m ∈ S, ∑ n ∈ T, b m * geom r s ε (logTest D (F m n)) m (L*n)) =
      ∑ i ∈ shifts, ∫ t : ℝ, packet r s L ε D S T F b i t := by
  have hx (i : ℤ) (hi : i ∈ shifts) (m : ℕ) (hm : m ∈ S) (n : ℕ) (hn : n ∈ T) :
      Integrable (fun t : ℝ => b m * (𝓕 (F m n) t *
        geom r s ε (logTest (scaled D i) (basis i t)) m (L*n))) :=
    (geom_test_integrable hr hs hd hi (hF m hm n hn).integrable (basis_supp i) ε m (L*n)).const_mul _
  symm
  calc
    _ = ∑ i ∈ shifts, ∑ m ∈ S, ∑ n ∈ T, b m * ∫ t : ℝ,
        𝓕 (F m n) t * geom r s ε (logTest (scaled D i) (basis i t)) m (L*n) := by
      refine sum_congr rfl fun i hi => ?_
      unfold packet
      rw [integral_finsetSum _ (fun m hm => integrable_finsetSum _ (hx i hi m hm))]
      exact sum_congr rfl fun m hm => by
        rw [integral_finsetSum _ (hx i hi m hm)]
        simp_rw [integral_const_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun m hm => ?_
      rw [sum_comm]
      refine sum_congr rfl fun n hn => ?_
      have h := hF m hm n hn
      rw [← mul_sum, geom_expansion hr hs hd h h.integrable h.inversion
        (basis_sum 0) basis_supp ε m (L*n)]

private def scaleCharge (A C : ℝ) :=
  (shifts.card : ℝ) * (A * C * Real.exp 60 * ∫ t : ℝ, decay t)

private theorem sum_bound {f : ℤ → ℝ → ℂ}
    (h : ∀ i ∈ shifts, ∀ t, ‖f i t‖ ≤ A * C * Real.exp 60 * Y * decay t) :
    ‖∑ i ∈ shifts, ∫ t, f i t‖ ≤ scaleCharge A C * Y := by
  let Q := A * C * Real.exp 60 * Y
  calc
    _ ≤ ∑ _i ∈ shifts, ∫ t, Q * decay t := (norm_sum_le ..).trans <|
      sum_le_sum fun i hi => norm_integral_le_of_norm_le (decay_integrable.const_mul Q)
        (Eventually.of_forall (h i hi))
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,integral_const_mul]
      unfold scaleCharge Q
      ring

private theorem absorb (hH : 0 < (H:ℝ)) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (h : scaleCharge A C ≤ (H:ℝ)^(δ/2)) :
    scaleCharge A C * charge H (δ/2) R D M N P B Y ≤
      charge H δ R D M N P B Y := by
  have hq : 0 ≤ charge H (δ/2) R D M N P B Y := by unfold charge; positivity
  apply (mul_le_mul_of_nonneg_right h hq).trans_eq
  unfold charge
  rw [show (1/4+δ) = (δ/2)+(1/4+δ/2) by ring,Real.rpow_add hH (δ/2) (1/4+δ/2)]
  ring

theorem array_input (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ H : ℕ in atTop, ArrayAt H δ := by
  obtain ⟨A,hA,h₁⟩ := basis_bound
  obtain ⟨C,hC,h₂⟩ := fourier_bound
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := (tendsto_rpow_atTop (show (0:ℝ) < δ/80 by positivity)).comp ht
  have hk := (tendsto_rpow_atTop (show (0:ℝ) < δ/2 by positivity)).comp ht
  filter_upwards [double_input (δ/2) (by positivity), ht.eventually_ge_atTop (Real.exp 60),
    hl.eventually_ge_atTop (Real.exp 60), hk.eventually_ge_atTop (scaleCharge A C)]
    with H h hH hz hcost
  intro r s L hr hs hrs hL hLH hp hg ε he D M N hd hu hm hn S T hS hT F R hR hF b B hB hb
  have hh : 0 < (H:ℝ) := (Real.exp_pos _).trans_le hH
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd
  rw [packet_eq hr.pos hs.pos hD hF b ε L]
  refine le_trans (sum_bound (A:=A) (C:=C)
    (Y:=charge H (δ/2) R D M N ((r*s:ℕ):ℝ) B (coeffSq S b)) ?_)
      (absorb hh hR hB hcost)
  intro i hi t
  exact packet_bound hC hA (fun m h₀ n h₀' => h₂ (hF m h₀ n h₀')) h hH hz
    hr hs hrs hL hLH hp hg he hd hu hm hn hS hT hR hB hb hi t (h₁ i hi t)

end BB.Profile
end

end
