import Mathlib
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.SelbergUnweighted

open GoldbachProgression GoldbachSmoothing Finset MeasureTheory
open scoped Interval

namespace LinnikK3Outside.SteppedVariance

noncomputable section

-- The sharp initial-sum estimate is adapted from the shard two probe.

set_option maxHeartbeats 1000000 in
theorem twistedPrefix (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ),
      2 ≤ X → ‖twistedVonMangoldt χ X - principalMainTerm χ X‖ ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
  classical
  obtain ⟨D, hD, hEstimate⟩ := Goldbach.uniform_smoothed_dirichlet_estimate hGRH
  refine ⟨D + 2, by linarith, ?_⟩
  intro q _ χ X hX
  let h := Real.sqrt (X : ℝ)
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  let A : ℂ := ∑' n, twistedCoefficient χ n * cutoff (X : ℝ) h n
  let M : ℂ := Goldbach.principalFlag χ * kernel (X : ℝ) h 1
  let S : ℂ := twistedVonMangoldt χ X
  let P : ℂ := principalMainTerm χ X
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hqR : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hh : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hArg : 2 * (X : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num)
      ((by linarith : (4 : ℝ) ≤ 2 * (X : ℝ)).trans hArg))
  have hLsq : L ≤ L ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
  have hXS : ‖S - A‖ ≤ h * L ^ 2 := by
    calc
      ‖S - A‖ = ‖A - S‖ := norm_sub_rev _ _
      _ ≤ h * Real.log (2 * (X : ℝ)) := norm_twisted_smoothing_error χ X hX
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left
        ((Real.log_le_log (by linarith) hArg).trans hLsq) hh.le
  have hAM : ‖A - M‖ ≤ D * h * L ^ 2 := hEstimate q χ X hX
  have hP : P = Goldbach.principalFlag χ * (X : ℂ) := by
    by_cases hχ : χ = 1 <;> simp [P, principalMainTerm, Goldbach.principalFlag, hχ]
  have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hKernel : kernel (X : ℝ) h 1 - (X : ℂ) = ((h / 2 : ℝ) : ℂ) := by
    simp only [kernel_at_one hh, Complex.ofReal_add, Complex.ofReal_natCast, add_sub_cancel_left]
  have hHalf : 0 ≤ h / 2 := div_nonneg hh.le (by norm_num)
  have hMP : ‖M - P‖ ≤ h * L ^ 2 := by
    change ‖Goldbach.principalFlag χ * kernel (X : ℝ) h 1 - P‖ ≤ _
    rw [hP, ← mul_sub, hKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hHalf]
    calc
      _ ≤ 1 * (h / 2) := mul_le_mul_of_nonneg_right hFlag hHalf
      _ ≤ h := by linarith
      _ = h * 1 := (mul_one _).symm
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left (hL.trans hLsq) hh.le
  change ‖S - P‖ ≤ (D + 2) * h * L ^ 2
  calc
    ‖S - P‖ ≤ ‖S - A‖ + ‖A - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖S - A‖ + (‖A - M‖ + ‖M - P‖) :=
      (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ h * L ^ 2 + (D * h * L ^ 2 + h * L ^ 2) :=
      (add_le_add hXS (add_le_add hAM hMP))
    _ = _ := by ring

def logScale (N : ℕ) : ℝ := 1 + Real.log (2 * (N : ℝ) ^ 2)

lemma logScale_le {N : ℕ} (hN : 0 < N) :
    logScale N ≤ 2 * (1 + Real.log (N : ℝ)) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  unfold logScale
  rw [Real.log_mul two_ne_zero (pow_ne_zero _ hp.ne'), Real.log_pow]
  norm_num
  linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

lemma one_le_logScale {N : ℕ} (hN : 0 < N) : 1 ≤ logScale N := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h' := Real.log_nonneg (show (1 : ℝ) ≤ 2 * (N : ℝ) ^ 2 by nlinarith)
  dsimp [logScale]
  linarith

lemma log_le_logScale {X N : ℕ} (hX : 0 < X) (hXN : X ≤ N) :
    Real.log (X : ℝ) ≤ logScale N := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hX.trans_le hXN
  have h' : (X : ℝ) ≤ N := by exact_mod_cast hXN
  have hh := Real.log_le_log (show (0 : ℝ) < X by exact_mod_cast hX)
    (show (X : ℝ) ≤ 2 * (N : ℝ) ^ 2 by nlinarith)
  dsimp [logScale]
  linarith

lemma count_dyadic_le {N : ℕ} (hN : 0 < N) :
    (Nat.log 2 N : ℝ) + 1 ≤ 2 * logScale N := by
  have hpow := Nat.pow_log_le_self 2 hN.ne'
  have hpowR : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hc := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))
  have hN1 := one_le_logScale hN
  have h := log_le_logScale hN le_rfl
  have h' : Real.log (N : ℝ) + 1 ≤ logScale N := by
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp only [logScale]
    linarith [Real.log_le_log (show (0 : ℝ) < N by positivity)
      (show (N : ℝ) ≤ 2 * (N : ℝ) ^ 2 by nlinarith)]
  nlinarith only [hlog, hc, h']

open scoped Classical in
def centered {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) : ℂ :=
  χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) - (if χ = 1 then 1 else 0)

def charWindow {d : ℕ} (χ : DirichletCharacter ℂ d) (N h s : ℕ) : ℂ :=
  ∑ n ∈ Ioc (s - h) (min s N), centered χ n

private lemma norm_prefix_bound {D : ℝ} (hD : 0 < D)
    (hprefix : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (x : ℕ), 2 ≤ x →
      ‖twistedVonMangoldt χ x - principalMainTerm χ x‖ ≤
        D * Real.sqrt (x : ℝ) * Real.log (2 * (d : ℝ) * (x : ℝ)) ^ 2)
    {N d x : ℕ} [NeZero d] (hx : x ≤ N) (hd : d ≤ N) (χ : DirichletCharacter ℂ d) :
    ‖∑ n ∈ Ioc 0 x, centered χ n‖ ≤ (D + 1) * Real.sqrt (x : ℝ) * logScale N ^ 2 := by
  classical
  have hN := (NeZero.pos d).trans_le hd
  obtain rfl | rfl | n := x
  · simp
  · have h := one_le_logScale hN
    have hh : (D + 1) * logScale N ^ 2 ≥ 1 := by
      have hs : 1 ≤ logScale N ^ 2 := by nlinarith
      nlinarith only [hD, hs, mul_nonneg hD.le (sq_nonneg (logScale N))]
    have hI : Ioc 0 1 = ({1} : Finset ℕ) := by ext n; simp only [mem_Ioc, mem_singleton]; omega
    rw [hI, sum_singleton]
    by_cases hc : χ = 1
    · simpa [centered, hc] using hh
    · simp [centered, hc]
      positivity
  · let x := n + 2
    change ‖∑ k ∈ Ioc 0 x, centered χ k‖ ≤ (D + 1) * Real.sqrt (x : ℝ) * logScale N ^ 2
    have hx' : 2 ≤ x := by dsimp [x]; omega
    have heq : (∑ k ∈ Ioc 0 x, centered χ k) =
        twistedVonMangoldt χ x - principalMainTerm χ x := by
      simp only [centered, sum_sub_distrib, twistedVonMangoldt, principalMainTerm]
      have hR : range (x + 1) = insert 0 (Ioc 0 x) := by
        ext k
        simp only [mem_range, mem_insert, mem_Ioc]
        omega
      rw [hR, sum_insert (by simp)]
      by_cases hc : χ = 1 <;> simp [hc, nsmul_eq_mul]
    rw [heq]
    have hlog : 0 ≤ Real.log (2 * (d : ℝ) * (x : ℝ)) := by
      apply Real.log_nonneg
      have hdR : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
      have hxR : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
      nlinarith only [mul_le_mul hdR hxR (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ d)]
    have hlog' : Real.log (2 * (d : ℝ) * (x : ℝ)) ≤ logScale N := by
      have hdR : (d : ℝ) ≤ N := by exact_mod_cast hd
      have hxR : (x : ℝ) ≤ N := by exact_mod_cast hx
      have hb : 2 * (d : ℝ) * (x : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
        nlinarith only [mul_le_mul hdR hxR (by positivity : (0 : ℝ) ≤ x) (by positivity : (0 : ℝ) ≤ N)]
      have ht := Real.log_le_log (show (0 : ℝ) < 2 * (d : ℝ) * (x : ℝ) by have := NeZero.pos d; positivity) hb
      dsimp [logScale]
      linarith
    exact (hprefix d χ x hx').trans <| mul_le_mul
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
      (pow_le_pow_left₀ hlog hlog' 2) (sq_nonneg _) (by positivity)

private lemma charWindow_point {A : ℝ} (hA : 0 ≤ A)
    {N d V h s : ℕ} (χ : DirichletCharacter ℂ d)
    (hp : ∀ x ≤ N, ‖∑ n ∈ Ioc 0 x, centered χ n‖ ≤ A * Real.sqrt (x : ℝ) * logScale N ^ 2)
    (hs : s < N + h) (hV : min s N ≤ V) :
    ‖charWindow χ N h s‖ ^ 2 ≤ 4 * A ^ 2 * (V : ℝ) * logScale N ^ 4 := by
  have hlo : s - h ≤ min s N := le_min (Nat.sub_le _ _) (by omega)
  have heq : charWindow χ N h s =
      (∑ n ∈ Ioc 0 (min s N), centered χ n) - (∑ n ∈ Ioc 0 (s - h), centered χ n) := by
    unfold charWindow
    have hh := sum_Ioc_consecutive (centered χ) (Nat.zero_le (s - h)) hlo
    exact eq_sub_of_add_eq (by rwa [add_comm])
  have hup : ∀ x : ℕ, x ≤ min s N →
      ‖∑ n ∈ Ioc 0 x, centered χ n‖ ≤ A * Real.sqrt (V : ℝ) * logScale N ^ 2 := by
    intro x hx
    exact (hp x (hx.trans (min_le_right _ _))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast hx.trans hV)) hA) (sq_nonneg _))
  have hb : ‖charWindow χ N h s‖ ≤ 2 * A * Real.sqrt (V : ℝ) * logScale N ^ 2 := by
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith only [hup _ le_rfl, hup _ hlo])
  have hb' := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ V)] at hb'
  nlinarith only [hb']

private def selbergWindow {d : ℕ} (χ : DirichletCharacter ℂ d) (X h : ℕ) (z : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 (4 * X), if z < (n : ℝ) ∧ (n : ℝ) ≤ z + (h : ℝ) then centered χ n else 0

private lemma selbergWindow_int {d : ℕ} (χ : DirichletCharacter ℂ d) (X h : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun z => ‖selbergWindow χ X h z‖ ^ 2) volume a b := by
  have hm : Measurable (selbergWindow χ X h) := by
    unfold selbergWindow
    exact Finset.measurable_sum _ fun n _ =>
      Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const)))
        measurable_const measurable_const
  refine (intervalIntegrable_const (c := (∑ n ∈ Icc 1 (4 * X), ‖centered χ n‖) ^ 2)).mono_fun'
    (hm.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans (sum_le_sum fun n _ => by split_ifs <;> simp)

private lemma selbergWindow_cell {d : ℕ} (χ : DirichletCharacter ℂ d) {N X h s : ℕ}
    (hhs : h ≤ s) (hsN : s ≤ N) (hsX : s ≤ 4 * X)
    {z : ℝ} (hz : z ∈ Set.Ico ((s : ℝ) - h) ((s : ℝ) - h + 1)) :
    selbergWindow χ X h z = charWindow χ N h s := by
  unfold selbergWindow charWindow
  rw [min_eq_left hsN, ← sum_filter]
  congr 1
  ext n
  have hcast : ((s - h : ℕ) : ℝ) = (s : ℝ) - h := Nat.cast_sub hhs
  have hlow : z < (n : ℝ) ↔ s - h < n := by
    constructor
    · intro hn
      have hr : ((s - h : ℕ) : ℝ) < n := by rw [hcast]; linarith [hz.1]
      exact_mod_cast hr
    · intro hn
      have hs : s - h + 1 ≤ n := by omega
      have hr : (s : ℝ) - h + 1 ≤ n := by
        rw [← hcast, ← Nat.cast_add_one]
        exact_mod_cast hs
      linarith [hz.2]
  have hhi : (n : ℝ) ≤ z + h ↔ n ≤ s := by
    constructor
    · intro hn
      have ht : (n : ℝ) < ((s + 1 : ℕ) : ℝ) := by push_cast; linarith [hz.2]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast ht)
    · intro hn
      have ht : (n : ℝ) ≤ s := by exact_mod_cast hn
      linarith [hz.1]
  simp only [mem_filter, mem_Icc, mem_Ioc, hlow, hhi]
  omega

private lemma discrete_block {C : ℝ} (hC : 0 < C) {N X h U d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (hXN : X ≤ N) (hXU : X ≤ U)
    (hUN : U ≤ N + 1) (hUX : U ≤ 2 * X) (hh : 0 < h) (hhX : 100 * h ≤ X)
    (hSel : (∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), ‖selbergWindow χ X h z‖ ^ 2) ≤
      C * (h : ℝ) * (X : ℝ) * Real.log (X : ℝ) ^ 2) :
    ∑ s ∈ Ico X U, ‖charWindow χ N h s‖ ^ 2 ≤
      C * (h : ℝ) * (N : ℝ) * logScale N ^ 2 := by
  have hXpos : 0 < X := by omega
  let a (s : ℕ) : ℝ := (s : ℝ) - h
  let f (z : ℝ) : ℝ := ‖selbergWindow χ X h z‖ ^ 2
  have hcell : ∀ s ∈ Ico X U, (∫ z in a s..a (s + 1), f z) = ‖charWindow χ N h s‖ ^ 2 := by
    intro s hs
    have ⟨h1, h2⟩ := mem_Ico.mp hs
    have ha : a s ≤ a (s + 1) := by dsimp [a]; push_cast; linarith
    rw [intervalIntegral.integral_of_le ha, ← integral_Ico_eq_integral_Ioc]
    rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ => ‖charWindow χ N h s‖ ^ 2) (fun z hz => ?_)]
    · rw [setIntegral_const, Measure.real_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr ha), smul_eq_mul]
      have he : a (s + 1) - a s = 1 := by dsimp [a]; push_cast; ring
      rw [he, one_mul]
    · change ‖selbergWindow χ X h z‖ ^ 2 = _
      apply congrArg (fun w : ℂ => ‖w‖ ^ 2)
      refine selbergWindow_cell χ (by omega) (by omega) (by omega) ?_
      simpa only [a, Nat.cast_add, Nat.cast_one, add_sub_right_comm] using hz
  calc
    _ = ∑ s ∈ Ico X U, ∫ z in a s..a (s + 1), f z := sum_congr rfl fun s hs => (hcell s hs).symm
    _ = ∫ z in a X..a U, f z :=
      intervalIntegral.sum_integral_adjacent_intervals_Ico hXU (fun _ _ => selbergWindow_int χ X h _ _)
    _ ≤ ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), f z := by
      have h1 : (X : ℝ) / 8 ≤ a X := by
        have ht : 100 * (h : ℝ) ≤ X := by exact_mod_cast hhX
        dsimp [a]
        linarith
      have h2 : a U ≤ 2 * (X : ℝ) := by
        have ht : (U : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hUX
        dsimp [a]
        linarith [Nat.cast_nonneg (α := ℝ) h]
      have ha : a X ≤ a U := by dsimp [a]; exact sub_le_sub_right (by exact_mod_cast hXU) _
      rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le
        (by linarith only [Nat.cast_nonneg (α := ℝ) X] : (X : ℝ) / 8 ≤ 2 * (X : ℝ))]
      exact setIntegral_mono_set (selbergWindow_int χ X h _ _).1
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ ht => ⟨h1.trans_lt ht.1, ht.2.trans h2⟩)
    _ ≤ _ := hSel.trans <| mul_le_mul
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hXN) (by positivity))
      (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hXpos)) (log_le_logScale hXpos hXN) 2)
      (sq_nonneg _) (by positivity)

private lemma localSelberg (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X d h : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d),
      1000 ≤ X → d ≤ X → 0 < h → 100 * h ≤ X →
      (∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), ‖selbergWindow χ X h z‖ ^ 2) ≤
        C * (h : ℝ) * (X : ℝ) * Real.log (X : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := selberg_imprimitive_unweighted_L2 hGRH
  refine ⟨C, hC, ?_⟩
  intro X d H _ χ hX hd hH hHX
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hHX' : (H : ℝ) ≤ (X : ℝ) / 100 := by
    have hh' : 100 * (H : ℝ) ≤ X := by exact_mod_cast hHX
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have he := h X d χ (H : ℝ) (H : ℝ) hX hd hH' hHX' (Nat.cast_nonneg _) le_rfl
  by_cases hc : χ = 1
  · simpa only [selbergWindow, centered, ite_eq_left hc] using he
  · simpa only [selbergWindow, centered, ite_eq_right hc] using he

set_option maxHeartbeats 800000 in
/-- A sharp, clipped moving window obeys a uniform per-character mean square. -/
theorem charWindow_mean_square (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N d h : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d),
      d ≤ h → h ≤ N →
      ∑ s ∈ range (N + h), ‖charWindow χ N h s‖ ^ 2 ≤
        C * (N : ℝ) * (h : ℝ) * logScale N ^ 5 := by
  classical
  obtain ⟨D, hD, hp⟩ := twistedPrefix hGRH
  obtain ⟨A, hA, hsel⟩ := localSelberg hGRH
  let F := 4 * (D + 1) ^ 2
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨1000001 * F + 2 * A, by positivity, ?_⟩
  intro N d h _ χ hdh hhN
  have hh : 0 < h := (NeZero.pos d).trans_le hdh
  have hN : 0 < N := hh.trans_le hhN
  let L := logScale N
  have hL : 1 ≤ L := one_le_logScale hN
  have hLR : 0 < L := by linarith
  let R := range (N + h)
  let E := R.filter (fun s => s < 1000 * h)
  let T := R.filter (fun s => N < s)
  let K := range (Nat.log 2 N + 1)
  let X (k : ℕ) := (1000 * h) * 2 ^ k
  let J (k : ℕ) := Ico (X k) (min (N + 1) (2 * X k))
  let V (s : ℕ) := ‖charWindow χ N h s‖ ^ 2
  have hpoint (s : ℕ) (hs : s ∈ R) (u : ℕ) (hu : min s N ≤ u) :
      V s ≤ F * (u : ℝ) * L ^ 4 :=
    charWindow_point (by linarith) χ (fun x hx => norm_prefix_bound hD hp hx (hdh.trans hhN) χ)
      (mem_range.mp hs) hu
  have hcover (s : ℕ) (hs : s ∈ R) :
      s ∈ E ∨ s ∈ T ∨ ∃ k ∈ K, s ∈ J k := by
    by_cases hE : s < 1000 * h
    · exact Or.inl (mem_filter.mpr ⟨hs, hE⟩)
    by_cases hT : N < s
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hs, hT⟩))
    let a := 1000 * h
    have ha : 0 < a := by dsimp [a]; positivity
    let k := Nat.log 2 (s / a)
    have hq : 0 < s / a := Nat.div_pos (le_of_not_gt hE) ha
    have hpow := Nat.pow_log_le_self 2 hq.ne'
    have hlox : X k ≤ s := (Nat.mul_le_mul_left a hpow).trans (Nat.mul_div_le _ _)
    have hqhi := Nat.lt_pow_succ_log_self (b := 2) (by decide) (s / a)
    have hhix := (Nat.div_lt_iff_lt_mul ha).mp hqhi
    rw [pow_succ] at hhix
    have hsX : s < 2 * X k := by
      convert hhix using 1
      dsimp only [X, a, k]
      ring
    have hkN : k ≤ Nat.log 2 N := by
      apply Nat.le_log_of_pow_le (by decide)
      exact hpow.trans ((Nat.div_le_self _ _).trans (le_of_not_gt hT))
    exact Or.inr (Or.inr ⟨k, mem_range.mpr (Nat.lt_succ_of_le hkN),
      mem_Ico.mpr ⟨hlox, lt_min (Nat.lt_succ_of_le (le_of_not_gt hT)) hsX⟩⟩)
  have hE : ∑ s ∈ E, V s ≤ (1000000 * F) * (N : ℝ) * (h : ℝ) * L ^ 4 := by
    have hEc : E.card ≤ 1000 * h := by
      have hsub : E ⊆ range (1000 * h) := fun s hs => mem_range.mpr (mem_filter.mp hs).2
      exact (card_le_card hsub).trans_eq (card_range _)
    have hcard : (E.card : ℝ) ≤ 1000 * (h : ℝ) := by exact_mod_cast hEc
    have hhr : (h : ℝ) ≤ N := by exact_mod_cast hhN
    calc
      _ ≤ ∑ _s ∈ E, F * (1000 * (h : ℝ)) * L ^ 4 := by
        refine sum_le_sum fun s hs => ?_
        have hf := mem_filter.mp hs
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using
          hpoint s hf.1 (1000 * h) ((min_le_left _ _).trans hf.2.le)
      _ ≤ (1000 * (h : ℝ)) * (F * (1000 * (h : ℝ)) * L ^ 4) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ _ := by
        have hmul := mul_le_mul_of_nonneg_right hhr
          (show 0 ≤ (1000000 * F) * (h : ℝ) * L ^ 4 by positivity)
        nlinarith only [hmul]
  have hT : ∑ s ∈ T, V s ≤ F * (N : ℝ) * (h : ℝ) * L ^ 4 := by
    have hTc : T.card ≤ h := by
      have hsub : T ⊆ Ico N (N + h) := by
        intro s hs
        have he := mem_filter.mp hs
        exact mem_Ico.mpr ⟨he.2.le, mem_range.mp he.1⟩
      simpa using card_le_card hsub
    calc
      _ ≤ ∑ _s ∈ T, F * (N : ℝ) * L ^ 4 :=
        sum_le_sum fun s hs => hpoint s (mem_filter.mp hs).1 N (min_le_right _ _)
      _ ≤ (h : ℝ) * (F * (N : ℝ) * L ^ 4) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hTc) (by positivity)
      _ = _ := by ring
  have hJ (k : ℕ) : ∑ s ∈ J k, V s ≤ A * (h : ℝ) * (N : ℝ) * L ^ 2 := by
    by_cases hx : X k ≤ N
    · have hk0 : (1000 * h) ≤ X k := by
        dsimp [X]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      have hhX : 100 * h ≤ X k := by omega
      have hx1000 : 1000 ≤ X k := (Nat.le_mul_of_pos_right 1000 hh).trans hk0
      have hdX : d ≤ X k := hdh.trans ((Nat.le_mul_of_pos_left h (by decide : 0 < 1000)).trans hk0)
      have hsel'' := hsel (X k) d h χ hx1000 hdX hh hhX
      have hu : X k ≤ min (N + 1) (2 * X k) :=
        le_min (hx.trans (Nat.le_succ _)) (Nat.le_mul_of_pos_left _ (by decide))
      exact discrete_block hA χ hx hu (min_le_left _ _) (min_le_right _ _) hh hhX hsel''
    · have hem : J k = ∅ := by
        apply Ico_eq_empty_of_le
        exact (min_le_left _ _).trans (by omega)
      rw [hem, sum_empty]
      positivity
  have hsum : ∑ s ∈ R, V s ≤ (∑ s ∈ E, V s) + (∑ s ∈ T, V s) +
      ∑ k ∈ K, ∑ s ∈ J k, V s := by
    have ht : ∀ s ∈ R, V s ≤ (if s ∈ E then V s else 0) + (if s ∈ T then V s else 0) +
        ∑ k ∈ K, if s ∈ J k then V s else 0 := by
      intro s hs
      have he : 0 ≤ if s ∈ E then V s else 0 := by split_ifs <;> positivity
      have hl : 0 ≤ if s ∈ T then V s else 0 := by split_ifs <;> positivity
      have hj : ∀ k ∈ K, 0 ≤ if s ∈ J k then V s else 0 := by intro k _; split_ifs <;> positivity
      rcases hcover s hs with hm | hm | ⟨k, hk, hm⟩
      · rw [ite_eq_left hm]
        linarith only [hl, sum_nonneg hj]
      · rw [ite_eq_left hm]
        linarith only [he, sum_nonneg hj]
      · have hsingle := single_le_sum (f := fun k => if s ∈ J k then V s else 0) hj hk
        rw [ite_eq_left hm] at hsingle
        linarith only [he, hl, hsingle]
    refine (sum_le_sum ht).trans ?_
    simp only [sum_add_distrib]
    rw [sum_comm (s := R) (t := K)]
    simp only [← sum_filter]
    have hf (U : Finset ℕ) : R.filter (fun s => s ∈ U) ⊆ U := fun s hs => (mem_filter.mp hs).2
    exact add_le_add
      (add_le_add (sum_le_sum_of_subset_of_nonneg (hf E) (fun _ _ _ => sq_nonneg _))
        (sum_le_sum_of_subset_of_nonneg (hf T) (fun _ _ _ => sq_nonneg _)))
      (sum_le_sum fun k _ => sum_le_sum_of_subset_of_nonneg (hf (J k)) (fun _ _ _ => sq_nonneg _))
  have hK : (K.card : ℝ) ≤ 2 * L := by
    simpa only [K, card_range, Nat.cast_add, Nat.cast_one] using count_dyadic_le hN
  have hmain : ∑ k ∈ K, ∑ s ∈ J k, V s ≤ 2 * A * (N : ℝ) * (h : ℝ) * L ^ 5 := by
    have hsq : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL (by decide)
    calc
      _ ≤ ∑ _k ∈ K, A * (h : ℝ) * (N : ℝ) * L ^ 2 := sum_le_sum fun k _ => hJ k
      _ ≤ (2 * L) * (A * (h : ℝ) * (N : ℝ) * L ^ 2) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ _ := by
        have hh' := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (2 * L) * (A * (h : ℝ) * (N : ℝ)) by positivity)
        nlinarith only [hh']
  have hLp : L ^ 4 ≤ L ^ 5 := pow_le_pow_right₀ hL (by decide)
  have h0 := mul_le_mul_of_nonneg_left hLp
    (show 0 ≤ 1000001 * F * (N : ℝ) * (h : ℝ) by positivity)
  nlinarith only [hsum, hE, hT, hmain, h0]

end

end LinnikK3Outside.SteppedVariance
