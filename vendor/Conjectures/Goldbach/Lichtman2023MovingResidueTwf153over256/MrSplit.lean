import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSplitPhase

/-!
A finite smooth resolution of the shifted physical window. Each adjacent
pair of indices is a positive and a negative slice at the same scale.
-/

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter MeasureTheory
open scoped ContDiff SchwartzMap FourierTransform
namespace MR

private def stepSize (i : ℕ) := 16 / (2:ℝ)^i
private def direction (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1
private def firstPair (i : ℕ) : Bool := decide (i / 2 = 0)

private theorem step_pos (i : ℕ) : 0 < stepSize i := by unfold stepSize; positivity

private theorem step_anti : Antitone stepSize := by
  intro i j h
  unfold stepSize
  gcongr
  norm_num

private theorem step_succ (i : ℕ) : stepSize (i+1) = stepSize i / 2 := by
  rw [stepSize, stepSize, pow_succ]
  ring_nf

private theorem min_step (k : ℕ) :
    ∃ j : ℕ, j ≤ k + 4 ∧ rho (2^k) ≤ stepSize j ∧ stepSize j < 2 * rho (2^k) := by
  let H := (2^k : ℕ)
  have hh : 1 ≤ (H:ℝ) := by exact_mod_cast Nat.two_pow_pos k
  have hp : 0 < (H:ℝ) := by linarith
  have hr₁ : (H:ℝ)⁻¹ ≤ rho H := by
    rw [← Real.rpow_neg_one, rho]
    exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
  have hr₂ : rho H ≤ 1 := by
    unfold rho
    exact (Real.rpow_le_rpow_of_exponent_le hh (by norm_num : -(1/10^18:ℝ) ≤ 0)).trans_eq
      (Real.rpow_zero _)
  have he : stepSize (k+4) = (H:ℝ)⁻¹ := by
    simp only [stepSize, H, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    ring_nf
  have hfin : stepSize (k+4) < 2*rho H := by
    rw [he]
    linarith [inv_pos.mpr hp]
  have hex : ∃ j : ℕ, stepSize j < 2*rho H := ⟨k+4,hfin⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hfin, ?_, Nat.find_spec hex⟩
  generalize hi : Nat.find hex = j
  cases j with
  | zero => exact hr₂.trans (by norm_num [stepSize])
  | succ j =>
    have hu := le_of_not_gt (Nat.find_min hex (show j < Nat.find hex by omega))
    rw [step_succ]
    change rho H ≤ _
    linarith

private theorem count_bound {k : ℕ} (hk : 100 ≤ k) :
    2*((k:ℝ)+5) ≤ (Real.log ((2^k:ℕ):ℝ))^2 := by
  have hk' : (100:ℝ) ≤ k := by exact_mod_cast hk
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  calc
    _ ≤ ((k:ℝ) * (1/2))^2 := by nlinarith
    _ ≤ _ := by
      gcongr
      linarith [Real.log_two_gt_d9]

private def twoSides (a T : ℝ) := rising (a/T) + rising (-a/T)
private def piece (a : ℝ) (i : ℕ) :=
  mask (firstPair i) ((direction i:ℝ)*a/stepSize (i/2))

private theorem pair_add (a : ℝ) (j : ℕ) :
    piece a (2*j) + piece a (2*j+1) =
      (twoSides a (stepSize j) : ℂ) -
        (twoSides a (stepSize j * (if j = 0 then 10^8 else 2)) : ℂ) := by
  have h₁ : 2*j / 2 = j := by omega
  have h₂ : (2*j+1) / 2 = j := by omega
  have h₃ : (2*j+1) % 2 ≠ 0 := by omega
  have h₄ : 2*j % 2 = 0 := by omega
  simp only [piece, firstPair, h₁, h₂, direction, h₃, h₄, ite_false, ite_true,
    Int.cast_one, Int.cast_neg, one_mul, neg_mul, mask_apply, maskR, decide_eq_true_eq,
    twoSides, Complex.ofReal_add, Complex.ofReal_sub]
  ring_nf

private theorem telescope (a : ℝ) (ha : |a| ≤ 16*10^8) (j : ℕ) :
    ∑ i ∈ range (2*(j+1)), piece a i = (twoSides a (stepSize j) : ℂ) := by
  induction j with
  | zero =>
    change (∑ i ∈ range (1+1), piece a i) = _
    rw [sum_range_succ, sum_range_one, show 1 = 2*0+1 by decide, show 0 = 2*0 by decide,
      pair_add]
    have hz : twoSides a (stepSize 0 * (if 0 = 0 then 10^8 else 2)) = 0 := by
      simp only [twoSides, stepSize, pow_zero, div_one, ite_true]
      rw [rising_zero (by linarith [(abs_le.mp ha).2]),
        rising_zero (by linarith [(abs_le.mp ha).1]), add_zero]
    rw [hz, Complex.ofReal_zero, sub_zero]
  | succ j ih =>
    rw [show 2*(j+1+1) = 2*(j+1)+1+1 by omega, sum_range_succ, sum_range_succ,
      ih, add_assoc, pair_add, ite_eq_right (Nat.succ_ne_zero j),
      show stepSize (j+1) * 2 = stepSize j by rw [step_succ]; ring_nf]
    ring_nf

private theorem sides_mem (a : ℝ) {T : ℝ} (ht : 0 < T) :
    twoSides a T ∈ Set.Icc (0:ℝ) 1 := by
  unfold twoSides
  constructor
  · exact add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  rcases le_total a 0 with h | h
  · rw [rising_zero ((div_nonpos_of_nonpos_of_nonneg h ht.le).trans zero_le_one), zero_add]
    exact Real.smoothTransition.le_one _
  · rw [rising_zero ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) ht.le).trans
      zero_le_one), add_zero]
    exact Real.smoothTransition.le_one _

private theorem sides_one {a T : ℝ} (ht : 0 < T) (h : 2*T < |a|) :
    twoSides a T = 1 := by
  unfold twoSides
  rcases lt_abs.mp h with h | h
  · rw [rising_one ((le_div_iff₀ ht).mpr h.le),
      rising_zero ((div_le_iff₀ ht).mpr (by linarith)), add_zero]
  · rw [rising_zero ((div_le_iff₀ ht).mpr (by linarith)),
      rising_one ((le_div_iff₀ ht).mpr (by linarith)), zero_add]

variable {H M N n : ℕ} {x : Shell}

private def retained (H M : ℕ) (x : Shell) (i : ℕ) :=
  layer H M x (stepSize (i/2)) (direction i) (firstPair i)

private theorem retained_admits (ha : x.L ≤ 16*H) {j i : ℕ} (hj : rho H ≤ stepSize j)
    (hi : i ∈ range (2*(j+1))) : FarLayer H M N x (retained H M x i) := by
  have hu : i / 2 ≤ j := by have := mem_range.mp hi; omega
  refine ⟨stepSize (i/2), direction i, firstPair i, ?_, rfl⟩
  refine ⟨step_pos _, ?_, fun _ => ⟨hj.trans (step_anti hu), ?_, ?_⟩, ?_⟩
  · unfold direction
    split <;> simp
  · exact (step_anti (Nat.zero_le _)).trans (by norm_num [stepSize])
  · intro he
    simp only [firstPair, decide_eq_true_eq] at he
    rw [he]
    norm_num [stepSize]
  · exact fun h => False.elim ((not_lt.mpr ha) h)

private def remain (H M : ℕ) (x : Shell) (j : ℕ) : Windows :=
  fun n => BB.Move.G - ∑ i ∈ range (2*(j+1)), retained H M x i n

private theorem remain_apply (ha : x.L ≤ 16*H) (hm : 0 < M) (hml : H ≤ 10000000*M*N)
    (hn : n ∈ Ioc N (2*N)) (j : ℕ) (y : ℝ) :
    remain H M x j n y = BB.Move.G y *
      (1 - (twoSides (y - tau x M n) (stepSize j) : ℂ)) := by
  have he (i : ℕ) : retained H M x i n y = BB.Move.G y * piece (y - tau x M n) i := by
    simp only [retained, layer, ite_eq_left ha, wind_apply, piece]
  simp only [remain, sub_apply, sum_apply, he, ← mul_sum]
  by_cases hy : BB.Move.G y = 0
  · simp [hy]
  have hg := BB.Move.G_support hy
  have hu := abs_le.mp (tau_small ha hm hml hn)
  have hb : |y - tau x M n| ≤ 16*10^8 := abs_le.mpr
    ⟨by linarith [hu.2,hg.1], by linarith [hu.1,hg.2]⟩
  rw [telescope _ hb, mul_sub, mul_one]

private theorem remain_narrow (ha : x.L ≤ 16*H) (hm : 0 < M) (hmu : M*N ≤ H)
    (hml : H ≤ 10000000*M*N) {j : ℕ} (hj : stepSize j < 2 * rho H) :
    Narrow H M N x (remain H M x j) := by
  intro n hn
  have ht := step_pos j
  have hb (y : ℝ) : ‖remain H M x j n y‖ ≤ 1 := by
    have hz := sides_mem (y - tau x M n) ht
    rw [remain_apply ha hm hml hn, norm_mul, BB.Move.G_apply, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (BB.Move.GReal_mem_unit y).1,
      Real.norm_of_nonneg (sub_nonneg.mpr hz.2)]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hz.2) (BB.Move.GReal_mem_unit y).2).trans
      (sub_le_self _ hz.1)
  have hsup (y : ℝ) (hy : remain H M x j n y ≠ 0) :
      |y - tau x M n| ≤ 2 * stepSize j := by
    by_contra! h
    exact hy (by rw [remain_apply ha hm hml hn, sides_one ht h, Complex.ofReal_one,
      sub_self, mul_zero])
  constructor
  · have hpt (y : ℝ) (_ : y ∈ Set.Icc (tau x M n - 2*stepSize j)
        (tau x M n + 2*stepSize j)) : ‖remain H M x j n y‖ ≤ 1 := hb y
    have hi := norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top (μ := volume)) hpt
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, Real.volume_real_Icc_of_le
      (by linarith : tau x M n - 2*stepSize j ≤ tau x M n + 2*stepSize j)] at hi
    · have he : 𝓕 (remain H M x j n : ℝ → ℂ) 0 = ∫ y : ℝ, remain H M x j n y := by
        rw [Real.fourier_eq]
        simp
      rw [he]
      exact hi.trans (by linarith)
    · intro y hy
      by_contra h
      obtain ⟨hu,hv⟩ := abs_le.mp (hsup y h)
      exact hy ⟨by linarith,by linarith⟩
  · intro m _
    refine ⟨hb _, fun hz => ?_⟩
    have hp := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
    have he : (m:ℝ)*n - x.a = ((m:ℝ)/M - tau x M n)*((M:ℝ)*n) := by
      rw [tau]
      field_simp
    have hu : (M:ℝ)*n ≤ 2*H := by
      exact_mod_cast (show M*n ≤ 2*H from calc
        _ ≤ M*(2*N) := Nat.mul_le_mul_left _ (mem_Ioc.mp hn).2
        _ = 2*(M*N) := by ring_nf
        _ ≤ 2*H := Nat.mul_le_mul_left _ hmu)
    rw [he, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ M*(n:ℝ))]
    refine (mul_le_mul (hsup _ hz) hu (by positivity) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem empty_narrow (H M N : ℕ) (x : Shell) :
    Narrow H M N x (fun _ => 0) := by
  intro n _
  constructor
  · have hr : 0 ≤ rho H := by unfold rho; positivity
    simp [Real.fourier_eq]
    positivity
  · intro m _
    simp

private theorem large_admits {ε : ℝ} (hs : Site ε H x) (ha : 16*H < x.L) :
    FarLayer H M N x (fun _ => BB.Move.G) := by
  refine ⟨(x.L:ℝ)/H, -x.a.sign, false, ?_, ?_⟩
  · have hp : 0 < H := lt_of_lt_of_le (by decide) hs.big
    have hl : 0 < x.L := Nat.zero_lt_of_lt ha
    refine ⟨by positivity, ?_, fun h => False.elim ((not_le.mpr ha) h), fun _ => ⟨rfl,rfl⟩⟩
    rcases lt_or_gt_of_ne hs.ne with h | h
    · exact Or.inl (by rw [Int.sign_eq_neg_one_of_neg h, neg_neg])
    · exact Or.inr (by rw [Int.sign_eq_one_of_pos h])
  · funext n
    rw [layer, ite_eq_right (not_le.mpr ha)]

theorem cover (ε : ℝ) : Cover ε FarLayer := by
  filter_upwards [eventually_ge_atTop 100] with k hk
  intro H x hs M N hm _ hmu hml
  by_cases ha : x.L ≤ 16*H
  · obtain ⟨j,hj,hl,hu⟩ := min_step k
    refine ⟨remain H M x j, range (2*(j+1)), retained H M x,
      remain_narrow ha hm hmu hml hu, ?_, ?_, ?_⟩
    · rw [card_range]
      refine le_trans ?_ (count_bound hk)
      exact_mod_cast (show 2*(j+1) ≤ 2*(k+5) by omega)
    · exact fun _ hi => retained_admits ha hl hi
    · intro n _
      rw [remain, sub_add_cancel]
  · refine ⟨fun _ => 0, {0}, fun _ _ => BB.Move.G, empty_narrow H M N x, ?_, ?_, ?_⟩
    · refine le_trans ?_ (count_bound hk)
      rw [card_singleton, Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · exact fun _ _ => large_admits hs (lt_of_not_ge ha)
    · intro n _
      rw [sum_singleton, zero_add]

end MR
end
