import Mathlib
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part036

section

/-!
The level in the denominator sum is essential for a moving first index.
We first isolate its common divisors with that index. The bound for
unrestricted denominators is only applied to the complementary factor.
-/

noncomputable section
namespace WeakChenS1.Spectral
open Finset

theorem sqrt_gcd_split {P j n : ℕ} (hn : 0 < n) :
    Real.sqrt ((P*j).gcd n) / Real.sqrt (↑(P*j) : ℝ) ≤
      (Real.sqrt (P.gcd n) / Real.sqrt (P : ℝ)) *
      (Real.sqrt (j.gcd n) / Real.sqrt (j : ℝ)) := by
  have hd : (P*j).gcd n ∣ P.gcd n * j.gcd n := by
    rw [Nat.gcd_comm (P*j),Nat.gcd_comm P,Nat.gcd_comm j]
    exact gcd_mul_dvd_mul_gcd n P j
  have hp : 0 < P.gcd n * j.gcd n :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_right P hn) (Nat.gcd_pos_of_pos_right j hn)
  rw [div_mul_div_comm, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    Nat.cast_mul]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_of_dvd hp hd))
    (by positivity)

theorem level_sqrt_gcd {n P : ℕ} (hn : 0 < n) (hp : 0 < P)
    (hs : ∀ Y : ℕ, (∑ j ∈ Icc 1 Y, Real.sqrt (j.gcd n) / Real.sqrt j) ≤
      2 * Real.sqrt Y * n.divisors.card) (X : ℕ) :
    (∑ q ∈ (Icc 1 X).filter (P ∣ ·), Real.sqrt (q.gcd n) / Real.sqrt q) ≤
      2 * Real.sqrt X * n.divisors.card * Real.sqrt (P.gcd n) / P := by
  have he : (Icc 1 X).filter (P ∣ ·) = (Icc 1 (X/P)).image (P * ·) := by
    ext q
    constructor
    · intro hq
      obtain ⟨h, j,rfl⟩ := mem_filter.mp hq
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
      exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h₁,
        (Nat.le_div_iff_mul_le hp).mpr (by rwa [Nat.mul_comm])⟩,rfl⟩
    · intro hq
      obtain ⟨j,h,rfl⟩ := mem_image.mp hq
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp h₁,
        by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp h₂⟩,dvd_mul_right _ _⟩
  rw [he,sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp he)]
  have hz : Real.sqrt (↑(X / P) : ℝ) ≤ Real.sqrt X / Real.sqrt P := by
    rw [← Real.sqrt_div (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ (by positivity : (0:ℝ) < P)]
    exact_mod_cast Nat.div_mul_le_self X P
  calc
    _ ≤ ∑ j ∈ Icc 1 (X/P), (Real.sqrt (P.gcd n) / Real.sqrt P) *
        (Real.sqrt (j.gcd n) / Real.sqrt j) := sum_le_sum fun _ _ => sqrt_gcd_split hn
    _ ≤ (Real.sqrt (P.gcd n) / Real.sqrt P) * (2 * (Real.sqrt X / Real.sqrt P) *
        n.divisors.card) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((hs _).trans ?_) (by positivity)
      gcongr
    _ = _ := by
      have hh := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) P)
      have hP : (0 : ℝ) < P := by positivity
      have hr : 0 < Real.sqrt (P : ℝ) := by positivity
      field_simp
      rw [hh]
      ring

def growth (B : ℕ) : ℝ := 2 * ((B : ℝ) ^ (2 ^ B : ℕ)) ^ 2

def rate (B P n : ℕ) : ℝ :=
  growth B * (n : ℝ) ^ (1 / (B:ℝ)) * Real.sqrt (P.gcd n) / P

def charge (B P n : ℕ) : ℝ :=
  (n : ℝ) ^ (1/2 + 1/(B:ℝ) + 1/(B:ℝ)) * Real.sqrt (P.gcd n) / P

theorem growth_nn (B : ℕ) : 0 ≤ growth B := by unfold growth; positivity
theorem rate_nn (B P n : ℕ) : 0 ≤ rate B P n := by unfold rate growth; positivity
theorem charge_nn (B P n : ℕ) : 0 ≤ charge B P n := by unfold charge; positivity

theorem rate_mul {n : ℕ} (hn : 0 < n) (B P : ℕ) :
    rate B P n * (n:ℝ)^(1/2 + 1/(B:ℝ)) = growth B * charge B P n := by
  unfold rate charge
  rw [Real.rpow_add (show (0:ℝ)<n by positivity) (1/2 + 1/(B:ℝ))]
  ring

theorem diagonal_at_level {n P B : ℕ} (hn : 0 < n) (hp : 0 < P)
    (hs : ∀ Y : ℕ, (∑ j ∈ Icc 1 Y, Real.sqrt (j.gcd n) / Real.sqrt j) ≤
      2 * Real.sqrt Y * n.divisors.card)
    (hd : ∀ q : ℕ, 0 < q → (q.divisors.card : ℝ) ≤
      (B : ℝ) ^ (2 ^ B : ℕ) * (q : ℝ) ^ (1 / (B : ℝ)))
    (G : ℕ → ℝ) (hG : ∀ q : ℕ, 0 < q → G q ≤
      (q.divisors.card : ℝ) * (Real.sqrt (q.gcd n) / Real.sqrt q)) (X : ℕ) :
    (∑ q ∈ (Icc 1 X).filter (P ∣ ·), G q) ≤
      rate B P n * (X:ℝ) ^ (1 / 2 + 1 / (B : ℝ)) := by
  let C := (B : ℝ) ^ (2 ^ B : ℕ)
  let δ := 1 / (B : ℝ)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ q ∈ (Icc 1 X).filter (P ∣ ·), (C * (X:ℝ)^δ) *
        (Real.sqrt (q.gcd n) / Real.sqrt q) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
      refine (hG q h₁).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact (hd q h₁).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h₂) hδ) hC)
    _ ≤ C * (X:ℝ)^δ * (2 * Real.sqrt X * (C * (n:ℝ)^δ) * Real.sqrt (P.gcd n) / P) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((level_sqrt_gcd hn hp hs X).trans ?_) (by positivity)
      have := hd n hn
      gcongr
    _ = _ := by
      rw [Real.sqrt_eq_rpow,Real.rpow_add' (Nat.cast_nonneg (α:=ℝ) X)
        (by positivity : (1/2 + 1/(B:ℝ):ℝ) ≠ 0)]
      unfold rate growth C δ
      ring

end WeakChenS1.Spectral

end
end

section

/-!
Adapted from Dyadic2kLitHighModulusGhClosure, logtrusoul,
commit ff8607e35d06ec684a7780f05b7d294d93a72f90. Specific changes
retain the divisibility by the level in the single-frequency estimate.
-/

noncomputable section
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open WeakChenS1.Spectral
open Finset

theorem sum_at_level {N n B : ℕ} (hN : 0 < N) (hn : 0 < n) (hB : 0 < B)
    {m : ℤ} (hm : m.natAbs = n) (X : ℕ) :
    (∑ q ∈ (Icc 1 X).filter (N ∣ ·), diagonalKloostermanNormDiv m q) ≤
      rate B N n * (X:ℝ) ^ (1/2 + 1/(B:ℝ)) := by
  apply diagonal_at_level hn hN (fun _ => sum_divisor_weighted_sqrt_gcd_le hn)
    (fun q hq => card_divisors_le_rpow B q hB hq.ne')
  intro q hq
  let : NeZero q := ⟨hq.ne'⟩
  rw [diagonalKloostermanNormDiv,dite_eq_left hq,←hm]
  exact norm_diagonal_kloosterman_div_le hq m

open Complex Filter MeasureTheory Set Finset
open scoped ComplexConjugate ENNReal InnerProductSpace UpperHalfPlane

set_option maxHeartbeats 1200000 in
theorem norm_sq_fixedModePoincareLp_level (N : ℕ) (m : ℤ) {n : ℕ} (hn : 0 < n)
    {F : ℝ → ℂ} (hF : Continuous F) {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hS : ∀ x ∉ Set.Icc a b, F x = 0) (hC : ∀ x, ‖F x‖ ≤ C) :
    let X := ⌊(n : ℝ) / a⌋₊
    ‖fixedModePoincareLp N m n hn hF ha hS‖ ^ 2 ≤
      (b - a) * C ^ 2 / a ^ 2 *
        (1 + (2 * Real.sqrt (b / a)) * ∑ q ∈ (Finset.Icc 1 X).filter (N ∣ ·), diagonalKloostermanNormDiv m q) := by
  let X := ⌊(n : ℝ) / a⌋₊
  let V := fixedModeProfile n F
  let M := (n : ℝ)
  let I := Set.Icc (a / M) (b / M)
  have hM : 0 < M := by dsimp only [M]; exact_mod_cast hn
  have hC₀ : 0 ≤ C := (norm_nonneg (F 0)).trans (hC 0)
  have hL : 0 < a / M := div_pos ha hM
  have hVs := fixedModeProfile_support hn hS
  have hVc := continuous_fixedModeProfile n hF
  let H (q : EisensteinDenominator N) (y : ℝ) : ℂ :=
    kloostermanSum q.val (m : ZMod q.val) (m : ZMod q.val) *
      ∫ x : ℝ, cuspPoincareKernel q.val m V y x * cuspPhase (-m) x
  let T : Finset (EisensteinDenominator N) :=
    (Finset.Icc 1 X).preimage Subtype.val Subtype.val_injective.injOn
  let Z := ∑ q ∈ (Finset.Icc 1 X).filter (N ∣ ·), diagonalKloostermanNormDiv m q
  have hZ : 0 ≤ Z := sum_nonneg fun q _ => diagonalKloostermanNormDiv_nonneg m q
  let B := 2 * Real.sqrt (b / a)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hQ (q : EisensteinDenominator N) : 0 < q.val := q.property.1
  have hFinite (y : ℝ) (hy : y ∈ I) : (∑' q, H q y) = ∑ q ∈ T, H q y := by
    apply tsum_eq_sum
    intro q hq
    have hX : X < q.val := by
      apply lt_of_not_ge
      intro h
      exact hq (Finset.mem_preimage.mpr (Finset.mem_Icc.mpr ⟨hQ q, h⟩))
    have hLarge : (n : ℝ) / a < q.val :=
      (Nat.floor_lt (by positivity)).mp hX
    simp only [H, V, integral_fixedModePoincareRow_eq_zero hn ha hS hy.1 hLarge m, mul_zero]
  have hNorm (y : ℝ) (hy : y ∈ I) : ‖∑' q, H q y‖ ≤ (B * C / Real.sqrt M) * Z := by
    rw [hFinite y hy]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ q ∈ T, (B * C / Real.sqrt M) * diagonalKloostermanNormDiv m q.val := by
        apply sum_le_sum
        intro q _
        have hRow := norm_integral_fixedModePoincareRow_le hn (hQ q) hF ha hab hS hC hy m
        simp only [H, norm_mul]
        refine (mul_le_mul_of_nonneg_left hRow (norm_nonneg _)).trans_eq ?_
        rw [diagonalKloostermanNormDiv, dite_eq_left (hQ q)]
        dsimp only [B, M]
        ring
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hSub : T.image Subtype.val ⊆ (Finset.Icc 1 X).filter (N ∣ ·) := by
          intro q hq
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hp, p.property.2⟩
        rw [← Finset.sum_image Subtype.val_injective.injOn]
        exact sum_le_sum_of_subset_of_nonneg hSub (fun q _ _ => diagonalKloostermanNormDiv_nonneg m q)
  let J (y : ℝ) := (y ^ 2)⁻¹ • (V y * conj (V y + ∑' q, H q y))
  have hJ0 (y : ℝ) (hy : y ∉ I) : J y = 0 := by simp only [J, V, hVs y hy, zero_mul, smul_zero]
  have hJ (y : ℝ) (hy : y ∈ I) : ‖J y‖ ≤ M * C ^ 2 / a ^ 2 * (1 + B * Z) := by
    have hy₀ : 0 < y := hL.trans_le hy.1
    have hY : (y ^ 2)⁻¹ ≤ (M / a) ^ 2 := by
      rw [← inv_pow, ← inv_div]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hL hy.1) _
    have hV (y : ℝ) : ‖V y‖ ≤ C / Real.sqrt M := norm_fixedModeProfile_le hC y
    simp only [J, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (y ^ 2)⁻¹), norm_mul, Complex.norm_conj]
    calc
      _ ≤ (M / a) ^ 2 * ((C / Real.sqrt M) * (C / Real.sqrt M + (B * C / Real.sqrt M) * Z)) := by
        exact mul_le_mul hY (mul_le_mul (hV y) ((norm_add_le _ _).trans (add_le_add (hV y) (hNorm y hy)))
          (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by
        have hSq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
        rw [show (C / Real.sqrt M) * (C / Real.sqrt M + (B * C / Real.sqrt M) * Z) =
          C ^ 2 / (Real.sqrt M ^ 2) * (1 + B * Z) by ring, hSq]
        field_simp [ha.ne', hM.ne']
  let P := fixedModePoincareLp N m n hn hF ha hS
  let hP := memLp_cuspPoincareSeries N m hVc hL hVs
  have hInn : ⟪P, P⟫_ℂ = ∫ z in gamma0FundamentalDomain N,
      cuspPoincareSeries N m V z * conj (cuspPoincareSeries N m V z) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hP.coeFn_toLp] with z hz
    change P z = cuspPoincareSeries N m V z at hz
    rw [RCLike.inner_apply, hz]
  have hIn : ⟪P, P⟫_ℂ = ∫ y in Ioi (0 : ℝ), J y := by
    rw [hInn]
    simpa only [J, H, ite_true, Complex.star_def] using
      cuspPoincareSeries_pair_geometric N m m hVc hVc hL hL hVs hVs
  have hRestr : (∫ y in Ioi (0 : ℝ), J y) = ∫ y in I, J y := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · exact fun y hy => hL.trans_le hy.1
    · exact fun y hy => hJ0 y hy.2
  have hI : (volume : Measure ℝ) I < ∞ := isCompact_Icc.measure_lt_top
  have hN := norm_setIntegral_le_of_norm_le_const_ae hI
    ((ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun y hy => hJ y hy)
  have hLen : (volume : Measure ℝ).real I = (b - a) / M := by
    rw [measureReal_def]
    change (volume (Set.Icc (a / M) (b / M))).toReal = _
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_div_of_nonneg_right hab hM.le))]
    ring
  rw [← hRestr, ← hIn, inner_self_eq_norm_sq_to_K, norm_pow] at hN
  change ‖((‖P‖ : ℝ) : ℂ)‖ ^ 2 ≤ _ at hN
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg P), hLen] at hN
  exact hN.trans_eq (by dsimp only [B, Z, X]; field_simp [ha.ne', hM.ne'])


theorem fixed_level_uniform {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {B : ℕ} (hB : 0 < B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {F : ℝ → ℂ} (hF : Continuous F)
      (hS : ∀ x ∉ Set.Icc a b, F x = 0) (_ : ∀ x, ‖F x‖ ≤ C)
      {N n : ℕ} (_ : 0 < N) (hn : 0 < n) (m : ℤ), m.natAbs = n →
      ‖fixedModePoincareLp N m n hn hF ha hS‖ ^ 2 ≤ K * (1 + charge B N n) := by
  let γ : ℝ := 1/2 + 1/(B:ℝ)
  let E := (b-a) * C^2 / a^2
  let R := 2 * Real.sqrt (b/a)
  let W := growth B * (a⁻¹)^γ
  have hE : 0 ≤ E := div_nonneg (mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg _)) (sq_nonneg _)
  have hR : 0 ≤ R := by unfold R; positivity
  have hW : 0 ≤ W := mul_nonneg (growth_nn B) (by positivity)
  refine ⟨E * (1 + R*W),by positivity,?_⟩
  intro F hF hS hC N n hN hn m hm
  have hγ : 0 ≤ γ := by unfold γ; positivity
  let X := ⌊(n : ℝ) / a⌋₊
  have hs : (∑ q ∈ (Finset.Icc 1 X).filter (N ∣ ·), diagonalKloostermanNormDiv m q)
      ≤ W * charge B N n := by
    refine (sum_at_level hN hn hB hm X).trans ?_
    calc
      _ ≤ rate B N n * ((n:ℝ) / a) ^ γ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (Nat.floor_le (by positivity)) hγ) (rate_nn _ _ _)
      _ = rate B N n * (n:ℝ)^γ * (a⁻¹)^γ := by
        rw [div_eq_mul_inv (n:ℝ) a,Real.mul_rpow (by positivity) (by positivity),mul_assoc]
      _ = _ := by
        rw [show rate B N n * (n:ℝ)^γ = growth B * charge B N n from rate_mul hn _ _]
        unfold W
        ring
  refine (norm_sq_fixedModePoincareLp_level N m hn hF ha hab hS hC).trans ?_
  rw [mul_assoc E]
  apply mul_le_mul_of_nonneg_left _ hE
  refine (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left hs hR)).trans ?_
  have hc := charge_nn B N n
  nlinarith [mul_nonneg hR hW]

end Goldbach.Dyadic2k.HighModulus.R13Mass
end

end
