import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSrcHBSpectralBox
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part055

/- Adapted from Goldbach-Proofs (Apache-2.0), HeathBrown1986ArtinThreePrimesPrimitiveRootV2.HBSpectralBound
by gfhdhytghd, ee556a1fb181d53f86fc05c7c9b04e07a79c3271. Local namespace for this proof. -/

/-!
# Spectral weight extraction in the unshifted trace formula

The trace formula and the bilinear integrands are from logtrusoul's
Dyadic2kLitHighModulusGhClosure, Parts 001, 003, 021, 054 and 055. We use two
different widths on the two sides. The integral argument follows Part054, R16SpecGeometric and R16SpecPhysical.
-/

noncomputable section
namespace MRArtin.Spectral
open Finset Filter MeasureTheory
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

private theorem extract_weight {W V Z s X : ℝ}
    (hw : 1 ≤ W) (hv : 1 ≤ V) (hz : 1 ≤ Z)
    (hs : 0 ≤ s) (hs' : s ≤ 1/4) (h : X ≤ Z * (W * V)) :
    (max 1 X)^s ≤ Z^(1/4:ℝ) * (W^s * V^s) := by
  have hp := one_le_mul_of_one_le_of_one_le hw hv
  have hbound := max_le (one_le_mul_of_one_le_of_one_le hz hp) h
  refine (Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _)) hbound hs).trans ?_
  rw [Real.mul_rpow (zero_le_one.trans hz) (zero_le_one.trans hp),
    Real.mul_rpow (zero_le_one.trans hw) (zero_le_one.trans hv)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hz hs')
    (by have := zero_le_one.trans hw; have := zero_le_one.trans hv; positivity)

private theorem paired_paid {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {B B' : Ω → ℕ → ℂ} {S T : Finset ℕ} {f g : ℕ → ℂ} {K : Ω → ℂ} {a : Ω → ℝ}
    {M D W V Z X L : ℝ} (hw : 1 ≤ W) (hv : 1 ≤ V) (hz : 1 ≤ Z)
    (h : X ≤ Z * (W * V)) (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1/4)
    (hL : 0 ≤ L) (hK : ∀ᵐ i ∂μ, ‖K i‖ ≤ L * (max 1 X)^(a i))
    (hm : AEStronglyMeasurable (paired B B' S T f g 0 0 0 K) μ)
    (h₁ : Paid μ a W (packet B S f 0) M) (h₂ : Paid μ a V (packet B' T g 0) D) :
    Integrable (paired B B' S T f g 0 0 0 K) μ ∧
    (∫ i, ‖paired B B' S T f g 0 0 0 K i‖ ∂μ) ≤
      L * Z^(1/4:ℝ) * (Real.sqrt M * Real.sqrt D) := by
  have hw₀ := zero_le_one.trans hw
  have hv₀ := zero_le_one.trans hv
  have hz₀ := zero_le_one.trans hz
  refine integrated_majorant h₁.1 h₂.1 (weighted_nonneg _ _ _) (weighted_nonneg _ _ _)
    h₁.2 h₂.2 (by positivity) hm ?_
  filter_upwards [hK] with i hi
  have hki := hi.trans (mul_le_mul_of_nonneg_left (extract_weight hw hv hz (ha i) (ha' i) h) hL)
  simp only [paired,Nat.add_zero,norm_mul,norm_star,weighted]
  rw [Real.sqrt_sq (by positivity),Real.sqrt_sq (by positivity)]
  exact (mul_le_mul_of_nonneg_right hki (by positivity)).trans_eq (by ring)

private theorem scale_room {ρ σ z C : ℕ}
    (hρ : 0 < ρ) (hσ : 0 < σ) (hz : 0 < z) (hC : 0 < C)
    {U V : ℝ} (hu : 0 < U) (hv : 0 < V) :
    let W := ((ρ*(z*σ):ℕ):ℝ)
    let Z := max 1 (((C:ℝ)/z)^2 / ((ρ:ℝ)*U))
    (4*Real.pi/xScale ρ σ 0 C U V)^2 ≤ Z * (W * max 1 (W/V)) := by
  intro W Z
  have hw : 0 < W := by unfold W; positivity
  have hz' : 1 ≤ Z := le_max_left _ _
  calc
    _ = (((C:ℝ)/z)^2 / ((ρ:ℝ)*U)) * (W * (W/V)) := by
      simp only [xScale, pow_zero, one_mul, div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ U*V),
        Real.sq_sqrt (Nat.cast_nonneg ρ)]
      unfold W
      push_cast
      field_simp
    _ ≤ _ := mul_le_mul (le_max_right _ _)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hw.le) (by positivity) (zero_le_one.trans hz')

open Goldbach.Dyadic2k.HighModulus.R15

private def envelope (X : ℝ) (n : ℕ) := (1+|Real.log X|) * (1+X)^(2*n+4)

private def front (C X Z : ℝ) (n m h : ℕ) (ξ : ℂ) :=
  C * (1+|Real.log X|)^1 * (1+X)^(2*n+4) /
    ((1+‖ξ‖)^(m+4) * ((2:ℝ)^h)^(4*n+7)) * Z^(1/4:ℝ)

private def cost (C X Z : ℝ) (n : ℕ) (M D : ℝ) :=
  C * envelope X n * Z^(1/4:ℝ) * (R15Spec.priceConstant * (Real.sqrt M * Real.sqrt D))

set_option maxHeartbeats 450000 in
private theorem cost_identity (C X Z M D : ℝ) (n m h : ℕ) (ξ : ℂ) :
    front C X Z n m h ξ *
      (Real.sqrt (R15Spec.bandCost h * (R15Spec.allowance n m h ξ * M)) *
       Real.sqrt (R15Spec.bandCost h * (R15Spec.allowance n m h ξ * D))) =
    cost C X Z n M D * r7FourierWeight ξ * (1/2)^h := by
  have hp := (R15Spec.bandCost_pos h).le
  have hh := zero_le_one.trans (R15Spec.allowance_ge n m h ξ)
  rw [Real.sqrt_mul hp,Real.sqrt_mul hp,mul_mul_mul_comm (Real.sqrt (R15Spec.bandCost h)),
    ←sq,Real.sq_sqrt hp, Real.sqrt_mul hh,Real.sqrt_mul hh,
    mul_mul_mul_comm (Real.sqrt (R15Spec.allowance n m h ξ)),←sq,Real.sq_sqrt hh]
  unfold front R15Spec.allowance R15Spec.bandCost cost envelope r7FourierWeight
  rw [pow_add _ m 4,pow_add _ (4*n) 7,mul_comm 2 h,pow_mul (2:ℝ) h 2,div_pow (1:ℝ) 2 h,one_pow]
  field_simp

section
variable {r s : ℕ} [NeZero (r*s)] {ε : ℤ} {A C : ℝ} {P : R7Resolution r s ε A 1}
    {S T : Finset ℕ} {f g : ℕ → ℂ}
    {M D X W V Z : ℝ} {n m : ℕ}

private def budget (P : R7Resolution r s ε A 1) (S T : Finset ℕ) (f g : ℕ → ℂ)
    (W V M D : ℝ) (n m : ℕ) (ξ : ℂ) : Prop :=
  let _ := P.mΩ
  ∀ h : ℕ,
    Paid (P.μd h + P.μc h) P.a W (packet P.B S f 0)
      (R15Spec.bandCost h * (R15Spec.allowance n m h ξ * M)) ∧
    Paid (P.μd h + P.μc h) P.a V (packet P.B' T g 0)
      (R15Spec.bandCost h * (R15Spec.allowance n m h ξ * D))

private theorem total (p : R15Spec.Resolved P) (ha : ∀ i, P.a i ≤ 1/4)
    (hr : 0 < r) (hS : ∀ u ∈ S, 0 < u) (hT : ∀ v ∈ T, 0 < v)
    (hw : 1 ≤ W) (hv : 1 ≤ V) (hz : 1 ≤ Z)
    (h : (4*Real.pi/X)^2 ≤ Z * (W * V))
    (c : R15Spec.Decay A 1 n m C) (hX : 0 < X) (Y : ℝ) (ξ : ℂ)
    (q : budget P S T f g W V M D n m ξ) :
    let _ := P.mΩ
    let μ := Measure.sum (fun j => P.μd j+P.μc j)
    let K := fun i => r7Transform X Y (P.K i) ξ
    Integrable (paired P.B P.B' S T f g 0 0 0 K) μ ∧
    (∫ i, ‖paired P.B P.B' S T f g 0 0 0 K i‖ ∂μ) ≤
      cost C X Z n M D * r7FourierWeight ξ * 2 := by
  let _ := P.mΩ
  intro _ μ K
  have hC := c.1
  have hm := (r7_trace_profile P hr hX Y ξ).1
  apply integral_norm_dyadic
  intro j
  have hit : ∀ᵐ i ∂(P.μd j + P.μc j), ‖K i‖ ≤
      C * (1+|Real.log X|)^1 * (1+X)^(2*n+4) /
        ((1+‖ξ‖)^(m+4) * ((2:ℝ)^j)^(4*n+7)) * (max 1 ((4*Real.pi/X)^2))^(P.a i) := by
    filter_upwards [P.kernel j X hX] with i hi
    exact c.2 X Y hX j (P.a i) _ hi ξ
  have hh := paired_paid hw hv hz h (fun i => (P.modeL i).arch_nn) ha
    (by positivity) hit (p.pair_meas hS hT f g 0 j K (hm j)) (q j).1 (q j).2
  exact ⟨hh.1, hh.2.trans_eq (cost_identity C X Z M D n m j ξ)⟩

private theorem unit_paid {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : Ω → ℕ → ℂ} (a : Ω → ℝ) (q : R15Spec.Bound μ B S f M) :
    Paid μ a 1 (packet B S f 0) M := by
  unfold Paid weighted
  simp only [Real.one_rpow, one_mul]
  exact ⟨(memLp_two_iff_integrable_sq_norm q.1.aestronglyMeasurable).mp q.1,q.2⟩

private theorem entry (p : R15Spec.Resolved P) (ha : ∀ i, P.a i ≤ 1/4)
    (hr : 0 < r) (he : |ε| = 1)
    (c : R15Spec.Decay A 1 n m C) (hX : 0 < X) (Y : ℝ) (ξ : ℂ)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    let _ := P.mΩ
    let μ := Measure.sum (fun j => P.μd j+P.μc j)
    let K := fun i => r7Transform X Y (P.K i) ξ
    Integrable (atom P.B P.B' K x (2^0*y)) μ := by
  let _ := P.mΩ
  let f : ℕ → ℂ := fun _ => 1
  let D := fun l : ℕ => R15Spec.ordinary (r*s) l {l} f
  have hp {l : ℕ} (hl : 0 < l) : ∀ u ∈ ({l} : Finset ℕ), 0 < u := by simpa using hl
  have ho {l : ℕ} (hl : 0 < l) (j : ℕ) :
      R15Spec.Dominates (r*s) (2^(2*j)) {l} f (R15Spec.allowance n m j ξ * D l) := by
    have ht := R15Spec.ordinary_nn (r*s) (Nat.cast_pos.mpr hl) {l} f
    refine R15Spec.Dominates.mono (R15Spec.ordinary_bound (r*s) _ (Nat.cast_pos.mpr hl) ?_ _)
      (le_mul_of_one_le_left ht (R15Spec.allowance_ge n m j ξ))
    intro u hu
    obtain rfl := mem_singleton.mp hu
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) u]
  have q : budget P {x} {y} f f 1 1 (D x) (D y) n m ξ := by
    intro j
    exact ⟨unit_paid P.a (p.1.apply (by norm_num) (ho hx j).nn (hp hx) (ho hx j)),
      unit_paid P.a (p.2.apply he (ho hy j).nn (hp hy) (ho hy j))⟩
  have hi := (total p ha hr (hp hx) (hp hy) le_rfl le_rfl
    (le_max_left 1 ((4*Real.pi/X)^2)) (by simp) c hX Y ξ q).1
  unfold f at hi
  rwa [pair_atom] at hi

private theorem geometric (p : R15Spec.Resolved P) (ha : ∀ i, P.a i ≤ 1/4)
    (hr : 0 < r) (he : |ε| = 1) (hS : ∀ u ∈ S, 0 < u) (hT : ∀ v ∈ T, 0 < v)
    (hw : 1 ≤ W) (hv : 1 ≤ V) (hz : 1 ≤ Z)
    (h : (4*Real.pi/X)^2 ≤ Z * (W * V))
    (c : R15Spec.Decay A 1 n m C) (hX : 0 < X) (Y : ℝ) (ξ : ℂ)
    (q : budget P S T f g W V M D n m ξ) :
    ‖R15Spec.bilinear r s ε X Y 0 S T f g ξ‖ ≤
      cost C X Z n M D * r7FourierWeight ξ * 2 := by
  let _ := P.mΩ
  have hh := (total p ha hr hS hT hw hv hz h c hX Y ξ q).2
  have hf := (r7_trace_profile P hr hX Y ξ).2
  refine le_trans ?_ ((norm_integral_le_integral_norm _).trans hh)
  rw [integrate_paired f g 0 (fun u hu v hv =>
    entry p ha hr he c hX Y ξ (hS u hu) (hT v hv))]
  exact le_of_eq (congrArg norm (sum_congr rfl fun u hu => sum_congr rfl fun v hv => by
    rw [hf u (2^0*v) (hS u hu) (Nat.mul_pos (by positivity) (hT v hv))]))

end

set_option maxHeartbeats 950000 in
theorem box_bound {A : ℝ} (hA : 0 ≤ A) (n m : ℕ) :
    ∃ Q : ℝ, 1 ≤ Q ∧
    ∀ {ρ σ z e C N i : ℕ} [NeZero e] [NeZero (ρ*(z*σ))]
      {α t : ℤ} {T : Finset ℕ} {b : ℕ → ℂ} {V M D : ℝ},
      0 < ρ → 0 < σ → 0 < z → 0 < C → 0 < N →
      |t*α| = 1 → R15Spec.Broad T V →
      ∀ P : R7Resolution ρ (z*σ) (t*α) A 1,
        (∀ l, P.a l ≤ 1/4) → R15Spec.Resolved P →
        BoxBudget P n m e t i T b V M D →
        let X := xScale ρ σ 0 C (2^i) V
        ‖r16Box 1 ρ σ e N C z α t i T b‖ ≤
          Q * ((1+|Real.log X|)*(1+X)^(2*n+4)) *
            (max 1 (((C:ℝ)/z)^2 / ((ρ:ℝ)*2^i)))^(1/4:ℝ) *
            (Real.sqrt M * Real.sqrt D)

    := by
  obtain ⟨R,hR⟩ := R15Spec.decay hA 1 n m
  let Q := R * R15Spec.priceConstant * 2 * (∫ ξ, r7FourierWeight ξ)
  refine ⟨max 1 Q,le_max_left _ _,?_⟩
  intro ρ σ z e C N i _ _ α t T b V M D hρ hσ hz hC hN he hT P ha p q X
  let Y := dualScale t e σ C N (2^i)
  let W := ((ρ*(z*σ):ℕ):ℝ)
  let Z := max 1 (((C:ℝ)/z)^2 / ((ρ:ℝ)*2^i))
  have hw : 1 ≤ W := by
    dsimp [W]
    exact_mod_cast (show 1 ≤ ρ*(z*σ) from Nat.mul_pos hρ (Nat.mul_pos hz hσ))
  have hz' : 1 ≤ Z := le_max_left _ _
  have hx : 0 < X := xScale_pos hρ hσ 0 (by positivity) (by positivity) hT.1
  have hS := R15Spec.broad_left (by positivity : 0 < (2:ℝ)^i)
  obtain ⟨hi,hval⟩ := R15Spec.broad_inversion (NeZero.pos e) hρ hσ hC hN hz hS hT 0 α t
    (r16Left e σ t i 0) b
  have hb (ξ : ℂ) :
      ‖R15Spec.bilinear ρ (z*σ) (t*α) X Y 0 (leftBand (2^i)) T
        (R15Spec.twist (r16Left e σ t i 0) (2^i) (Real.pi*ξ.re))
        (R15Spec.twist b V (-Real.pi*ξ.im)) ξ‖ ≤
        cost R X Z n M D * 2 * r7FourierWeight ξ := by
    rw [R15Spec.twist_left, mul_right_comm _ 2]
    exact geometric p ha hρ he hS.pos hT.pos hw (le_max_left _ _) hz'
      (scale_room hρ hσ hz hC hS.1 hT.1) hR hx Y ξ (q ξ)
  rw [pow_zero] at hval
  unfold r16Box
  rw [hval]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hi.norm (r7_fourier_integrable.const_mul (cost R X Z n M D * 2)) hb).trans ?_)
  rw [integral_const_mul]
  have hZ := zero_le_one.trans hz'
  calc
    _ = Q * ((1+|Real.log X|)*(1+X)^(2*n+4)) * Z^(1/4:ℝ) *
        (Real.sqrt M * Real.sqrt D) := by unfold Q cost envelope; ring
    _ ≤ _ := by
      change _ ≤ max 1 Q * ((1+|Real.log X|)*(1+X)^(2*n+4)) * Z^(1/4:ℝ) *
        (Real.sqrt M * Real.sqrt D)
      gcongr
      exact le_max_right _ _

end MRArtin.Spectral
