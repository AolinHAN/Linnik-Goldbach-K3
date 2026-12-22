import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrGeoDefs
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrGeoResolved
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSrcHBSpectralBound

/- Weighted version of PortWangSieveSbbSameBandPairLowerPremise.GeoBound
   (GeoKernel) and WeakChenLi2026S1SieveLower.Spectrum.Transform.
   Uses the extraction argument of HeathBrown1986ArtinThreePrimesPrimitiveRootV2.HBSpectralBound
   and the logarithmic kernel of logtrusoul's Dyadic2kLitHighModulusGhClosure,
   Part054 (Goldbach-Proofs, Apache-2.0). -/

open private MRArtin.Spectral.paired_paid from
  Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSrcHBSpectralBound
open private BB.Spectrum.packet_entry BB.Spectrum.change_test from
  Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.GeoBound

open Finset Filter MeasureTheory BB.Spectrum
open Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Spec
noncomputable section
namespace MR.Spectrum

variable {r s : ℕ} [NeZero (r*s)] {ε : ℤ} {A : ℝ} {P : R7Resolution r s ε A 1}
    {T : Finset ℕ} {M D R J W : ℝ} {x : ℕ} {φ : ℝ → ℂ}

private def majorant (C D : ℝ) (h : ℕ) : ℝ :=
  C * (1+|Real.log D|) * (1+D)^4 / ((2:ℝ)^h)^7

private def wideBand (h : ℕ) : ℝ := (priceConstant+1) * ((2:ℝ)^(2*h))^3

private def factor (D W : ℝ) : ℝ := max 1 ((4*Real.pi/(D * Real.sqrt W))^2)

def packetCost (C D W R U : ℝ) : ℝ :=
  C * (1+|Real.log D|) * (1+D)^4 * (max 1 ((4*Real.pi/(D * Real.sqrt W))^2))^(1/4:ℝ) *
    ((priceConstant+1) * (Real.sqrt R * Real.sqrt U))

private theorem factor_bound (hw : 0 < W) :
    (4*Real.pi/D)^2 ≤ factor D W * (W * 1) := by
  rw [mul_one, ← div_le_iff₀ hw]
  unfold factor
  refine le_max_of_le_right ?_
  rw [div_pow, div_pow, mul_pow D, Real.sq_sqrt hw.le, div_div]

private theorem packet_kernel (c : LogPacket D φ M) (hA : 0 ≤ A) (h : ℕ) :
    let _ := P.mΩ
    ∀ᵐ i ∂(P.μd h + P.μc h), ‖r7SpectralIntegral D φ (P.K i)‖ ≤
      majorant (loss 0 * M * A) D h * (max 1 ((4*Real.pi/D)^2))^(P.a i) := by
  let _ := P.mΩ
  have hd := c.pos
  have hM := c.nn
  filter_upwards [P.kernel h D hd] with i hi
  have hb := kernel_decay 0 hd.le hM (by positivity) c.smooth c.supp c.bound hi
  have hx : r7SpectralIntegral D φ (P.K i) =
      ∫ u : ℝ, φ u * P.K i (D * Real.exp u) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    have he : φ u = 0 := by by_contra h; exact hu (c.supp h)
    rw [he, zero_mul]
  rw [hx]
  refine hb.trans_eq ?_
  unfold majorant
  ring

private theorem band_identity (C D W R U : ℝ) (h : ℕ) :
    majorant C D h * (factor D W)^(1/4:ℝ) *
      (Real.sqrt (wideBand h * R) * Real.sqrt (wideBand h * U)) =
    packetCost C D W R U * (1/2)^h := by
  have hw : 0 ≤ wideBand h := by
    have hp := priceConstant_pos
    unfold wideBand
    positivity
  rw [Real.sqrt_mul hw, Real.sqrt_mul hw, mul_mul_mul_comm (Real.sqrt (wideBand h)),
    ← sq, Real.sq_sqrt hw]
  unfold majorant packetCost factor wideBand
  rw [mul_comm 2 h, pow_mul (2:ℝ) h 2, div_pow (1:ℝ) 2 h, one_pow]
  field_simp

private theorem packet_total (p : WeightedResolved P) (hA : 0 ≤ A) (ha : ∀ i, P.a i ≤ 1/4)
    (he : |ε| = 1) (hx : 0 < x) (hT : ∀ z ∈ T, 0 < z)
    (hw : 1 ≤ W) (q : Rating (r*s) x W R)
    (hJ : 0 < J) (ht : ∀ z ∈ T, J/2 ≤ (z:ℝ) ∧ (z:ℝ) ≤ 2*J)
    (c : LogPacket D φ M) (b : ℕ → ℂ) :
    let _ := P.mΩ
    let μ := Measure.sum (fun h => P.μd h+P.μc h)
    let K := fun i => r7SpectralIntegral D φ (P.K i)
    Integrable (paired P.B P.B' {x} T (fun _ => 1) b 0 0 0 K) μ ∧
    (∫ i, ‖paired P.B P.B' {x} T (fun _ => 1) b 0 0 0 K i‖ ∂μ) ≤
      packetCost (loss 0 * M * A) D W R (ordinary (r*s) J T b) * 2 := by
  let _ := P.mΩ
  intro _ μ K
  have hm := (P.formula D c.pos φ c.smooth c.supp).1
  have hM := c.nn
  have hp := loss_pos 0
  have hd := c.pos
  apply integral_norm_dyadic
  intro j
  let ν := P.μd j + P.μc j
  let U := ordinary (r*s) J T b
  have ho : 0 ≤ U := ordinary_nn _ hJ T b
  have hL : Paid ν (packet P.B {x} (fun _ => 1) 0) (bandCost j * R) :=
    p.solo.1 j x hx R q.single
  have hR : Paid ν (packet P.B' T b 0) (bandCost j * U) :=
    p.solo.2.apply he ho hT (ordinary_bound _ _ hJ ht b)
  have hm' : AEStronglyMeasurable (paired P.B P.B' {x} T (fun _ => 1) b 0 0 0 K) ν :=
    (hm j).mul (hL.1.aestronglyMeasurable.mul
      (continuous_star.comp_aestronglyMeasurable hR.1.aestronglyMeasurable))
  have hW : MRArtin.Spectral.Paid ν P.a 1 (packet P.B' T b 0) (wideBand j * U) := by
    unfold MRArtin.Spectral.Paid MRArtin.Spectral.weighted
    simp only [Real.one_rpow, one_mul]
    refine ⟨hR.int, hR.2.trans ?_⟩
    unfold bandCost wideBand
    gcongr
    linarith
  have hK : 0 ≤ majorant (loss 0 * M * A) D j := by unfold majorant; positivity
  have hpair := MRArtin.Spectral.paired_paid hw (le_refl (1:ℝ))
    (le_max_left _ _) (factor_bound (D := D) q.pos)
    (fun i => (P.modeL i).arch_nn) ha hK (packet_kernel (P := P) c hA j)
    hm' (p.paid j x hx W R q) hW
  exact ⟨hpair.1, hpair.2.trans_eq (band_identity _ _ _ _ _ j)⟩

theorem packet_geom (p : WeightedResolved P) (hA : 0 ≤ A) (ha : ∀ i, P.a i ≤ 1/4)
    (hr : 0 < r) (he : |ε| = 1) (hx : 0 < x) (hT : ∀ z ∈ T, 0 < z)
    (hw : 1 ≤ W) (q : Rating (r*s) x W R)
    (hJ : 0 < J) (ht : ∀ z ∈ T, J/2 ≤ (z:ℝ) ∧ (z:ℝ) ≤ 2*J)
    (c : LogPacket D φ M) (b : ℕ → ℂ) :
    ‖∑ y ∈ T, b y * geom r s ε (logTest D φ) x y‖ ≤
      packetCost (loss 0 * M * A) D W R (ordinary (r*s) J T b) * 2 := by
  let _ := P.mΩ
  have h := (packet_total p hA ha he hx hT hw q hJ ht c (fun n => star (b n))).2
  have hf := (P.formula D c.pos φ c.smooth c.supp).2
  have hd : ordinary (r*s) J T (fun n => star (b n)) = ordinary (r*s) J T b := by
    simp only [ordinary,coeffSq,norm_star]
  rw [hd] at h
  refine le_trans ?_ ((norm_integral_le_integral_norm _).trans h)
  rw [integrate_paired (fun _ => 1) (fun n => star (b n)) 0
    (fun u hu v hv => by
      obtain rfl := mem_singleton.mp hu
      exact BB.Spectrum.packet_entry p.solo hA ha he c hx (hT v hv) q.single)]
  simp only [Finset.sum_singleton,one_mul,star_star,pow_zero]
  exact le_of_eq (congrArg norm (sum_congr rfl fun v hv => by
    rw [BB.Spectrum.change_test hr hx (hT v hv),hf x v hx (hT v hv)]))

end MR.Spectrum
end
