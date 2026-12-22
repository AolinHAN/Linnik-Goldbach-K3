import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrGeoRating
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrGeoDiagonal
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSrcArtinExc

/- Adapted from Goldbach-Proofs,
   HeathBrown1986ArtinThreePrimesPrimitiveRootV2.LeftExceptional and
   WeakChenLi2026S1SieveLower.Spectrum.Bands, based on logtrusoul's
   Dyadic2kLitHighModulusGhClosure, revision
   ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
   The exceptional weight and the level can vary independently. -/

noncomputable section
open Finset MeasureTheory
open scoped UpperHalfPlane ComplexConjugate
open Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Spec
open WeakChenS1.Spectral

namespace MR.Spectrum

private theorem low {W σ : ℝ} (hW : 1 ≤ W) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1/3) :
    exceptionalMinimum * W^σ ≤ ‖transform (profile 0 (small / W)) (exceptionalK σ)‖ := by
  have hW' := zero_lt_one.trans_le hW
  have hd := div_pos small_pos hW'
  refine positive_transform hd (mul_nonneg exceptionalMinimum_pos.le (by positivity)) ?_ ?_
  · refine continuous_iff_continuousAt.mpr fun s => ?_
    have hsq : |σ| ≤ 1 := by rw [abs_of_nonneg hσ]; linarith
    have hp : 0 < small / W * Real.exp s := by positivity
    exact continuousAt_const.mul ((R13Mass.realOrderBesselKDerivative_hasDerivAt hsq 0 hp).continuousAt.comp
      (f:=fun x => small / W * Real.exp x) (by fun_prop))
  intro s hs
  refine MRArtin.exceptionalK_weight_lower hσ hσ' hW (by positivity) ?_
  have hx := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.2) small_pos.le).trans small_bound
  rw [div_mul_eq_mul_div, ← one_div]
  exact div_le_div_of_nonneg_right hx hW'.le

private theorem scaled_single {N n : ℕ} [NeZero N] {W E : ℝ}
    (hn : 0 < n) (hW : 1 ≤ W)
    (hc : ∀ ε : ℤ, |ε| = 1 → cost N ε (profile 0 (small / W)) {n} (fun _ => 1) ≤ E) :
    MRArtin.Spectral.ExceptionalEstimate N {n} (fun _ => 1) W ((exceptionalMinimum^2)⁻¹ * E) := by
  intro ι _ g ε B a hg he ha ht
  have hW' := zero_lt_one.trans_le hW
  have hd := div_pos small_pos hW'
  have hS : ∀ m ∈ ({n} : Finset ℕ), 0 < m := by simpa using hn
  have hp := maass_packet hg ht (profile_smooth 0 hd).continuous (mul_pos hd (Real.exp_pos _))
    (profile_support 0 hd) hS (fun _ => 1)
  simp only [map_one] at hp
  rw [le_inv_mul_iff₀ (pow_pos exceptionalMinimum_pos _), amplitudeSq, mul_sum]
  refine (sum_le_sum ?_).trans (hp.trans (hc ε he))
  intro i _
  simp only [amplitude, sum_singleton, one_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hW'.le (a i)), ← mul_pow, ← mul_assoc]
  rw [mul_comm ‖B i n‖]
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg exceptionalMinimum_pos.le
    (by positivity)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (low hW (ha i).1 (ha i).2) (norm_nonneg _)) 2

private theorem raise_single {N n : ℕ} {Q Q' : ℝ} (hr : SingleRating N n Q) (h : Q ≤ Q') :
    SingleRating N n Q' :=
  ⟨hr.nn.trans h, fun ε he u d hd => (hr.profiles ε he u d hd).trans h,
    fun hN k hk => (hr.diag hN k hk).trans h⟩

theorem rating_uniform {B : ℕ} (hB : 3 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {N n X : ℕ} [NeZero N], 0 < n → n ≤ X → n.Coprime N →
      Rating N n ((X:ℝ)/n) (K * (1 + (X:ℝ)^(1/2+1/(B:ℝ)+1/(B:ℝ))/(N:ℝ))) := by
  obtain ⟨c,hc,hs⟩ := R15Spec.rating_uniform hB
  obtain ⟨d,hd,he⟩ := scaled_tile_price (show 0 < B by omega)
  refine ⟨max c ((exceptionalMinimum^2)⁻¹ * d), hc.trans (le_max_left _ _), ?_⟩
  intro N n X _ hn hnx hcop
  have hx : 0 < X := hn.trans_le hnx
  have hN := NeZero.pos N
  have hW : 1 ≤ (X:ℝ)/n := (one_le_div (by positivity : 0 < (n:ℝ))).mpr (by exact_mod_cast hnx)
  have h₀ : 0 ≤ 1 + (X:ℝ)^(1/2+1/(B:ℝ)+1/(B:ℝ))/(N:ℝ) := by positivity
  refine ⟨zero_lt_one.trans_le hW, raise_single (hs hN hn) ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) h₀)
    rw [charge, hcop.symm.gcd_eq_one, Nat.cast_one, Real.sqrt_one, mul_one]
    gcongr
  · intro ι inst g ε F a hf hε ha ht
    refine (scaled_single hn hW (N:=N)
      (fun σ hσ => he hN hn hnx hcop σ hσ 0) hf hε ha ht).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) h₀

end MR.Spectrum
end
