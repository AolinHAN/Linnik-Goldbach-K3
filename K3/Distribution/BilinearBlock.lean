import K3.Distribution.BilinearData
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrRowsBase

/-! # The sum on the left of (A.6)

Use the signed discrepancy explicitly. The outer variable q is coprime
to Qh, while r and s only have the coprimality condition with h. -/

noncomputable section
open Finset Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight save)
open scoped Classical
namespace K3.Pair.Factors

variable {H h Q M U J R S p : ℕ} {B α : Weight} {b c : ℕ → ℝ}

def outerBand (J Q h : ℕ) := (Ico J (2*J)).filter fun q => q.Coprime (Q*h)
def roughBand (H h R : ℕ) := (Ico R (2*R)).filter fun r =>
  r.Coprime h ∧ above ((ablRoughPrimeBound (H:ℝ):ℝ)+1) r

def blockSum (h M U : ℕ) (B α : Weight) (d : ℕ) : ℝ :=
  ∑ m ∈ (Ioc M (2*M)).filter Odd, ∑ n ∈ Ioc U (2*U),
    B m * α n * delta h (m*n) d

def weightedBlock (H h Q M U J R S : ℕ) (B α : Weight) (b c : ℕ → ℝ) : ℝ :=
  ∑ q ∈ outerBand J Q h, (q.divisors.card:ℝ)^2 *
    |∑ r ∈ roughBand H h R, ∑ s ∈ (roughBand H h S).filter Squarefree,
      b r * c s * blockSum h M U B α (q*r*s)|

theorem outer_piece (hj : 0 < J) (hc : 2*J ≤ H) (Q h : ℕ) :
    Piece H (Q*h) 0 1 J (outerBand J Q h) := by
  refine ⟨fun q hq => ?_,filter_subset _ _⟩
  obtain ⟨hi,hq'⟩ := mem_filter.mp hq
  obtain ⟨he,hu⟩ := mem_Ico.mp hi
  rw [power_one]
  exact ⟨hj.trans_le he,hq',fun _ _ _ => Nat.cast_nonneg _,by exact_mod_cast hu.le.trans hc⟩

theorem rough_piece (hr : 0 < R) (hc : 2*R ≤ H) (h : ℕ) :
    Piece H h ((ablRoughPrimeBound (H:ℝ):ℝ)+1) 1 R (roughBand H h R) := by
  refine ⟨fun r he => ?_,filter_subset _ _⟩
  obtain ⟨hi,hu,hg⟩ := mem_filter.mp he
  obtain ⟨ht,hb⟩ := mem_Ico.mp hi
  rw [power_one]
  exact ⟨hr.trans_le ht,hu,hg,by exact_mod_cast hb.le.trans hc⟩

theorem block_sum_eq (r : MR.Rect H M U (blockSite H h Q) B α)
    {d : ℕ} (hd : 0 < d) (hu : d ≤ H^10) :
    MR.centered H (blockSite H h Q).J d (α*B) = blockSum h M U B α d := by
  rw [MR.Row.rectangle r]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  change _ * hbKernel (negativeShift H h) d (m*n) = _
  simp only [hbKernel,delta,neg_class hd hu]

theorem block_estimate [R6Large H] (hsite : MR.Site r6η H (blockSite H h Q)) (he : Even h)
    (sizes : Lengths H M U J R S) (hRS : ∃ i : ℕ, R*S = 2^i)
    (hr : MR.Rect H M U (blockSite H h Q) B α)
    (hv : RowEstimate H M U p (blockSite H h Q) B α)
    (hb : ∀ r ∈ roughBand H h R, |b r| ≤ 1)
    (hc : ∀ s ∈ (roughBand H h S).filter Squarefree, |c s| ≤ 1) :
    weightedBlock H h Q M U J R S B α b c ≤ 2 * save H p := by
  let x := blockSite H h Q
  have f := fit_parameters (sizes.band le_rfl (by omega : R*S ≤ 2*(R*S)))
  have hj : 2*J ≤ H := f.scale.qsmall.trans (Nat.le_mul_of_pos_left U f.fit.mp |>.trans sizes.upper)
  have hR : 2*R ≤ H :=
    (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right R sizes.k)).trans f.scale.cap
  have hS : 2*S ≤ H :=
    (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left S sizes.a)).trans f.scale.cap
  have hx := outer_piece sizes.q hj Q h
  have hy := rough_piece sizes.a hR h
  have hz := rough_piece sizes.k hS h
  let Z := (roughBand H h S).filter Squarefree
  have hz' : Piece H h ((ablRoughPrimeBound (H:ℝ):ℝ)+1) 1 S Z :=
    ⟨hz.1.restrict (filter_subset _ _),(filter_subset _ _).trans hz.2⟩
  have xh := block_shift H h Q
  rw [←xh] at he
  have hp := weighted_rows hsite he hv
    (by rw [xh]; exact hx : Piece H (x.modulus*x.L) 0 1 J (outerBand J Q h))
    (by rw [xh]; exact hy : Piece H x.L ((ablRoughPrimeBound (H:ℝ):ℝ)+1) 1 R (roughBand H h R))
    (by rw [xh]; exact hz' : Piece H x.L ((ablRoughPrimeBound (H:ℝ):ℝ)+1) 1 S Z)
    (fun _ hs => (mem_filter.mp hs).2) (lt_add_one _) hRS sizes hb hc
  refine le_trans (le_of_eq ?_) hp
  refine sum_congr rfl fun q hq => congrArg (_ * ·) ?_
  rw [←Real.norm_eq_abs,←Complex.norm_real]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  apply congrArg norm
  refine sum_congr rfl fun r ih => sum_congr rfl fun s is => ?_
  have h1 := (hx.1 q hq).1
  have h2 := (hy.1 r ih).1
  have h3 := (hz'.1 s is).1
  have h4 := (mem_Ico.mp (hx.2 hq)).2.le.trans hj
  have h5 := (mem_Ico.mp (hy.2 ih)).2.le.trans hR
  have h6 := (mem_Ico.mp (hz'.2 is)).2.le.trans hS
  have hu : q*r*s ≤ H^10 := (Nat.mul_le_mul (Nat.mul_le_mul h4 h5) h6).trans
    (by rw [←sq,←pow_succ]; exact Nat.pow_le_pow_right (by omega) (by decide))
  rw [block_sum_eq hr (Nat.mul_pos (Nat.mul_pos h1 h2) h3) hu]

end K3.Pair.Factors
end
