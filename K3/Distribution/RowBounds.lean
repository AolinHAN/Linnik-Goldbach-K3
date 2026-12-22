import K3.Distribution.ModulusDistribution
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrRows
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMixed
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrBad
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrStrip
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrWindows
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSplit
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrFullMoment
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPulseEnergy
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPrice
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrEntry
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSpecFinal

/-! # Dispersion for a short factor in a prescribed residue class

Apply the nonzero-frequency estimates of [MR] to the restricted
rectangle. For the zero frequency use the variance over qD, where D is
the fixed modulus and q runs through the outer block. -/

noncomputable section
open Finset Filter Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight)
open JointTenth.Variance (Budget)
open MR (Site Rect Shell)
namespace K3.Pair.Factors

private theorem nonzero_frequencies : MR.GoodBound r6η := by
  have hs := MR.Rates.scaledMoment r6η r6_ηpos (by norm_num [r6η])
  have hm := MR.Rates.moment_all_of_scaled hs
  exact MR.good_of_windows (MR.cover r6η) (MR.stripBound r6η)
    (MR.far_of_entry hm (MR.Rates.energy_at r6η) MR.Rates.block_bound)

theorem row_estimates : OnClasses := by
  intro p
  let t := MR.Row.target p
  refine ⟨t+1, ?_⟩
  have dy := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  filter_upwards [dy.eventually r6_large, (logn_top.comp dy).eventually_ge_atTop (BB.Move.mass+6),
    dy.eventually (MR.Row.eventually_loss (t+r4EnergyPow 1+2)),
    nonzero_frequencies (t+1),MR.badSharpBound r6η (t+1),MR.badZeroBound r6η (t+1),
    MR.mixedBound r6η (t+1),MR.ppBound r6η (t+1)] with j hH hl hcost hmain hbad hbad0 hmix hpp
  let H := (2^j : ℕ)
  have : R6Large H := hH
  change BB.Move.mass + 6 ≤ Real.log H at hl
  have hlog : 2 ≤ Real.log H := by linarith only [BB.Move.mass_nonneg,hl]
  intro _ x sx hp hs M U B α bd c hc rect J R A K fit X v fv sv unit
  have var := class_variance hp hs hc bd fit (X:=X) (fun q hq => ⟨fv.band q hq,unit q hq⟩)
  apply MR.Row.cost rect fit.scale fv hlog hcost
  have hz := MR.Center.zero_le hlog fit.scale fv var
  have h0 : BB.Move.mass * M * MR.Center.zero H U R (shortClass x.modulus c α) X v ≤
      BB.Move.mass * r4V0 H M U J 1 (t+1) := by
    refine (mul_le_mul_of_nonneg_left hz (mul_nonneg BB.Move.mass_nonneg (Nat.cast_nonneg _))).trans_eq ?_
    rw [r4V0,Nat.cast_one,mul_one]
    ring
  have hsum := MR.Center.expansion (N:=U) fit.scale.qpos fv M (shortClass x.modulus c α)
  have h1 := hmain x sx M U _ _ rect J R A K fit X v fv sv
  have h2 := (abs_le.mp (hbad x sx M U _ _ rect J R A K fit X v fv)).2
  have h3 := (abs_le.mp (hbad0 x sx M U _ _ rect J R A K fit X v fv)).1
  have h4 := (abs_le.mp (hmix x sx M U _ _ rect J R A K fit X v fv)).2
  have h5 := (abs_le.mp (hpp x sx M U _ _ rect J R A K fit X v fv)).2
  have h6 := r5_pay M U J 1 t hl (by linarith only [hlog])
  change MR.smoothCost H M U R x (shortClass x.modulus c α) X v ≤ r4V0 H M U J 1 t
  linarith only [hsum,h0,h1,h2,h3,h4,h5,h6]

end K3.Pair.Factors
end
