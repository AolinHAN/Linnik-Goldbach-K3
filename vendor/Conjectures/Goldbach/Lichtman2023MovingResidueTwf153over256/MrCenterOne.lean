import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrCellDefs

/-!
The unit slice of the auxiliary modulus.
The smooth mask calculation follows Goldbach-Proofs,
PortWangSieveS1BaseCountLowerPremise.Geometry (Apache-2.0).
-/

open Goldbach.Dyadic2k.HighModulus Finset
open scoped Classical
namespace MR

theorem center_one {H : ℕ} (hH : 0 < H) : 1 ∈ r4Ds H 1 := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by decide⟩,
    odd_one, by simp [r4Dyad]⟩, ?_, ?_⟩
  · rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast hH) (by norm_num)
  · rw [smoothMask_apply]
    exact ite_eq_left ⟨one_ne_zero, fun _ hp hd => (hp.not_dvd_one hd).elim⟩

theorem Family.lambda {H Q R : ℕ} {x : Shell} {S : Finset ℕ} {w : Rows}
    (h : Family H Q R x S w) {b : ℕ} (hb : b ∈ S) : R4Lambda 1 1 R H (w b) := by
  intro d hd r hr
  have hd' := mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1
  obtain rfl : d = 1 := by omega
  simpa using h.size b hb r hr

end MR
