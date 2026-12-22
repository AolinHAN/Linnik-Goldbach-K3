import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondSample

/- Adapted from Goldbach-Proofs, SecondSample.lean and DualPacketCut.lean (Apache-2.0).
The fourth power in the cutoff pays for the shifted modulation. -/

noncomputable section
namespace MR.Second

def packetCut (H r s e J : ℕ) (B : ℝ) : ℕ :=
  ⌈((H:ℝ)^(1/10^9:ℝ))^4 * (((r*s:ℕ):ℝ)*e/((J:ℝ)*B))⌉₊

theorem packetCut_bound {H r s e J : ℕ} {B : ℝ}
    (hH : 2 ≤ H) (hB : 0 < B) (hB' : 1 ≤ (H:ℝ) * B)
    (hrs : 1 ≤ r*s) (hrs' : r*s ≤ H) (he : 1 ≤ e) (he' : e ≤ H^3)
    (hJ : 1 ≤ J) (hJ' : B*J ≤ (r:ℝ)*s) :
    (packetCut H r s e J B : ℝ) ≤ 2 * ((H:ℝ)^(1/10^9:ℝ))^4 * ((r:ℝ)*s*e/(J*B)) ∧
      packetCut H r s e J B ≤ H^10 := by
  let E := (H:ℝ)^(1/10^9:ℝ)
  have hH2 : (2:ℝ) ≤ H := by exact_mod_cast hH
  have hH1 : (1:ℝ) ≤ H := by linarith
  have hE : 1 ≤ E := Real.one_le_rpow hH1 (by norm_num)
  have hrs1 : (1:ℝ) ≤ (r:ℝ)*s := by exact_mod_cast hrs
  have hrs2 : (r:ℝ)*s ≤ H := by exact_mod_cast hrs'
  have he1 : (1:ℝ) ≤ e := by exact_mod_cast he
  have he2 : (e:ℝ) ≤ (H:ℝ)^3 := by exact_mod_cast he'
  have hJ1 : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hd : 0 < (J:ℝ)*B := by positivity
  have hx : 1 ≤ (r:ℝ)*s*e/(J*B) := by
    rw [one_le_div hd, mul_comm (J:ℝ) B]
    exact hJ'.trans (le_mul_of_one_le_right (by linarith) he1)
  have hcut : (packetCut H r s e J B : ℝ) ≤ 2 * E^4 * ((r:ℝ)*s*e/(J*B)) := by
    rw [packetCut, Nat.cast_mul, mul_assoc (2:ℝ)]
    have hx' := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE (n := 4)) hx
    exact (Nat.ceil_lt_add_one (show 0 ≤ E^4 * ((r:ℝ)*s*e/(J*B)) by linarith)).le.trans
      (by linarith)
  refine ⟨hcut, ?_⟩
  have hpow : E^4 ≤ (H:ℝ) := by
    unfold E
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    exact (Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num :
      (1/10^9:ℝ) * ((4:ℕ):ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hrev : 1 ≤ (H:ℝ) * ((J:ℝ)*B) := by
    exact hB'.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hB.le hJ1) (by positivity))
  suffices (packetCut H r s e J B : ℝ) ≤ (H:ℝ)^10 by exact_mod_cast this
  calc
    _ ≤ 2 * E^4 * ((r:ℝ)*s*e/(J*B)) := hcut
    _ ≤ 2 * E^4 * ((r:ℝ)*s) * e * H := by
      rw [← mul_div_assoc, div_le_iff₀ hd]
      refine (le_mul_of_one_le_right (by positivity) hrev).trans_eq ?_
      ring
    _ ≤ (H:ℝ) * H * H * (H:ℝ)^3 * H := by
      gcongr
    _ = (H:ℝ)^7 := by ring
    _ ≤ (H:ℝ)^10 := pow_le_pow_right₀ hH1 (by decide)

end MR.Second
end
