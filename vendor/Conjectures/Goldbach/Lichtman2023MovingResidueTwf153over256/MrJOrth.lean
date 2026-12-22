import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SelAbel

/- The reciprocal-phase estimates with a unit weight on the progression index.
   Adapted from Goldbach-Proofs, PortWangSieveSbbSameBandPairLowerPremise,
   JOrth.lean (Apache-2.0). -/
open Finset BB.Second Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section
namespace MR.Second

private theorem j_card {r : ℕ} [NeZero r] {J : Finset ℤ} {Z : ℝ}
    (hJ : ∀ j ∈ J, r.Coprime j.natAbs ∧ |(j:ℝ)| ≤ Z) (hz : 0 ≤ Z) :
    (J.card:ℝ) ≤ 2*Z+1 := by
  simpa [phase_eq] using BB.Second.jSingle (τ := 0) (d := 1) hJ hz 0

theorem jOrth {r : ℕ} [NeZero r] {J : Finset ℤ} {S : Finset ℕ} {Z M : ℝ} {τ d : ℤ}
    (hτ : |τ| = 1) (hd : r.Coprime d.natAbs)
    (hJ : ∀ j ∈ J, r.Coprime j.natAbs ∧ |(j:ℝ)| ≤ Z)
    (hS : ∀ m ∈ S, (m:ℝ) ≤ 2*M) (hz : 0 ≤ Z) (hm : 0 ≤ M)
    (ω : ℤ → ℂ) (hω : ∀ j, ‖ω j‖ = 1) :
    coeffSq S (fun m => ∑ j ∈ J, ω j * phase r (τ*m) (d*j)) ≤
      (2*M+r)*(2*Z/r+1)*(2*Z+1) := by
  have hs : ∀ k ∈ S.image (fun k : ℕ => (k:ℤ)), ∀ l ∈ S.image (fun l : ℕ => (l:ℤ)),
      (k:ℝ) - l ≤ 2*M := by
    intro k hk l hl
    obtain ⟨k, hkS, rfl⟩ := mem_image.mp hk
    obtain ⟨l, _, rfl⟩ := mem_image.mp hl
    push_cast
    exact (sub_le_self _ (by positivity)).trans (hS k hkS)
  have h := BB.Spectrum.jOrth_weighted hτ hd hJ hs hz (by positivity) ω
  have hinj : Set.InjOn (fun k : ℕ => (k:ℤ)) ↑S := fun _ _ _ _ he => Int.ofNat_injective he
  rw [sum_image hinj] at h
  simp only [hω, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (j_card hJ hz) (by positivity))

theorem jSingle {r : ℕ} [NeZero r] {J : Finset ℤ} {Z : ℝ} {τ d : ℤ}
    (hJ : ∀ j ∈ J, r.Coprime j.natAbs ∧ |(j:ℝ)| ≤ Z)
    (hz : 0 ≤ Z) (m : ℕ) (ω : ℤ → ℂ) (hω : ∀ j, ‖ω j‖ = 1) :
    ‖∑ j ∈ J, ω j * phase r (τ*m) (d*j)‖ ≤ 2*Z+1 := by
  refine (norm_sum_le _ _).trans ?_
  simpa [phase_eq, norm_mul, hω, AddChar.norm_apply] using j_card hJ hz

end MR.Second
end
