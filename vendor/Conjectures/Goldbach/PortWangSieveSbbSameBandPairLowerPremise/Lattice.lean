import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part012

/- Lattice -/
section

open Finset Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap
noncomputable section

namespace BB.Second

/-! Periodic completion using ScaledPoisson in Dyadic2kLitHighModulusGhClosure
(Part012, logtrusoul and Goldbach-Proofs contributors). -/

theorem unit_phase (t : ℝ) : ‖crossCuspExp t‖ = 1 := by
  simp [crossCuspExp, Complex.norm_exp]

theorem scaled_lattice (g : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q) {X : ℝ}
    (hX : 0 < X) (a : ℕ) :
    (∑' n : ℤ, g (((a : ℝ) + n * q) / X)) = ∑' k : ℤ,
      ((X / q : ℝ) : ℂ) * 𝓕 (g : ℝ → ℂ) ((k : ℝ) * X / q) *
      crossCuspExp ((k : ℝ)*a/q) := by
  have eq (n : ℤ) : ((a : ℝ) + n * q) / X = a / X + (q / X) * n := by ring
  simp_rw [eq]
  rw [schwartz_shifted_lattice_poisson g (by positivity : 0 < (q : ℝ)/X)]
  apply tsum_congr
  intro k
  rw [inv_div, div_div_div_cancel_right₀ hX.ne', div_div_eq_mul_div, fourier_coe_apply,
    crossCuspExp]
  push_cast
  congr 2
  ring

theorem summable_lattice (g : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q)
    {X : ℝ} (hX : 0 < X) (a : ℕ) (z : ℂ) :
    Summable fun k : ℤ =>
      ((X / q : ℝ) : ℂ) * 𝓕 (g : ℝ → ℂ) ((k : ℝ) * X / q) *
      (z * crossCuspExp ((k : ℝ)*a/q)) := by
  have he := summable_schwartz_fourier_scaled g (by positivity : 0 < (q : ℝ)/X)
  simp_rw [inv_div, div_div_eq_mul_div] at he
  apply Summable.of_norm
  simp_rw [norm_mul _ (z * _), norm_mul z, unit_phase, mul_one]
  exact he.norm.mul_right _

theorem split_periodic (q : ℕ) (hq : 0 < q) (w : ℤ → ℂ)
    (hw : Function.Periodic w (q:ℤ)) (f : ℤ → ℂ)
    (hf : Summable (fun t => f t * w t)) :
    (∑' t : ℤ, f t * w t) =
      ∑ a ∈ range q, (∑' n : ℤ, f ((a:ℤ)+n*q)) * w a := by
  let : NeZero q := ⟨hq.ne'⟩
  let e : Fin q × ℤ ≃ ℤ := (Equiv.prodComm _ _).trans (Int.divModEquiv q).symm
  have hs := e.summable_iff.mpr hf
  rw [← e.tsum_eq (fun t : ℤ => f t * w t)]
  change (∑' p, ((fun t => f t * w t) ∘ e) p) = _
  rw [hs.tsum_prod, tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro a _
  rw [← tsum_mul_right]
  apply tsum_congr
  intro n
  have he : e (a,n) = (a.val : ℤ)+n*q := by
    simp [e, Int.divModEquiv_symm_apply, add_comm]
  have hp : w ((a.val:ℤ) + n*q) = w a.val := by
    simpa using hw.int_mul n (a.val:ℤ)
  simp only [Function.comp_apply,he,hp]

/-- The periodic transform of a Schwartz sum, in positive integer moduli. -/
theorem poisson_periodic (g : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q) {X : ℝ}
    (hX : 0 < X) (w : ℤ → ℂ) (hw : Function.Periodic w (q:ℤ))
    (hs : Summable (fun t : ℤ => g ((t:ℝ)/X) * w t)) :
    (∑' t : ℤ, g ((t:ℝ)/X) * w t) =
    ∑' k : ℤ, ((X / q : ℝ) : ℂ) * 𝓕 (g : ℝ → ℂ) ((k : ℝ)*X/q) *
      ∑ a ∈ range q, w a * crossCuspExp ((k:ℝ)*a/q) := by
  rw [split_periodic q hq w hw _ hs]
  simp_rw [Int.cast_add, Int.cast_mul, Int.cast_natCast,
    scaled_lattice g hq hX, ← tsum_mul_right, mul_sum]
  rw [Summable.tsum_finsetSum (fun a _ => summable_lattice g hq hX a (w a))]
  refine sum_congr rfl fun a _ => tsum_congr fun k => ?_
  ring

end BB.Second
end

end
