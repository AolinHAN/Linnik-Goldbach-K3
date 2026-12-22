import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.DualAmplitude
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.DualKernel
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondLine

/- LinePoisson -/
section

open Finset Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap ContDiff
noncomputable section

namespace BB.Second


/-- Complete one weighted arithmetic progression. The support condition
ensures that no endpoint term is introduced by extension to the lattice. -/
theorem line_poisson {r s b d e C : ℕ} {j y : ℤ}
    (hr : 0 < r) (hs : 0 < s) (hsd : s = b*d) (hy : y ≠ 0)
    (hcop : r.Coprime (s*y.natAbs)) (hje : r.Coprime (j.natAbs*e))
    (n : ℤ) (G : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X)
    (hg : ∀ c : ℤ, c ∉ Icc (1:ℤ) C → G ((c:ℝ)/X) = 0) :
    line r s b e C j y n (fun c => G ((c:ℝ)/X)) =
      (X:ℂ) * ∑' k : ℤ, phase r (Int.sign y*k) ((d:ℤ)*j*e) *
        dualKernel r s y n k *
        𝓕 (G : ℝ → ℂ) ((k:ℝ) * X / ((r*(s*y.natAbs):ℕ):ℝ)) := by
  have hy' : 0 < s*y.natAbs := mul_pos hs (Int.natAbs_pos.mpr hy)
  let : NeZero (s*y.natAbs) := ⟨hy'.ne'⟩
  have hS : Summable (fun t : ℤ => G ((t:ℝ)/X) * dualCRTWeight r s b e j y n t) :=
    summable_of_ne_finset_zero (s := Icc (1:ℤ) C) (fun t ht => by rw [hg t ht, zero_mul])
  have heq := dual_line_tsum (r := r) (s := s) (b := b) (e := e) (j := j) (y := y)
    (n := n) (fun c : ℤ => G ((c:ℝ)/X)) hg
  simp only [Int.cast_natCast] at heq
  rw [heq, poisson_periodic G (Nat.mul_pos hr hy') hX _ (dualCRTWeight_periodic _ _ _ _ _ _ _) hS,
    ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [dual_crt hr hsd hcop hje, dualKernel, dite_eq_left ⟨hcop,hy'.ne'⟩]
  push_cast
  ring

end BB.Second
end

end

/- LineProfile -/
section

open Finset Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap ContDiff
noncomputable section

namespace BB.Second

theorem line_profile {B C K F : ℝ} {A e u γ a b r s J Cmax : ℕ}
    (hB : 0 < B) (hC : 0 < C) (hK : 0 < K) (hF : 0 < F)
    (he : 0 < e) (hu : 0 < u) (hg : 0 < γ) (hb : 0 < b)
    (hr : 0 < r) (hJ : 0 < J) (ha : r*J = a) (hs : s = γ*b*J)
    (w g G₁ G₂ : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) 8)
    (hmax : 8*C ≤ Cmax)
    (σ m j y : ℤ) (f : ℕ) (hy : y ≠ 0)
    (hcop : r.Coprime (s*y.natAbs)) (hje : r.Coprime (j.natAbs*e)) :
    let n := σ * (↑(A / wPart e u A:ℕ):ℤ) * f * m
    let v := vPart e u A
    line r s b e Cmax j y n
      (moved (dualWeight w g G₁ G₂ B C K (v*f) (u*m)) r s b e u J j y n) =
    ((e:ℂ)*u)⁻¹ * ∑' k : ℤ, phase r (Int.sign y*k) ((↑(γ*J:ℕ):ℤ)*j*e) *
      dualKernel r s y n k *
      Profile.profile w g G₁ G₂ (b/(a:ℝ)) ((σ:ℝ)*A*F*B*K/(C^2*γ*b))
        (y/(C/(B*u*J))) (j*B/r) ((k:ℝ)*J*B/(((r*s:ℕ):ℝ)*e)) ((m:ℝ)*u/K) ((f:ℝ)*v/F) := by
  intro n v
  rw [line_moved hB hC hK hF he hu hg hb hr hJ ha hs w g G₁ G₂ σ m j y f hy (A := A)]
  let η : ℝ := y/(C/(B*u*J))
  let X := C/((e:ℝ)*u)
  let p : ℝ := b/(a:ℝ)
  let z : ℝ := (σ:ℝ)*A*F*B*K/(C^2*γ*b)
  let ξ : ℝ := j*B/r
  let μ : ℝ := (m:ℝ)*u/K
  let ν : ℝ := (f:ℝ)*v/F
  have hX : 0 < X := by unfold X; positivity
  have hXC : X ≤ C := div_le_self hC.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mul_pos he hu).ne')
  let G : 𝓢(ℝ,ℂ) := (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (amplitude_support w g G₁ G₂ hw p z η ξ μ ν)).toSchwartzMap
      (amplitude_smooth w g G₁ G₂ hw p z η ξ μ ν)
  have hs' : 0 < s := by rw [hs]; positivity
  have hup (c : ℤ) (hc : c ∉ Icc (1:ℤ) Cmax) : G ((c:ℝ)/X) = 0 := by
    by_contra hne
    obtain ⟨hl,ht⟩ := amplitude_support w g G₁ G₂ hw p z η ξ μ ν hne
    have hcpos : 0 < c := by
      have := (le_div_iff₀ hX).mp hl
      exact_mod_cast (show (0:ℝ) < c by linarith)
    exact hc (mem_Icc.mpr ⟨hcpos, by
      have := (div_le_iff₀ hX).mp ht
      exact_mod_cast (show (c:ℝ) ≤ Cmax by linarith)⟩)
  change (C:ℂ)⁻¹ * line r s b e Cmax j y n (fun c => G ((c:ℝ)/X)) = _
  have hsd : s = b*(γ*J) := by rw [hs]; ring
  rw [line_poisson hr hs' hsd hy hcop hje n G hX hup, ← mul_assoc]
  have hmul : (C:ℂ)⁻¹ * (X:ℂ) = ((e:ℂ)*u)⁻¹ := by
    unfold X
    push_cast
    have hc : (C:ℂ) ≠ 0 := by exact_mod_cast hC.ne'
    field_simp
  rw [hmul]
  refine congrArg (((e:ℂ)*u)⁻¹ * ·) (tsum_congr fun k => ?_)
  refine congrArg (phase r (Int.sign y*k) ((↑(γ*J:ℕ):ℤ)*j*e) * dualKernel r s y n k * ·) ?_
  have hη : |η| = (y.natAbs:ℝ) / (C/(B*u*J)) := by
    rw [show η = (y:ℝ)/(C/(B*u*J)) by rfl, abs_div, abs_of_pos (show 0 < C/(B*u*J) by positivity)]
    simp
  have hfreq : ((k:ℝ)*X/((r*(s*y.natAbs):ℕ):ℝ)) =
      ((k:ℝ)*J*B/(((r*s:ℕ):ℝ)*e))/|η| := by
    rw [hη]
    have := Int.natAbs_pos.mpr hy
    unfold X
    push_cast
    field_simp
  exact (congrArg (𝓕 (G : ℝ → ℂ)) hfreq).trans (amplitude_fourier w g G₁ G₂ p z η ξ _ μ ν)

end BB.Second
end

end
