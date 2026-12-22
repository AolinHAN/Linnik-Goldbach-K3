import K3.Distribution.TrilinearNorm

/-! # The unweighted statement of Lemma 8

Identify the two normalizations. The finite set X specifies all
possibly nonzero coefficients of ζ, including either endpoint when
it is an integer. The bounds are uniform in X, ζ, a and h.
-/

noncomputable section
open Finset Filter K3.Rosser
open scoped Classical
namespace K3.Pair.Factors

def sigmaI (N : ℕ) : ℝ := ∑ n ∈ Ioc (lowerEnd N) N, 1 / logn n

def unweighted (N Q a h d : ℕ) : ℝ :=
  ((primeSet N Q a).filter (fun p => d ∣ p+h)).card -
    sigmaI N / ((Q.totient:ℝ) * d.totient)

/-- The uniform little-oh in (A.4), with the supremum in (A.3). -/
def DistributionStatement (Q : ℕ) : Prop :=
  ∀ w : ℝ, 0 < w → ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∀ a h, PrimeRange N Q a h → ∀ (X : Bag) (ζ : Test),
    Within (Q*h) 0 (power N 0.60) X → (∀ d ∈ X, ‖ζ d‖ ≤ cap N 3) →
    (∀ z, medium z → ∀ f, ‖∑ d ∈ X, ζ d * f d‖ ≤
      logn N^k * trilinearSup N (Q*h) w z f) →
    ‖∑ d ∈ X, ζ d * (unweighted N Q a h d:ℂ)‖ ≤ ε * ((N:ℝ) / logn N^2)

theorem normalize_defect (N Q a h d : ℕ) :
    Triples.defect N Q a h d = logn N^2 * unweighted N Q a h d := by
  have hp : primeLength N 0 N = logn N * sigmaI N := by
    simp [primeLength,logRatio,sigmaI,mul_sum,div_eq_mul_inv]
  rw [Triples.defect_eq,unweighted,volume,hp,Triples.average]
  simp only [hits,sum_boole,div_eq_mul_inv,mul_inv_rev]
  ring

theorem normalize_sum {N : ℕ} (hl : 0 < logn N) (Q a h : ℕ) (X : Bag) (ζ : Test) (ε : ℝ) :
    ‖series X ζ (fun d => Triples.defect N Q a h d)‖ ≤ ε*N ↔
    ‖∑ d ∈ X, ζ d * (unweighted N Q a h d:ℂ)‖ ≤ ε * ((N:ℝ) / logn N^2) := by
  have he : series X ζ (fun d => Triples.defect N Q a h d) =
      (logn N:ℂ)^2 * ∑ d ∈ X, ζ d * (unweighted N Q a h d:ℂ) := by
    rw [series,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [normalize_defect,Complex.ofReal_mul,Complex.ofReal_pow,mul_left_comm]
  rw [he,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl,
    ←mul_div_assoc,le_div_iff₀ (pow_pos hl _),mul_comm (logn N ^ 2)]

/-- Equivalence with the scaled test used in the Buchstab expansion. -/
theorem primeLaw_iff (Q : ℕ) : PrimeLaw Q ↔ DistributionStatement Q := by
  constructor
  · intro H w hw k ε he
    filter_upwards [H w hw k ε he,logn_pos,eventually_gt_atTop 0]
      with N h hl hn a l hr X ζ hx hz hsup
    exact (normalize_sum hl Q a l X ζ ε).mp (h a l hr _
      ((factored_iff hn).mpr ⟨⟨X,ζ,hx,hz,rfl⟩,hsup⟩))
  · intro H w hw k ε he
    filter_upwards [H w hw k ε he,logn_pos,eventually_gt_atTop 0]
      with N h hl hn a l hr v hv
    obtain ⟨⟨X,ζ,hx,hz,rfl⟩,hsup⟩ := (factored_iff hn).mp hv
    exact (normalize_sum hl Q a l X ζ ε).mpr (h a l hr X ζ hx hz hsup)

end K3.Pair.Factors
end
