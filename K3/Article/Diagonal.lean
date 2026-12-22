import K3.Article.Correlation

/-! # The diagonal in Lemma 3, without a shift by a power of two -/

noncomputable section
open Finset Filter
namespace K3.Correlation

def diagonal (N q a : ℕ) :=
  classSum 0 N (2*q) a fun n => (P N n - model N q n)^2

theorem diagonal_zero {N q a : ℕ} (hp : AdmissibleSupport N q (P N))
    (ha : ¬a.Coprime (2*q)) : diagonal N q a = 0 := by
  unfold diagonal classSum
  apply sum_eq_zero
  intro n hn
  have h : ¬ n.Coprime (2*q) := mt (class_unit (mem_filter.mp hn).2).mp ha
  have h1 : P N n = 0 := by_contra fun he => h (hp n he).2.2
  have h2 : model N q n = 0 := by_contra fun he => h (model_support N q n he).2.2
  simp [h1,h2]

theorem diagonal_formula {N q a : ℕ} (ha : a.Coprime (2*q)) :
    diagonal N q a =
      logn N * classSum 0 N (2*q) a (P N)
      - 2 * (kappa (2*q) * primeModel N 0 N (2*q) a id)
      + kappa (2*q)^2 * modelPair (level N) (2*q) 0 N a id := by
  obtain ⟨h1,h2⟩ := unscale (N:=N) (L:=0) (t:=id) le_rfl ha
    (fun _ hn he => ⟨(mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2,(class_unit he).mpr ha⟩)
  rw [← h1,← h2,diagonal]
  simp only [classSum,mul_sum,← sum_sub_distrib,← sum_add_distrib,id_eq]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : admissible N n <;> simp [P,primeCount,h] <;> ring

private theorem assemble {N Q : ℕ} (hQ : 0 < Q) {A B D ε δ : ℝ}
    (hδ : (1+3*kappa Q)*δ = ε)
    (h1 : |(Q.totient:ℝ)*A-N| ≤ δ*N)
    (h2 : |(Q.totient:ℝ)*B-N*(logn N*selbergRate Q)| ≤ δ*logn N*N)
    (h3 : |(Q:ℝ)*D-N*(logn N*selbergRate Q)| ≤ δ*logn N*N) :
    |(Q.totient:ℝ)*(logn N*A - 2*(kappa Q*B)+kappa Q^2*D) -
      (1/2+0.001)*N*logn N| ≤ ε*N*logn N := by
  letI : NeZero Q := ⟨hQ.ne'⟩
  have hk := kappa_pos Q
  have hp := Nat.totient_pos.mpr hQ
  have hr : kappa Q*selbergRate Q = (1/2-0.001) := by
    unfold kappa selbergRate
    field_simp
  have hq : (Q.totient:ℝ)*kappa Q = Q := by
    rw [kappa,mul_div_cancel₀ _ (by positivity)]
  have hl : 0 ≤ logn N := Real.log_natCast_nonneg _
  have hA := mul_le_mul_of_nonneg_left h1 hl
  have hB := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*kappa Q by positivity)
  have hD := mul_le_mul_of_nonneg_left h3 hk.le
  rw [← abs_of_nonneg hl,← abs_mul,abs_of_nonneg hl] at hA
  rw [← abs_of_nonneg (show 0 ≤ 2*kappa Q by positivity),← abs_mul,abs_of_pos
    (by positivity : 0 < 2*kappa Q)] at hB
  rw [← abs_of_pos hk,← abs_mul,abs_of_pos hk] at hD
  rw [← hδ]
  have h4 := congrArg (fun x : ℝ => x*N*logn N) hr
  have h5 := congrArg (fun x : ℝ => x*kappa Q*D) hq
  rw [abs_le] at hA hB hD ⊢
  constructor <;> linarith only [hA.1,hA.2,hB.1,hB.2,hD.1,hD.2,h4,h5]

theorem diagonal_estimate {q : ℕ} [NeZero q] (grh : Goldbach.GRH) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, a.Coprime (2*q) →
      |((2*q).totient:ℝ)*diagonal N q a - (1/2+0.001)*N*logn N| ≤ ε*N*logn N := by
  have primes := progression_of_grh grh
  have hQ : 0 < 2*q := Nat.mul_pos (by decide) (NeZero.pos q)
  have hk := kappa_pos (2*q)
  let δ := ε/(1+3*kappa (2*q))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [prime_residue_whole hQ primes hδ,diagonal_error hQ primes hδ]
    with N h1 h2 a ha
  rw [diagonal_formula ha]
  exact assemble hQ (mul_div_cancel₀ _ (by positivity)) (h1 a ha) (h2 a ha).1 (h2 a ha).2

end K3.Correlation
end
