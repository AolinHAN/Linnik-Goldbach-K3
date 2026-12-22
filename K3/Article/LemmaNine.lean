import K3.Article.BoxEstimate

/-! # The normalization of the lower bound in Lemma 9

The small positive parameter ε in the statement is measured before
multiplication by exp(-γ), as in the braces in the paper. -/

noncomputable section
open Filter Finset
open scoped Classical Topology
open K3.Pair.Triples K3.Pair.Factors
namespace K3.Pair.Rectangles

/-- The quantity X_ℬ of Appendix A. -/
def expected (N Q h : ℕ) (u : ℝ) (s : Sides) :=
  sigmaI N / (Q.totient:ℝ) * price N (Q*h) u s

theorem expected_nonneg (N Q h : ℕ) (u : ℝ) (s : Sides) : 0 ≤ expected N Q h u s :=
  mul_nonneg (div_nonneg (sum_nonneg fun _ _ => div_nonneg zero_le_one
    (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)) (sum_nonneg fun _ he => rate_pos he)

theorem volume_eq (N Q : ℕ) :
    volume N Q = logn N * sigmaI N / (Q.totient:ℝ) := by
  simp [volume,primeLength,logRatio,sigmaI,mul_sum,div_eq_mul_inv]

theorem restore {N Q h : ℕ} {η k t : ℝ} (hQ : 0 < Q) (hl : 0 < logn N)
    (hs : 0 ≤ K3.series Q h) (ht : 0 < t) (hsave : t*(1+η) ≤ k)
    (hm : volume N Q ≤ (1+η)*N/Q.totient)
    (u : ℝ) (s : Sides) :
    logn N^2 * (kappa Q*K3.series Q h / logn N * expected N Q h u s * t) ≤
      k * pairScale N Q h * price N (Q*h) u s := by
  have hpos : 0 ≤ kappa Q*K3.series Q h :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hs
  have hp : 0 ≤ price N (Q*h) u s := sum_nonneg fun _ he => rate_pos he
  have h1 : t * volume N Q ≤ k*N/Q.totient := by
    apply (mul_le_mul_of_nonneg_left hm ht.le).trans
    rw [← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsave
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right h1 hpos
  have eq : k*N/Q.totient * (kappa Q*K3.series Q h) = k*pairScale N Q h := by
    simpa only [one_mul,mul_one] using Rosser.main_identity (N:=N) (h:=h) hQ k 1
  rw [eq] at h2
  apply le_trans _ (mul_le_mul_of_nonneg_right h2 hp)
  rw [volume_eq,expected]
  exact le_of_eq (by field_simp)

variable {b : ℕ} {x : Space} {u t : ℝ}

theorem lower_expected (hb : 2 ≤ b) (hd : PrimeLaw (2*primorialOdd b))
    (hu : 0 < u) (hx : insideAt u x) (ht : t < canonical.f (exponent x)/x.2.2) :
    let Q := 2*primorialOdd b
    ∃ ρ : ℝ, Small u ρ x ∧ ∀ s, Around s x → Inside s x ρ →
      ∀ᶠ N : ℕ in atTop, ∀ a h, PairRange N Q a h →
        kappa Q*K3.series Q h/logn N * expected N Q h u s * t ≤ count N Q a h u s := by
  intro Q
  have hQ : 0 < Q := Nat.mul_pos (by decide) (primorialOdd_pos _)
  by_cases hp : 0 < t
  · have hs : 2 < exponent x := by
      by_contra! h
      rw [canonical.firstf _ h,zero_div] at ht
      exact hp.not_gt ht
    obtain ⟨k,hk,hk'⟩ := exists_between ht
    obtain ⟨ρ,hr,hh⟩ := lower hb hd hu hx hs (hp.trans hk) hk'
    refine ⟨ρ,hr,?_⟩
    intro s h hi
    let η := (k-t)/t
    have he : 0 < η := div_pos (sub_pos.mpr hk) hp
    have heq : t*(1+η) = k := by unfold η; field_simp; ring
    filter_upwards [hh s h hi,volume_bound he,logn_pos] with N hc hv hl a r ha
    apply le_of_mul_le_mul_left _ (pow_pos hl 2)
    exact (restore hQ hl (series_nonnegative hb r) hp heq.le (hv Q) u s).trans (hc a r ha)
  · obtain ⟨ρ,hr⟩ := (small_box hx).exists
    refine ⟨ρ,hr,fun s _ _ => Eventually.of_forall ?_⟩
    intro N a h _
    have hpos : 0 ≤ kappa Q*K3.series Q h / logn N :=
      div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (series_nonnegative hb h)) (Real.log_natCast_nonneg _)
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hpos (expected_nonneg ..))
      (le_of_not_gt hp)).trans (sum_nonneg fun _ _ => atom_nonneg ..)

/-- Product neighborhoods include every open rectangular box about x.
The N threshold may depend on its three sides and on ε. -/
def Statement (Q : ℕ) :=
  ∀ u : ℝ, 0 < u → ∀ x : Space, insideAt u x → ∀ ε : ℝ, 0 < ε →
    ∃ ρ : ℝ, Small u ρ x ∧ ∀ s, Around s x → Inside s x ρ →
      ∀ᶠ N : ℕ in atTop, ∀ a h, PairRange N Q a h →
        kappa Q*K3.series Q h/logn N * expected N Q h u s *
          ((canonical.f (exponent x) - ε * Pair.eulerFactor) / x.2.2) ≤ count N Q a h u s

theorem of_distribution (hb : 2 ≤ b) (hd : DistributionStatement (2*primorialOdd b)) :
    Statement (2*primorialOdd b) := by
  intro u hu x hx ε he
  apply lower_expected hb ((primeLaw_iff _).mpr hd) hu hx
  exact div_lt_div_of_pos_right (sub_lt_self _ (mul_pos he euler_pos)) (hu.trans hx.1)

end K3.Pair.Rectangles
end
