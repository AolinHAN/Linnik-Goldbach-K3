import K3.Distribution.SeparatedRows

/-! # Large moduli in a fixed class

The trilinear test costs twelve logarithms for normalization and
subdivision and one for the product cutoff. The common exponent in
the final estimate is independent of the shift and the class. -/

noncomputable section
open Finset Filter Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight save)
open BB.Blocks (save_nonneg sum_save dyadic logs)
open scoped Classical
namespace K3.Pair.Factors

variable {N H M U Q k p : ℕ} {w : ℝ} {x : MR.Shell} {B α : Weight}

def Fixed (Q : ℕ) (w : ℝ) (k H : ℕ) (x : MR.Shell) :=
  x.modulus = Q ∧ Admissible w k H x

/-- Quantified version of the logarithmic losses in (A.8). -/
theorem logarithmic_cost (p k : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ N : ℕ, Close N H →
      logn N^k * (cap N 12 * (400 * logn N * (2*save H (p+(k+14))))) ≤ save H p := by
  let C : ℝ := 800*3^12
  filter_upwards [logn_top.eventually_ge_atTop (C*2^(k+13))] with H hl N hc
  have he : C * logn N^(k+13) ≤ logn H^(k+14) := by
    have hlo := Real.log_natCast_nonneg N
    have hi : logn N ≤ 2*logn H := by linarith only [hc.hi,hc.pos]
    have h₁ : 0 ≤ C := by unfold C; positivity
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo hi (k+13)) h₁).trans
    rw [mul_pow,← mul_assoc,pow_succ (logn H) (k+13),mul_comm (logn H^(k+13))]
    exact mul_le_mul_of_nonneg_right hl (pow_nonneg hc.pos.le _)
  have hsave := mul_le_mul_of_nonneg_right he (save_nonneg H (p+(k+14)))
  rw [BB.Blocks.save_scale hc.pos] at hsave
  refine le_trans (le_of_eq ?_) hsave
  unfold C cap
  rw [pow_add (logn N)]
  ring

theorem medium_class [R6Large H] (s : MR.Site r6η H x) (hx : Admissible w k H x)
    (hr : MR.Rect H M U x B α)
    (ht : (ablRoughPrimeBound (H:ℝ):ℝ) < power H (w/2)) (hw : 0 < w)
    (hrow : RowEstimate H M U (p+(k+14)) x B α)
    (hcost : ∀ N : ℕ, Close N H →
      logn N^k * (cap N 12 * (400 * logn N * (2*save H (p+(k+14))))) ≤ save H p) :
    |MR.rawAction H x (α*B)| ≤ save H p := by
  obtain ⟨N,hc,hl,hform⟩ := hx.factor
  refine le_trans ?_ (hcost N hc)
  have hn := Nat.zero_lt_of_lt hc.big
  have hp := save_nonneg H (p+(k+14))
  have hn' := zero_lt_one.trans_le hl
  refine hform (r6Log H U) ⟨by linarith only [hr.nlo],by linarith only [hr.nhi]⟩
    (fun d => MR.centered H x.J d (α*B)) _ (by positivity) ?_
  intro t u v hs i j l X Y Z hX hY hZ hf ha a b c hu hv hz
  have hlen := moving_sizes hc hr.ml hr.phys.upper (lt_of_lt_of_le (by decide : 0 < 4) hr.phys.short)
    hr.nlo hr.nhi hs hX hY hZ ha (by positivity) (by positivity) (by positivity)
  exact (bilinear_box s hx.parity hrow hX hY hZ hf (rough_cutoff hw hc ht)
    ⟨j+l,(pow_add _ _ _).symm⟩ hlen).sharp hc.big hl (by positivity)
      (hX.1.bound hn (by linarith only [hs.size,hs.middle,hs.right]))
      (hY.1.bound hn (by linarith only [hs.size,hs.left,hs.right]))
      (hZ.1.bound hn (by linarith only [hs.size,hs.left,hs.middle])) a b c hu hv hz

/-- The rows only require the size of Q, the unrestricted variance
estimate and the actual rectangle after selecting the class. -/
def OnClasses :=
  ∀ p : ℕ, ∃ u : ℕ, ∀ᶠ j : ℕ in atTop, let H := (2^j:ℕ)
    ∀ (x : MR.Shell), MR.Site r6η H x → 0 < x.modulus → (x.modulus:ℝ) ≤ power H r6η →
    ∀ (M U : ℕ) (B α : Weight), JointTenth.Variance.Budget 1 u H U α →
    ∀ c ∈ classes x.modulus, MR.Rect H M U x B (shortClass x.modulus c α) →
      RowEstimate H M U p x B (shortClass x.modulus c α)

/-- Pass from a prescribed class for the short factor to the single condition on mn. -/
theorem medium_distribution (Q : ℕ) (hw : 0 < w) (rows : OnClasses) :
    MR.MediumBound r6η (Fixed Q w k) := by
  intro p
  obtain ⟨u,hu⟩ := rows ((p+1)+(k+14))
  refine ⟨u,?_⟩
  filter_upwards [hu,dyadic.eventually r6_large,dyadic.eventually (cutoff_small hw),
    dyadic.eventually (logarithmic_cost (p+1) k), logs.eventually_ge_atTop (Q:ℝ),
    logs.eventually_ge_atTop 1] with j hr hH hs hc hq hl H x s hx M U B α h hb
  have : R6Large H := hH
  rw [split_at_fixed_class hx.2.positive hx.2.progress]
  have hcard : ((classes x.modulus).card:ℝ) ≤ Real.log H ^ 1 := by
    rw [pow_one,hx.1]
    exact (Nat.cast_le.mpr (classes_card Q)).trans hq
  exact sum_save _ _ (zero_lt_one.trans_le hl) hcard (fun c he =>
    medium_class s hx.2 (class_rect h c) hs hw
      (hr x s hx.2.positive hx.2.small M U _ _ hb c he (class_rect h c)) hc)

end K3.Pair.Factors
end
