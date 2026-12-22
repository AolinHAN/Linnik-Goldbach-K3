import K3.Distribution.RightBands
import K3.Distribution.FixedProgression

/-! # From the two right factors to the dispersion rows

For each of the two bands a single convolution works for every outer
modulus. Both squarefreeness and coprimality are checked on its support. -/

noncomputable section
open Finset Goldbach.Dyadic2k.HighModulus WangS1
open Wang2.Pack (Weight save)
open scoped Classical
namespace K3.Pair.Factors

def rows (H R : ℕ) (Y Z : Bag) (b c : ℕ → ℝ) : MR.Rows :=
  fun _ d m => if d = 1 ∧ m ∈ r4Rs H R then coefficients Y Z b c m else 0

@[simp] theorem rows_eval {H R m : ℕ} (Y Z : Bag) (b c : ℕ → ℝ) (q : ℕ)
    (hm : m ∈ r4Rs H R) : rows H R Y Z b c q 1 m = (coefficients Y Z b c m:ℂ) :=
  ite_eq_left ⟨rfl,hm⟩

variable {N H M U J R A K : ℕ} {x : MR.Shell} {W u v t : ℝ}
  {X Y Z : Bag} {b c : ℕ → ℝ}

theorem rows_selected (s : MR.Site r6η H x)
    (hy : Piece N x.L W u A Y) (hz : Piece N x.L W v K Z)
    (hsf : ∀ z ∈ Z, Squarefree z) (hw : (ablRoughPrimeBound (H:ℝ):ℝ) < W)
    (hb : ∀ y ∈ Y, |b y| ≤ 1) (hc : ∀ z ∈ Z, |c z| ≤ 1) (R : ℕ) (X : Bag) :
    MR.Selected H R A K x X (rows H R Y Z b c) := by
  let ell := rows H R Y Z b c 0
  have hshape : MR.Split H R A K x ell := by
    let y : BB.Rates.Shape H 0 R A K ell := {
      a := restrictTo Y b
      b := restrictTo Z c
      c := fun n => by simpa only [pow_zero] using restrictTo_small hb n
      d := fun n => by simpa only [pow_zero] using restrictTo_small hc n
      s := fun _ h => hy.rough hw (restrictTo_mem h)
      t := fun _ h => hz.rough hw (restrictTo_mem h)
      w := hy.inBox
      v := hz.inBox
      conv := fun m hm => rows_eval _ _ _ _ _ hm }
    refine ⟨y,fun z h => hsf _ (restrictTo_mem h),?_,?_⟩
    · intro z h
      exact (hz.1 _ (restrictTo_mem h)).2.1.symm
    · intro r h
      exact (hy.1 _ (restrictTo_mem h)).2.1.symm
  refine ⟨{(0,0)},fun _ => (0,0),fun _ => ell,?_,fun _ _ => mem_singleton_self _,
    fun _ _ => rfl,fun _ _ => hshape⟩
  rw [card_singleton,Nat.cast_one]
  exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ H from (by have := s.big;omega))) (by norm_num)

theorem rows_family (s : MR.Site r6η H x) (fit : MR.Params r6η H M U J R A K)
    (hx : Piece N (x.modulus*x.L) 0 t J X)
    (hy : Piece N x.L W u A Y) (hz : Piece N x.L W v K Z)
    (hb : ∀ y ∈ Y, |b y| ≤ 1) (hc : ∀ z ∈ Z, |c z| ≤ 1) :
    MR.Family H J R x X (rows H R Y Z b c) := by
  have hu : U ≤ H := (Nat.le_mul_of_pos_left U fit.fit.mp).trans fit.fit.mu
  have hH : H ≤ H^10 := Nat.le_self_pow (by decide) H
  refine ⟨fun _ h => hx.2 h,?_,?_,?_⟩
  · intro q hq
    have hq' := (mem_Ico.mp (hx.2 hq)).2.le
    exact (s.unit _ (hx.1 _ hq).1 (hq'.trans (fit.scale.qsmall.trans (hu.trans hH)))).mpr
      (Nat.coprime_mul_iff_right.mp (hx.1 _ hq).2.1).2.symm
  · intro q _ d r hr
    have h : d = 1 ∧ r ∈ r4Rs H R := by_contra fun he => hr (ite_eq_right he)
    obtain ⟨hr₁,_,hr₂⟩ := r4_zero_r_range h.2
    have hh : coefficients Y Z b c r ≠ 0 := by
      intro e
      exact hr (by rw [rows,ite_eq_left h,e,Complex.ofReal_zero])
    exact (s.unit _ hr₁ (hr₂.trans (fit.scale.cap.trans hH))).mpr
      (coefficients_coprime hy hz hh).symm
  · intro q _ r hr
    rw [rows_eval _ _ _ _ _ hr,Complex.norm_real,Real.norm_eq_abs]
    exact coefficients_le hb hc r

/-- The dispersion estimate needed after selecting a residue of the short variable. -/
def RowEstimate (H M U p : ℕ) (x : MR.Shell) (B α : Weight) : Prop :=
  ∀ J R A K : ℕ, MR.Params r6η H M U J R A K →
  ∀ (X : Bag) (v : MR.Rows), MR.Family H J R x X v → MR.Selected H R A K x X v →
  (∀ q ∈ X, q.Coprime x.modulus) →
  MR.cellCost H R X v (fun d => MR.centered H x.J d (α*B)) ≤ save H p

variable {p : ℕ} {B α : Weight}

theorem band_cost (s : MR.Site r6η H x) (fit : MR.Params r6η H M U J R A K)
    (h : RowEstimate H M U p x B α) (hx : Piece N (x.modulus*x.L) 0 t J X)
    (hy : Piece N x.L W u A Y) (hz : Piece N x.L W v K Z)
    (hsf : ∀ z ∈ Z, Squarefree z) (hw : (ablRoughPrimeBound (H:ℝ):ℝ) < W)
    (hb : ∀ y ∈ Y, |b y| ≤ 1) (hc : ∀ z ∈ Z, |c z| ≤ 1) :
    ∑ q ∈ X, (q.divisors.card:ℝ)^2 *
        ‖bandSum H R Y Z b c (fun d => MR.centered H x.J d (α*B)) q‖ ≤ save H p := by
  have ht := h J R A K fit X _ (rows_family s fit hx hy hz hb hc)
    (rows_selected s hy hz hsf hw hb hc R X) (fun q hq =>
      (Nat.coprime_mul_iff_right.mp (hx.1 _ hq).2.1).1)
  refine le_trans (le_of_eq ?_) ht
  exact sum_congr rfl fun q _ => congrArg (fun z : ℂ => (q.divisors.card:ℝ)^2 * ‖z‖)
    (sum_congr rfl fun r hr => by rw [rows_eval _ _ _ _ _ hr])

/-- The weighted sum of absolute values in (A.6). The two inner factors
need only be coprime to the shift. -/
theorem weighted_rows [R6Large H] (s : MR.Site r6η H x)
    (he : Even x.L) (h : RowEstimate H M U p x B α)
    (hx : Piece N (x.modulus*x.L) 0 t J X)
    (hy : Piece N x.L W u A Y) (hz : Piece N x.L W v K Z)
    (hsf : ∀ z ∈ Z, Squarefree z) (hw : (ablRoughPrimeBound (H:ℝ):ℝ) < W)
    (hak : ∃ i : ℕ, A*K = 2^i) (hs : Lengths H M U J A K)
    (hb : ∀ y ∈ Y, |b y| ≤ 1) (hc : ∀ z ∈ Z, |c z| ≤ 1) :
    ∑ q ∈ X, (q.divisors.card:ℝ)^2 *
      ‖∑ y ∈ Y, ∑ z ∈ Z, (b y:ℂ)*(c z:ℂ)*(MR.centered H x.J (q*y*z) (α*B):ℂ)‖ ≤
      2*save H p := by
  let f (d) := MR.centered H x.J d (α*B)
  have cost (R : ℕ) (h₁ : A*K ≤ R) (h₂ : R ≤ 2*(A*K)) :=
    band_cost s (fit_parameters (hs.band h₁ h₂)) h hx hy hz hsf hw hb hc
  have hi : A*K ≤ 2*(A*K) := by omega
  rw [two_mul]
  refine le_trans ?_ (add_le_add (cost _ le_rfl hi) (cost _ hi le_rfl))
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  have e := two_bands hy hz hw he hak (fun _ => 1) b c f q
  simp only [one_mul] at e
  rw [e,←mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le ..) (sq_nonneg _)

theorem Piece.drop_left {L D : ℕ} (h : Piece N (D*L) W u A Y) : Piece N L W u A Y :=
  ⟨fun n hn => ⟨(h.1 _ hn).1,(Nat.coprime_mul_iff_right.mp (h.1 _ hn).2.1).2,
    (h.1 _ hn).2.2⟩,h.2⟩

theorem bilinear_box [R6Large H] (s : MR.Site r6η H x)
    (he : Even x.L) (h : RowEstimate H M U p x B α)
    (hx : Piece N (x.modulus*x.L) 0 t J X)
    (hy : Piece N (x.modulus*x.L) W u A Y) (hz : Piece N (x.modulus*x.L) W v K Z)
    (hsf : ∀ z ∈ Z, Squarefree z) (hw : (ablRoughPrimeBound (H:ℝ):ℝ) < W)
    (hak : ∃ i : ℕ, A*K = 2^i) (hs : Lengths H M U J A K) :
    RealTest X Y Z (fun d => MR.centered H x.J d (α*B)) (2*save H p) := by
  intro a b c ha hb hc
  have hwgt := weighted_rows s he h hx hy.drop_left hz.drop_left hsf hw hak hs hb hc
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_) hwgt)
  intro q iq
  have hq : 1 ≤ (q.divisors.card:ℝ) := by
    exact_mod_cast card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (hx.1 _ iq).1.ne'⟩
  simp only [mul_assoc,← mul_sum]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((ha q iq).trans (one_le_pow₀ hq)) (norm_nonneg _)

end K3.Pair.Factors
end
