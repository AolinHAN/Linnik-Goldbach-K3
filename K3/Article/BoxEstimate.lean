import K3.Article.Boxes
import K3.Sieve.SieveLimit

/-! # The distribution remainder for a fixed product of three intervals -/

noncomputable section
open Filter Finset
open scoped Classical Topology
open K3.Pair.Triples K3.Pair.Factors
namespace K3.Pair.Rectangles

variable {Q b : ℕ} {x : Space} {s : Sides} {u ρ σ δ w k : ℝ}

def error (N Q a h : ℕ) (x : Space) (s : Sides) (u ρ σ δ w : ℝ) (i j : Bool) :=
  ∑ e ∈ region N (Q*h) u s,
    Triples.term N (Q*h) (x.2.2+ρ) w (power N (σ*(x.2.2+ρ))) (power N δ) e i j
      (Triples.defect N Q a h)

theorem error_bound (hd : PrimeLaw Q) (hu : 0 < u)
    (hr : Small u ρ x) (hv : Room x ρ σ δ) (ht : Inside s x ρ)
    (hw : 0 < w) (hw' : w < u) (hw'' : 2*w < δ)
    (i j : Bool) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a h, PairRange N Q a h →
      |error N Q a h x s u ρ σ δ w i j| ≤ ε*N := by
  filter_upwards [hd w hw (7*⌈1/w⌉₊) ε he,eventually_gt_atTop 1,
    logn_top.eventually (eventually_ge_atTop 7)] with N hg hn hl a h ha
  let D := selection N (Q*h) u ht
  have eq : fullWeight D σ δ w i j (fun d => Triples.defect N Q a h d) =
      (error N Q a h x s u ρ σ δ w i j:ℂ) := by
    have ed : D.product = region N (Q*h) u s := rfl
    simp only [fullWeight,independent,smallPart,grouped_sum,ed,error,Triples.term,
      Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,mul_assoc]
    rw [sum_comm (s:=region N (Q*h) u s)]
    exact sum_congr rfl fun _ _ => sum_comm
  have h1 := hg a h ⟨ha.pos,ha.even,ha.small,ha.first⟩ _
    (full_factorization hn hl hu hr hv hw hw' hw'' D i j)
  rwa [eq,Complex.norm_real,Real.norm_eq_abs] at h1

theorem total {N a h : ℕ} (hr : Small u ρ x) (ht : Inside s x ρ)
    (hw : w < u) (hn : 0 < N) (hl : 0 < logn N)
    (hm : ∀ L, Q*h ∣ L → k * pairScale N Q h ≤ logn N * volume N Q *
      Triples.combined N L (x.2.2+ρ) w (power N (σ*(x.2.2+ρ))) (power N δ) Rosser.primeRate) :
    k * pairScale N Q h * price N (Q*h) u s +
      (error N Q a h x s u ρ σ δ w false true - (error N Q a h x s u ρ σ δ w true true -
        error N Q a h x s u ρ σ δ w true false)) ≤ logn N^2 * count N Q a h u s := by
  have hy : w ≤ x.2.2+ρ := by linarith only [hw,hr.lo,hr.pos]
  simp only [price,error,count,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  have ht' := sub_box hl hr ht he
  exact test_lower ht' (placed hn hl hr hw ht') hy hn hm

theorem lower (hb : 2 ≤ b) (hd : PrimeLaw (2*primorialOdd b))
    (hu : 0 < u) (hx : insideAt u x) (hs : 2 < exponent x)
    (hk : 0 < k) (hk' : k < canonical.f (exponent x)/x.2.2) :
    let Q := 2*primorialOdd b
    ∃ ρ : ℝ, Small u ρ x ∧ ∀ s, Around s x → Inside s x ρ →
      ∀ᶠ N : ℕ in atTop, ∀ a h, PairRange N Q a h →
        k * pairScale N Q h * price N (Q*h) u s ≤ logn N^2 * count N Q a h u s := by
  intro Q
  have hQ : 0 < Q := Nat.mul_pos (by decide) (primorialOdd_pos _)
  obtain ⟨l,hl,hl'⟩ := exists_between hk'
  obtain ⟨σ,δ,hσ⟩ := parameters (P:=canonical) hu hx hs hl'
  obtain ⟨ρ,hr,hv,hlevel⟩ := hσ.exists
  have hy : u ≤ x.2.2+ρ := by linarith only [hr.lo,hr.pos]
  obtain ⟨w,hw,hw',hw'',hm⟩ :=
    main_lower hb ordinary_sieve hv.levelPos.le hu hy hv.margin (hk.trans hl) hlevel
  refine ⟨ρ,hr,?_⟩
  intro s h ht
  obtain ⟨c,hc,hp⟩ := price_lower hQ hu hx h
  have hgap := sub_pos.mpr hl
  let η := (l-k)*c/(6*Q)
  have hη : 0 < η := by unfold η; positivity
  have herr := fun i j => error_bound hd hu hr hv ht hw hw' hw'' i j hη
  filter_upwards [hm,hp,herr false true,herr true false,herr true true,
    eventually_gt_atTop 0,logn_pos] with N h₀ ht' h1 h2 h3 hn hg a r ha
  have h4 : 3*(η*N) ≤ (l-k) * pairScale N Q r * price N (Q*r) u s := by
    rw [show 3*(η*N) = (l-k)*((N:ℝ)/(2*Q))*c by unfold η;field_simp;ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pairScale_lower hb ha.pos N) hgap.le)
      (ht' a r ha) hc.le (mul_pos hgap (Triples.scale_pos hb hn ha)).le
  have h5 := total (a:=a) hr ht hw' hn hg (h₀ a r ha)
  linarith only [h4,h5,(abs_le.mp (h1 a r ha)).1,(abs_le.mp (h2 a r ha)).1,
    (abs_le.mp (h3 a r ha)).2]

end K3.Pair.Rectangles
end
