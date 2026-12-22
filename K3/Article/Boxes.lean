import K3.Distribution.DistributionStatement

/-! # Rectangular boxes in Lemma 9

A product neighborhood of the center contains a smaller cube, which
supplies a positive lower bound for its mass. For the upper constraints
on the factors we use a cube containing the whole box. -/

noncomputable section
open Filter Finset
open scoped Classical Topology
open K3.Pair.Triples K3.Pair.Factors
namespace K3.Pair.Rectangles

abbrev Sides := Set ℝ × Set ℝ × Set ℝ

def Around (s : Sides) (x : Space) :=
  s.1 ∈ 𝓝 x.1 ∧ s.2.1 ∈ 𝓝 x.2.1 ∧ s.2.2 ∈ 𝓝 x.2.2

def Inside (s : Sides) (x : Space) (ρ : ℝ) :=
  s.1 ⊆ Metric.ball x.1 ρ ∧ s.2.1 ⊆ Metric.ball x.2.1 ρ ∧ s.2.2 ⊆ Metric.ball x.2.2 ρ

def axis (N L : ℕ) (u : ℝ) (I : Set ℝ) :=
  (band N L u).filter (fun p => factorLog N p ∈ I)

def region (N L : ℕ) (u : ℝ) (s : Sides) :=
  axis N L u s.1 ×ˢ (axis N L u s.2.1 ×ˢ axis N L u s.2.2)

def price (N L : ℕ) (u : ℝ) (s : Sides) :=
  ∑ e ∈ region N L u s, rate e

def count (N Q a h : ℕ) (u : ℝ) (s : Sides) :=
  ∑ e ∈ region N (Q*h) u s, atom N Q a h e

variable {N L Q : ℕ} {u ρ : ℝ} {s : Sides} {x : Space}

theorem sub_axis {y : ℝ} {I : Set ℝ} (h : I ⊆ Metric.ball y ρ) :
    axis N L u I ⊆ column N L u ρ y :=
  fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,h (mem_filter.mp hp).2⟩

def selection (N L : ℕ) (u : ℝ) (h : Inside s x ρ) : Columns N L u ρ x :=
  ⟨_,_,_,sub_axis h.1,sub_axis h.2.1,sub_axis h.2.2⟩

theorem sub_box (hl : 0 < logn N) (hr : Small u ρ x) (h : Inside s x ρ) :
    region N L u s ⊆ Triples.box N L u ρ x := by
  rw [columns hl hr]
  exact product_subset_product (sub_axis h.1)
    (product_subset_product (sub_axis h.2.1) (sub_axis h.2.2))

theorem inner (hx : insideAt u x) (h : Around s x) :
    ∃ r : ℝ, Small u r x ∧ ∀ N L : ℕ, Triples.box N L u r x ⊆ region N L u s := by
  obtain ⟨r₁,h₁,ht⟩ := Metric.mem_nhds_iff.mp h.1
  obtain ⟨r₂,h₂,hv⟩ := Metric.mem_nhds_iff.mp h.2.1
  obtain ⟨r₃,h₃,hw⟩ := Metric.mem_nhds_iff.mp h.2.2
  obtain ⟨r,hr,he⟩ := ((small_box hx).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_min h₁ (lt_min h₂ h₃))))).exists
  have ha := lt_min_iff.mp he.2
  have hb := lt_min_iff.mp ha.2
  refine ⟨r,hr,?_⟩
  intro N L e he
  obtain ⟨h1,h2,h3,_,_,hg⟩ := box_mem he
  simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Triples.pos] at hg
  exact mem_product.mpr ⟨mem_filter.mpr ⟨h1,ht (hg.1.trans ha.1)⟩,
    mem_product.mpr ⟨mem_filter.mpr ⟨h2,hv (hg.2.1.trans hb.1)⟩,
      mem_filter.mpr ⟨h3,hw (hg.2.2.trans hb.2)⟩⟩⟩

theorem rate_pos {e : Index} (he : e ∈ region N L u s) : 0 ≤ rate e := by
  rw [region,mem_product,mem_product] at he
  have hp {p I} (h : p ∈ axis N L u I) :=
    (Rosser.primeRate_bounds (band_mem.mp (mem_filter.mp h).1).1).1
  exact mul_nonneg (hp he.1) (mul_nonneg (hp he.2.1) (hp he.2.2))

theorem price_lower (hQ : 0 < Q) (hu : 0 < u) (hx : insideAt u x) (h : Around s x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ a h, PairRange N Q a h →
      c ≤ price N (Q*h) u s := by
  obtain ⟨r,hr,ht⟩ := inner hx h
  have hx₃ := hu.trans hx.1
  have hx₂ := hx₃.trans hx.2.1
  have hx₁ := hx₂.trans hx.2.2.1
  have hc : 0 < (2*r)^3 * Triples.density x r :=
    mul_pos (pow_pos (mul_pos (by norm_num) hr.pos) _)
      (mul_pos (unit_pos hx₁ hr.pos hr.one) (mul_pos (unit_pos hx₂ hr.pos hr.one)
        (unit_pos hx₃ hr.pos hr.one)))
  refine ⟨_,hc,?_⟩
  filter_upwards [boxRate_lb hQ hu hr] with N hv a h ha
  exact (hv a h ha).trans
    (sum_le_sum_of_subset_of_nonneg (ht N _) (fun _ he _ => rate_pos he))

end K3.Pair.Rectangles
end
