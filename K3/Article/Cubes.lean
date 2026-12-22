import K3.Article.LemmaNine

/-! # Specialization of Lemma 9 to the cubes used for Buchstab's fourth sum -/

noncomputable section
open Filter Finset
open scoped Classical Topology
open K3.Pair.Triples K3.Pair.Factors
namespace K3.Pair.Rectangles

def cube (x : Space) (r : ℝ) : Sides :=
  (Metric.ball x.1 r,Metric.ball x.2.1 r,Metric.ball x.2.2 r)

theorem cube_eq {N : ℕ} (hl : 0 < logn N) {u ρ : ℝ} {x : Space}
    (hs : Small u ρ x) (L : ℕ) :
    region N L u (cube x ρ) = Triples.box N L u ρ x := by
  rw [columns hl hs]
  rfl

theorem approximate {N Q h : ℕ} {η k t : ℝ} (hQ : 0 < Q) (hl : 0 < logn N)
    (hs : 0 ≤ K3.series Q h) (ht : 0 < t) (he : t*(1-η) = k)
    (hm : (1-η)*N/Q.totient ≤ volume N Q)
    (u : ℝ) (s : Sides) :
    k * pairScale N Q h * price N (Q*h) u s ≤
      logn N^2 * (kappa Q*K3.series Q h / logn N * expected N Q h u s * t) := by
  have hpos : 0 ≤ kappa Q*K3.series Q h :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hs
  have hp : 0 ≤ price N (Q*h) u s := sum_nonneg fun _ hx => rate_pos hx
  have h1 := mul_le_mul_of_nonneg_left hm ht.le
  rw [← mul_div_assoc,← mul_assoc,he] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 hpos
  have eq : k*N/Q.totient * (kappa Q*K3.series Q h) = k*pairScale N Q h := by
    simpa only [one_mul,mul_one] using Rosser.main_identity (N:=N) (h:=h) hQ k 1
  rw [eq] at h2
  apply (mul_le_mul_of_nonneg_right h2 hp).trans_eq
  rw [volume_eq,expected]
  field_simp

theorem Statement.cubes {b : ℕ} (hb : 2 ≤ b) (h : Statement (2*primorialOdd b)) :
    Allocation (2*primorialOdd b) canonical := by
  intro u hu _ x hx _ k hk hk'
  obtain ⟨t,ht,ht'⟩ := exists_between hk'
  have ht0 := hk.trans ht
  have hv := hu.trans hx.1
  let ε := (canonical.f (exponent x)-t*x.2.2)/Pair.eulerFactor
  have he : 0 < ε := div_pos (sub_pos.mpr ((lt_div_iff₀ hv).mp ht')) euler_pos
  have heq : (canonical.f (exponent x)-ε*Pair.eulerFactor)/x.2.2 = t := by
    rw [show ε*Pair.eulerFactor = _ from div_mul_cancel₀ _ euler_pos.ne',
      sub_sub_cancel,mul_div_cancel_right₀ _ hv.ne']
  let η := (t-k)/t
  have hη : 0 < η := div_pos (sub_pos.mpr ht) ht0
  have hke : t*(1-η) = k := by unfold η; field_simp; ring
  obtain ⟨ρ,hr,hh⟩ := h u hu x hx ε he
  filter_upwards [small_box hx,eventually_mem_set.mpr (Ioo_mem_nhdsGT hr.pos)] with r hs hr'
  have h1 : Around (cube x r) x :=
    ⟨Metric.ball_mem_nhds _ hs.pos,Metric.ball_mem_nhds _ hs.pos,Metric.ball_mem_nhds _ hs.pos⟩
  have h2 : Inside (cube x r) x ρ :=
    ⟨Metric.ball_subset_ball hr'.2.le,Metric.ball_subset_ball hr'.2.le,
      Metric.ball_subset_ball hr'.2.le⟩
  let Q := 2*primorialOdd b
  have hQ : 0 < Q := Nat.mul_pos (by decide) (primorialOdd_pos _)
  filter_upwards [hh _ h1 h2,volume_lb hη,logn_pos] with N h3 h4 hl a j ha
  have h5 := h3 a j ha
  rw [heq] at h5
  have h6 := (approximate hQ hl (series_nonnegative hb j) ht0 hke (h4 Q) u (cube x r)).trans
    (mul_le_mul_of_nonneg_left h5 (sq_nonneg _))
  simpa only [price,count,cube_eq hl hs,boxRate,localized] using h6

end K3.Pair.Rectangles
end
