import K3.PrimePairs.FirstThreeTerms
import K3.PrimePairs.Triples

/-! # Lower sieve with three prescribed prime factors -/

/-! Exact separation of the missing Euler factors. This gives a
lower estimate uniform in h, including when h has prime divisors
above the sifting limit. -/
noncomputable section
open Finset Filter K3.Rosser
open scoped Topology
namespace K3.Pair.Triples

def omitted (L : ℕ) := L.primeFactors.filter (2 < ·)
def remainder (L Y : ℕ) := (omitted L).filter (Y < ·)

theorem omit_split {L : ℕ} (hl : 0 < L) (Y : ℕ) :
    densityProduct ((omitted L).filter (· ≤ Y)) primeRate * Rosser.V L Y = Rosser.V 1 Y := by
  have h1 : (primes 1 Y).filter (fun p => p ∣ L) = (omitted L).filter (· ≤ Y) := by
    ext p
    simp only [mem_filter,full_mem,omitted,Nat.mem_primeFactors]
    have hne := hl.ne'
    tauto
  have h2 : (primes 1 Y).filter (fun p => ¬p ∣ L) = primes L Y := by
    ext p
    rw [mem_filter,full_mem,primes_mem]
    tauto
  rw [← h1,Rosser.V,Rosser.V,← h2]
  exact prod_filter_mul_prod_filter_not (primes 1 Y) (fun p => p ∣ L) _

theorem omit_large {L : ℕ} (hl : 0 < L) {Y : ℕ} (hy : L ≤ Y) :
    densityProduct (omitted L) primeRate * Rosser.V L Y = Rosser.V 1 Y := by
  have ht := omit_split hl Y
  have h : ∀ p ∈ omitted L, p ≤ Y := fun p hp =>
    (Nat.le_of_dvd hl (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)).trans hy
  rw [filter_true_of_mem h] at ht
  exact ht

theorem omit_all {b h : ℕ} (hb : 2 ≤ b) (hh : 0 < h) :
    twinBase = kappa (2*primorialOdd b)*series (2*primorialOdd b) h *
      densityProduct (omitted (2*primorialOdd b*h)) primeRate := by
  have hl := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (primorialOdd_pos b)) hh
  apply tendsto_nhds_unique ((base_limit (show 2 ≤ 2 from le_rfl)).const_mul 2)
  apply (((partial_series hb hh.ne').const_mul _).mul_const _).congr'
  filter_upwards [eventually_ge_atTop b,eventually_ge_atTop (2*primorialOdd b*h)] with Y hy hY
  apply mul_right_cancel₀ (V_pos (2*primorialOdd b*h) Y).ne'
  rw [mul_assoc,omit_large hl hY]
  exact (V_identity hb h hy).symm

theorem exact_factor {b h : ℕ} (hb : 2 ≤ b) (hh : 0 < h) (N : ℕ) (y : ℝ) :
    bandFactor N (2*primorialOdd b*h) y =
      densityProduct (remainder (2*primorialOdd b*h) (cut N y)) primeRate *
      (kappa (2*primorialOdd b)*series (2*primorialOdd b) h) := by
  have hl := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (primorialOdd_pos b)) hh
  have hprod (L Y : ℕ) :
      densityProduct (omitted L) primeRate = densityProduct ((omitted L).filter (· ≤ Y)) primeRate *
        densityProduct (remainder L Y) primeRate := by
    rw [densityProduct,densityProduct,densityProduct,remainder,
      ← prod_filter_mul_prod_filter_not (omitted L) (· ≤ Y)]
    simp only [not_le]
  rw [bandFactor,div_eq_iff (V_pos _ _).ne',omit_all hb hh,hprod _ (cut N y),
    ← omit_split hl (cut N y)]
  ring

end K3.Pair.Triples
end

noncomputable section
open Finset Filter K3.Rosser
open scoped Topology
namespace K3.Pair.Triples

theorem union_bound {s : Finset ℕ} (hs : ∀ p ∈ s, 2 < p) :
    1-∑ p ∈ s, primeRate p ≤ densityProduct s primeRate := by
  induction s using Finset.induction_on with
  | empty => simp [densityProduct]
  | @insert p s hp ih =>
    have h := primeRate_bounds (hs p (mem_insert_self _ _))
    have ht : ∀ p ∈ s, 2 < p := fun _ h => hs _ (mem_insert_of_mem h)
    have hm := mul_le_mul_of_nonneg_left (ih ht) (sub_pos.mpr h.2).le
    rw [densityProduct,prod_insert hp,sum_insert hp]
    apply le_trans _ hm
    have h0 : 0 ≤ ∑ p ∈ s, primeRate p := sum_nonneg fun _ ha => (primeRate_bounds (ht _ ha)).1
    linarith only [mul_nonneg h.1 h0]

theorem remainder_bound {Q : ℕ} (hq : 0 < Q) {y η : ℝ} (hy : 0 < y) (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ a h, PairRange N Q a h →
      1-η ≤ densityProduct (remainder (Q*h) (cut N y)) primeRate := by
  let δ := η*y/2
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [(power_top hy).eventually (eventually_ge_atTop (1+1/δ)),
    eventually_ge_atTop Q,logn_top.eventually (eventually_ge_atTop 1)]
    with N hN hn hl
  intro a h hr
  let s := remainder (Q*h) (cut N y)
  have hsub : s ⊆ (Q*h).primeFactors :=
    fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
  have ht (p : ℕ) (hp : p ∈ s) : 2 < p :=
    (mem_filter.mp (mem_filter.mp hp).1).2
  apply le_trans _ (union_bound ht)
  apply sub_le_sub_left
  have htop := (prime_logs (Nat.mul_pos hq hr.pos) hsub).trans (shift_logs hq hn hl hr)
  have h1 := zero_lt_one.trans_le hl
  have h2 := hq.trans_le hn
  apply le_of_mul_le_mul_right _ (mul_pos hy h1)
  calc
    _ ≤ δ * ∑ p ∈ s, logn p := by
      rw [sum_mul,mul_sum]
      apply sum_le_sum
      intro p hp
      have hn' : cut N y < p := (mem_filter.mp hp).2
      have hlo : power N y ≤ p := Nat.ceil_le.mp (by unfold cut at hn';omega)
      have hlt : 1 < (p:ℝ) := by exact_mod_cast one_lt_two.trans (ht p hp)
      have hb : primeRate p ≤ δ := by
        rw [primeRate,div_le_iff₀ (sub_pos.mpr hlt),mul_comm,← div_le_iff₀ hδ]
        linarith only [hN,hlo]
      have hp' := (Nat.prime_of_mem_primeFactors (hsub hp)).pos
      have ht' := (le_div_iff₀ h1).mp ((Slice.log_lower h2 h1 p y hp').mpr hlo)
      exact mul_le_mul hb ht' (mul_pos hy h1).le hδ.le
    _ ≤ δ * (2*logn N) := mul_le_mul_of_nonneg_left htop hδ.le
    _ = η * (y*logn N) := by unfold δ;ring

theorem volume_lb {η : ℝ} (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ, (1-η)*N/Q.totient ≤ volume N Q := by
  filter_upwards [lengths_normal,drift_limit.eventually (gt_mem_nhds he)] with N h ht
  intro Q
  have hv := (abs_le.mp (h 0 N ⟨Nat.zero_le _,le_rfl,by simp⟩).2.2.2).1
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [hv,mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α:=ℝ) N)]

theorem mainScale_lb {b : ℕ} (hb : 2 ≤ b) {y η : ℝ} (hy : 0 < y) (he : 0 < η)
    (he' : η < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ a h, PairRange N (2*primorialOdd b) a h →
      (1-η)^2 * pairScale N (2*primorialOdd b) h ≤ mainScale N (2*primorialOdd b) h y := by
  have hq := Nat.mul_pos (by decide : 0 < 2) (primorialOdd_pos b)
  let _ : NeZero (2*primorialOdd b) := ⟨hq.ne'⟩
  filter_upwards [volume_lb he,remainder_bound hq hy he] with N hv ht
  intro a h hr
  have hs := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (series_lower hb hr.pos)
  have hk : 0 < kappa (2*primorialOdd b) := kappa_pos _
  rw [sq,← main_identity hq,mainScale]
  refine mul_le_mul (hv _) ?_ (by have := sub_pos.mpr he'; positivity) (volume_nonneg _ _)
  rw [exact_factor hb hr.pos]
  exact mul_le_mul_of_nonneg_right (ht a h hr) (mul_pos hk hs).le

end K3.Pair.Triples
end

/-! Two disjoint sieves. The lower vector inequality uses three
tensor products of ordinary Rosser weights. It needs no absolute
sum over the larger divisors. -/
noncomputable section
open Finset Filter K3.Rosser
namespace K3.Pair.Triples

def vector (B A : Bool → ℝ) := B false * A true - B true * (A true - A false)

theorem vector_le {B A : Bool → ℝ} {b a : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hB : B false ≤ b ∧ b ≤ B true) (hA : A false ≤ a ∧ a ≤ A true) :
    vector B A ≤ b*a := by
  unfold vector
  linarith only [mul_nonneg (sub_nonneg.mpr hB.1) (ha.trans hA.2),
    mul_nonneg (sub_nonneg.mpr hB.2) (sub_nonneg.mpr hA.2),
    mul_nonneg (hb.trans hB.2) (sub_nonneg.mpr hA.1)]

theorem vector_ge {B A : Bool → ℝ} {a W C α β σ : ℝ}
    (hw : 0 < W) (hc : 0 < C) (hp : 0 < a) (hs : 0 ≤ σ) (hα : 0 ≤ α)
    (hb : 0 ≤ B true) (ha : a ≤ A true)
    (hl : α * C ≤ W*(B false * a)) (hu : W*(B true * a) ≤ β * C)
    (hh : A true - A false ≤ σ * a) :
    (α-σ*β)*C ≤ W * vector B A := by
  have h0 : 0 ≤ B false := nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_right ((mul_nonneg hα hc.le).trans hl) hw) hp
  unfold vector
  linarith only [hl,mul_le_mul_of_nonneg_left hu hs,
    mul_le_mul_of_nonneg_left hh (mul_nonneg hw.le hb),
    mul_le_mul_of_nonneg_left ha (mul_nonneg hw.le h0)]

def large (N L : ℕ) (y w : ℝ) := factors N L y \ factors N L w

def sums (D : ℝ) (s : Finset ℕ) (g : ℕ → ℝ) (b : Bool) := total b D s g

def combined (N L : ℕ) (y w D M : ℝ) (g : ℕ → ℝ) :=
  vector (sums D (large N L y w) g) (sums M (factors N L w) g)

theorem density_split {N : ℕ} (hn : 0 < N) (L : ℕ) {y w : ℝ} (hw : w ≤ y) (g : ℕ → ℝ) :
    densityProduct (large N L y w) g * densityProduct (factors N L w) g =
      densityProduct (factors N L y) g := prod_sdiff (factors_mono hn hw L)

theorem combined_le {N : ℕ} (hn : 0 < N) (L : ℕ) {y w : ℝ} (hw : w ≤ y)
    (D M : ℝ) (n : ℕ) : combined N L y w D M (hits n) ≤ sift (factors N L y) n := by
  have h : ∀ p ∈ large N L y w, p.Prime :=
    fun _ hp => (cut_mem.mp (Finset.mem_sdiff.mp hp).1).2.2.1
  have h' : ∀ p ∈ factors N L w, p.Prime := fun _ hp => (cut_mem.mp hp).2.2.1
  rw [← hits_product,← density_split hn L hw,hits_product,hits_product]
  exact vector_le (sift_nonnegative _ _) (sift_nonnegative _ _)
    (sift_bracket h D n) (sift_bracket h' M n)

end K3.Pair.Triples
end

/-! Compare the large-prime part of the vector sieve with the
full sieve. The density of the discarded part restores precisely
the normalization in the prime-pair main term. -/
noncomputable section
open Finset Filter K3.Rosser
namespace K3.Pair.Triples

variable {N L : ℕ} {s y w D : ℝ} {P : LinearProfile}

theorem large_subset (N L : ℕ) (y w : ℝ) :
    large N L y w ⊆ factors N 1 y := by
  intro p hp
  exact primes_subset _ _ (Finset.mem_sdiff.mp hp).1

theorem large_bounds (hn : 0 < N) (L : ℕ) (hy : w ≤ y) (D : ℝ) :
    let t := large N L y w
    let A := Rosser.V L (cut N w)
    let B := Rosser.V L (cut N y)
    let C := Rosser.V 1 (cut N y)
    total false D (factors N 1 y) primeRate * B ≤ total false D t primeRate * A * C ∧
    total true D t primeRate * A * C ≤ total true D (factors N 1 y) primeRate * B := by
  have hp (p : ℕ) (h : p ∈ factors N 1 y) :
      0 < p ∧ 0 ≤ primeRate p ∧ primeRate p < 1 :=
    ⟨(cut_mem.mp h).2.2.1.pos,primeRate_bounds (cut_mem.mp h).1⟩
  have hs := large_subset N L y w
  have hd := density_pos (g:=primeRate) (s:=large N L y w) (fun _ h => (hp _ (hs h)).2.2)
  have hv : 0 < densityProduct (factors N 1 y) primeRate := V_pos _ _
  have h1 := relative_mono hs hp false D
  have h2 := relative_mono hs hp true D
  simp only [relative,error,Bool.false_eq_true,ite_false,ite_true] at h1 h2
  have h3 := (div_le_div_iff₀ hd hv).mp h1
  have h4 := (div_le_div_iff₀ hd hv).mp h2
  have hx : 0 < densityProduct (factors N L w) primeRate := V_pos _ _
  change total false D (factors N 1 y) primeRate * densityProduct (factors N L y) primeRate ≤
      total false D (large N L y w) primeRate * densityProduct (factors N L w) primeRate *
        densityProduct (factors N 1 y) primeRate ∧
    total true D (large N L y w) primeRate * densityProduct (factors N L w) primeRate *
        densityProduct (factors N 1 y) primeRate ≤
      total true D (factors N 1 y) primeRate * densityProduct (factors N L y) primeRate
  rw [← density_split hn L hy]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right h3 hx.le,
    mul_le_mul_of_nonneg_right h4 hx.le]

theorem large_main (h : Main P) (hs : 2 ≤ s) (hy : 0 < y) (hw : w ≤ y)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ,
      let B := sums (power N (s*y)) (large N L y w) primeRate
      let A := Rosser.V L (cut N w)
      (P.f s-ε)*bandFactor N L y ≤ y*logn N*(B false*A) ∧
      y*logn N*(B true*A) ≤ (P.F s+ε)*bandFactor N L y := by
  filter_upwards [h y s s ε hy (by linarith) le_rfl he,logn_pos,eventually_gt_atTop 0]
    with N ht hl hn
  intro L
  obtain ⟨h1,h2⟩ := ht _ le_rfl le_rfl
  obtain ⟨h3,h4⟩ := large_bounds hn L hw (power N (s*y))
  have hv := V_pos L (cut N y)
  have hv' := V_pos 1 (cut N y)
  dsimp only [sums,bandFactor]
  constructor
  · rw [← mul_div_assoc,div_le_iff₀ hv']
    linarith only [mul_le_mul_of_nonneg_right (h1 hs) hv.le,
      mul_le_mul_of_nonneg_left h3 (mul_pos hy hl).le]
  · rw [← mul_div_assoc,le_div_iff₀ hv']
    linarith only [mul_le_mul_of_nonneg_right h2 hv.le,
      mul_le_mul_of_nonneg_left h4 (mul_pos hy hl).le]

end K3.Pair.Triples
end

/-! Make the difference of the two small-prime sieves arbitrarily
small relative to their common product. -/
noncomputable section
open Finset Filter K3.Rosser
open scoped Topology
namespace K3.Pair.Triples

theorem factors_zero (N L : ℕ) : factors N L 0 = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  obtain ⟨h1,h2,_⟩ := cut_mem.mp hp
  rw [power,Real.rpow_zero] at h2
  exact (Nat.cast_lt.mpr (one_lt_two.trans h1) : ((1:ℕ):ℝ) < p).not_ge (by simpa using h2.le)

theorem norm_band (N L : ℕ) (w : ℝ) :
    normV w N * bandFactor N L w = w*logn N * Rosser.V L (cut N w) := by
  have he := twin_pos
  have hv := V_pos 1 (cut N w)
  rw [normV,bandFactor]
  field_simp

theorem small_gap {P : LinearProfile} (h : Main P) {σ w t : ℝ}
    (hσ : 0 < σ) (hw : 0 < w) (ht : 3 ≤ t) (ht' : 2/t^2 ≤ σ/8) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ,
      let A := sums (power N (t*w)) (factors N L w) primeRate
      A true - A false ≤ σ * Rosser.V L (cut N w) := by
  have hl : 1/2 < eulerFactor := by linarith only [euler_lower]
  filter_upwards [large_main h (show 2 ≤ t by linarith) hw (show 0 ≤ w from hw.le)
    (by positivity : 0 < σ/8), logn_pos,(h.mertens hw).eventually (lt_mem_nhds hl)]
    with N he hn hv
  intro L
  have h0 : Rosser.V L (cut N 0) = 1 := by
    change densityProduct (factors N L 0) primeRate = 1
    simp [factors_zero,densityProduct]
  obtain ⟨h1,h2⟩ := he L
  rw [large,factors_zero,sdiff_empty,h0,mul_one] at h1 h2
  have h3 : P.F t + σ/8 - (P.f t - σ/8) ≤ σ*normV w N := by
    have ht0 : 1/2 < normV w N := hv
    linarith only [(P.gap_estimate ht).1,(P.gap_estimate ht).2,ht',
      mul_le_mul_of_nonneg_left ht0.le hσ.le]
  have h4 := mul_le_mul_of_nonneg_right h3 (bandFactor_pos N L w).le
  rw [mul_assoc σ,norm_band] at h4
  apply le_of_mul_le_mul_left _ (mul_pos hw hn)
  linarith only [h4,h1,h2]

theorem small_main {P : LinearProfile} (h : Main P) {σ δ u : ℝ}
    (hσ : 0 < σ) (hd : 0 < δ) (hu : 0 < u) :
    ∃ w : ℝ, 0 < w ∧ w < u ∧ 2*w < δ ∧
      ∀ᶠ N : ℕ in atTop, ∀ L : ℕ,
        let A := sums (power N δ) (factors N L w) primeRate
        A true - A false ≤ σ * Rosser.V L (cut N w) := by
  let t := 3 + δ/u + 16/σ
  have h1 : 3 ≤ t := by
    unfold t
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have h2 : δ/u < t := by unfold t;linarith only [show 0 < 16/σ by positivity]
  have h3 : 16/σ ≤ t^2 := by
    have : 16/σ ≤ t := by unfold t; exact le_add_of_nonneg_left (by positivity)
    nlinarith only [h1,this]
  have ht : 0 < t := by linarith
  have ht' : 2/t^2 ≤ σ/8 := by
    rw [div_le_iff₀ hσ] at h3
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [h3]
  have hw := div_pos hd ht
  refine ⟨δ/t,hw,(div_lt_iff₀ ht).mpr ((div_lt_iff₀' hu).mp h2),?_,?_⟩
  · rw [← mul_div_assoc,div_lt_iff₀ ht]
    nlinarith only [h1,hd]
  · have he := small_gap h hσ hw h1 ht'
    rwa [mul_div_cancel₀ _ ht.ne'] at he

end K3.Pair.Triples
end

/-! The two main terms are compared before expanding the sums.
Consequently no power of the inverse splitting point is lost. -/
noncomputable section
open Finset Filter K3.Rosser
open scoped Topology
namespace K3.Pair.Triples

theorem upper_pos {s : Finset ℕ} (hs : ∀ p ∈ s, 2 < p) (D : ℝ) :
    0 < sums D s primeRate true := by
  have hpos (p : ℕ) (hp : p ∈ s) := primeRate_bounds (hs _ hp)
  exact (density_pos (g:=primeRate) (s:=s) (fun _ h => (hpos _ h).2)).trans_le
    (both_bounds (fun _ h => ⟨by have := hs _ h;omega,(hpos _ h).1,(hpos _ h).2.le⟩) D).2

theorem main_estimate {P : LinearProfile} (hP : Main P) {s y u δ : ℝ}
    (hs : 2 ≤ s) (hu : 0 < u) (hy : u ≤ y) (hd : 0 < δ)
    {m : ℝ} (hm : 0 < m) (hm' : m < P.f s) :
    ∃ w : ℝ, 0 < w ∧ w < u ∧ 2*w < δ ∧
      ∀ᶠ N : ℕ in atTop, ∀ L : ℕ,
        m*bandFactor N L y ≤ y*logn N*combined N L y w (power N (s*y)) (power N δ) primeRate := by
  let ε := (P.f s-m)/2
  have he : 0 < ε := by unfold ε;linarith
  have hf := euler_pos.trans_le (P.upper s (by linarith))
  let σ := ε/(P.F s+ε)
  have hσ : 0 < σ := by unfold σ;positivity
  obtain ⟨w,hw,hw',hw'',ha⟩ := small_main hP hσ hd hu
  refine ⟨w,hw,hw',hw'',?_⟩
  filter_upwards [ha,large_main hP hs (hu.trans_le hy) (hw'.le.trans hy) he,logn_pos]
    with N h1 h2 hn
  intro L
  have hg := hu.trans_le hy
  have heq : m = P.f s-ε-σ*(P.F s+ε) := by
    rw [show σ = ε/(P.F s+ε) from rfl,div_mul_cancel₀ _ (by positivity)]
    unfold ε
    ring
  have hl (p : ℕ) (hp : p ∈ large N L y w) : 2 < p :=
    (cut_mem.mp (Finset.mem_sdiff.mp hp).1).1
  have hsmall : Rosser.V L (cut N w) ≤ sums (power N δ) (factors N L w) primeRate true := by
    apply (both_bounds _ _).2
    intro p hp
    obtain ⟨h2,_,hp',_⟩ := cut_mem.mp hp
    exact ⟨hp'.pos,(primeRate_bounds h2).1,(primeRate_bounds h2).2.le⟩
  rw [heq]
  exact vector_ge (mul_pos hg hn) (bandFactor_pos _ _ _) (V_pos _ _) hσ.le
    (by unfold ε;linarith) (upper_pos hl _).le hsmall (h2 L).1 (h2 L).2 (h1 L)

theorem factor_mono {L L' : ℕ} (hl : L ∣ L') (N : ℕ) (y : ℝ) :
    bandFactor N L y ≤ bandFactor N L' y := by
  apply div_le_div_of_nonneg_right _ (V_pos _ _).le
  apply mul_le_mul_of_nonneg_left _ twin_pos.le
  rw [V_eq,V_eq]
  apply prod_le_prod₀
  · intro p hp
    have h := (primeRate_bounds (mem_Ioc.mp hp).1).2
    unfold siftFactor
    split <;> first | exact (sub_pos.mpr h).le | exact zero_le_one
  · intro p hp
    have h := (primeRate_bounds (mem_Ioc.mp hp).1).1
    have hd : p ∣ L → p ∣ L' := fun h => h.trans hl
    unfold siftFactor
    split_ifs <;> first | exact le_rfl | exact sub_le_self _ h | tauto

theorem main_lower {b : ℕ} (hb : 2 ≤ b) {P : LinearProfile} (hP : Main P)
    {s y u δ : ℝ} (hs : 2 ≤ s) (hu : 0 < u) (hy : u ≤ y) (hd : 0 < δ)
    {k : ℝ} (hk : 0 < k) (hk' : k*y < P.f s) :
    ∃ w : ℝ, 0 < w ∧ w < u ∧ 2*w < δ ∧
      ∀ᶠ N : ℕ in atTop, ∀ a h, PairRange N (2*primorialOdd b) a h →
        ∀ L, (2*primorialOdd b*h) ∣ L → k*pairScale N (2*primorialOdd b) h ≤
        logn N*volume N (2*primorialOdd b) *
          combined N L y w (power N (s*y)) (power N δ) primeRate := by
  have hy' := hu.trans_le hy
  obtain ⟨m,hm,hm'⟩ := exists_between hk'
  have hm0 := (mul_pos hk hy').trans hm
  obtain ⟨w,hw,hw',hw'',he⟩ := main_estimate hP hs hu hy hd hm0 hm'
  have hv : ContinuousAt (fun η : ℝ => m*(1-η)^2) 0 := by fun_prop
  have hε : ∀ᶠ η in 𝓝 (0:ℝ), k*y < m*(1-η)^2 :=
    hv.eventually (lt_mem_nhds (by simpa using hm))
  obtain ⟨η,hη,hη'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
    (hε.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨w,hw,hw',hw'',?_⟩
  filter_upwards [he,mainScale_lb hb hy' hη.1 hη.2,eventually_gt_atTop 0] with N he' hc hn
  intro a h hr L hL
  apply le_of_mul_le_mul_left _ hy'
  have ha := mul_le_mul_of_nonneg_right hη'.le (scale_pos hb hn hr).le
  have hb' := mul_le_mul_of_nonneg_left (hc a h hr) hm0.le
  have hz := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (factor_mono hL N y) hm0.le).trans (he' L))
    (volume_nonneg N (2*primorialOdd b))
  unfold mainScale at hb'
  linarith only [ha,hb',hz]

end K3.Pair.Triples
end

/-! Sieve the quotient by the prescribed primes. A divisor in
the upper part may contain the last prescribed prime again. -/
noncomputable section
open Finset Filter K3.Rosser
namespace K3.Pair.Triples

def pstar (e : Index) := e.1 * e.2.1 * e.2.2

structure Placed (N L : ℕ) (y w : ℝ) (e : Index) : Prop where
  p : e.1.Prime
  q : e.2.1.Prime
  r : e.2.2.Prime
  pq : e.2.1 < e.1
  above : power N y ≤ (e.2.1:ℝ)
  last : e.2.2 ∈ large N L y w

variable {N L : ℕ} {u y w ρ : ℝ} {x : Space} {e : Index}

theorem large_mem {p : ℕ} :
    p ∈ large N L y w ↔ 2 < p ∧ power N w ≤ (p:ℝ) ∧
      (p:ℝ) < power N y ∧ p.Prime ∧ ¬p ∣ L := by
  rw [large,Finset.mem_sdiff,cut_mem,cut_mem]
  constructor
  · rintro ⟨⟨h1,h2,h3,h4⟩,h⟩
    exact ⟨h1,le_of_not_gt fun ht => h ⟨h1,ht,h3,h4⟩,h2,h3,h4⟩
  · rintro ⟨h1,h2,h3,h4,h5⟩
    exact ⟨⟨h1,h3,h4,h5⟩,fun h => h2.not_gt h.2.1⟩

theorem placed (hn : 0 < N) (hl : 0 < logn N) (hs : Small u ρ x) (hw : w < u)
    (he : e ∈ box N L u ρ x) : Placed N L (x.2.2+ρ) w e := by
  obtain ⟨h1,h2,h3,_,hp,hd⟩ := box_mem he
  simp only [Metric.mem_ball,pos,Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt] at hd
  obtain ⟨_,_,_,hq,_⟩ := band_mem.mp h2
  obtain ⟨hr,hr',_,hr'',hL⟩ := band_mem.mp h3
  refine ⟨(band_mem.mp h1).2.2.2.1,hq,hr'',hp,?_,large_mem.mpr
    ⟨hr,(power_mono hn hw.le).trans hr',?_,hr'',hL⟩⟩
  · exact (Slice.log_lower hn hl _ _ hq.pos).mp (by linarith only [hs.mid,hd.2.1.1])
  · rw [← not_le,← Slice.log_lower hn hl _ _ hr''.pos]
    linarith only [hd.2.2.2]

theorem Placed.last_bounds (he : Placed N L y w e) :
    power N w ≤ (e.2.2:ℝ) ∧ (e.2.2:ℝ) < power N y :=
  ⟨(large_mem.mp he.last).2.1,(large_mem.mp he.last).2.2.1⟩

theorem Placed.ordered (he : Placed N L y w e) : e.2.2 < e.2.1 :=
  Nat.cast_lt.mp (he.last_bounds.2.trans_le he.above)

theorem Placed.below_coprime (he : Placed N L y w e) {p : ℕ}
    (hp : p ∈ primes L (e.2.2-1)) : p.Coprime (pstar e) := by
  obtain ⟨⟨_,hm⟩,hpr,_⟩ := primes_mem.mp hp
  have h0 := he.r.pos
  have h1 := he.pq
  have h2 := he.ordered
  exact Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes hpr he.p).mpr (by omega),
      (Nat.coprime_primes hpr he.q).mpr (by omega)⟩,
    (Nat.coprime_primes hpr he.r).mpr (by omega)⟩

theorem Placed.quotient (he : Placed N L y w e) {n : ℕ} (hd : pstar e ∣ n) :
    sift (factors N L y) (n / pstar e) ≤ sift (primes L (e.2.2-1)) n := by
  unfold sift
  split
  · next h =>
    rw [ite_eq_left]
    intro p hp hpn
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := primes_mem.mp hp
    have h0 := he.r.pos
    have ht : p < e.2.2 := by omega
    have hp' := cut_mem.mpr ⟨h1,(Nat.cast_lt.mpr ht).trans he.last_bounds.2,h3,h4⟩
    exact h p hp' ((Nat.dvd_div_iff_mul_dvd hd).mpr
      ((he.below_coprime hp).symm.mul_dvd_of_dvd_of_dvd hd hpn))
  · split <;> norm_num

end K3.Pair.Triples
end

/-! An exact convex decomposition when the smallest prescribed
prime divides the large sieve divisor. Its two components are the
ordinary sieve and the same sieve with this prime deleted. -/
noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Triples

def mix (r : ℕ) (a b : ℝ) := ((r:ℝ)-1)/r * a + 1/(r:ℝ) * b

theorem mix_ge {r : ℕ} (hr : 0 < r) {a b c : ℝ} (ha : c ≤ a) (hb : c ≤ b) :
    c ≤ mix r a b := by
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h2 := div_nonneg (sub_nonneg.mpr h1) (Nat.cast_nonneg (α:=ℝ) r)
  have he : c = mix r c c := by unfold mix;field_simp;ring
  exact he.trans_le (add_le_add (mul_le_mul_of_nonneg_left ha h2)
    (mul_le_mul_of_nonneg_left hb (by positivity)))

theorem mix_eq {r : ℕ} (hr : 0 < r) (a : ℝ) : mix r a a = a := by
  unfold mix
  field_simp
  ring

variable {N L : ℕ} {y w : ℝ} {e : Index} {d m : Finset ℕ}

theorem apart (hd : d ⊆ large N L y w) (hm : m ⊆ factors N L w) :
    (modulus d).Coprime (modulus m) := by
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  obtain ⟨_,h1,_,h2,_⟩ := large_mem.mp (hd hp)
  obtain ⟨_,h3,h4,_⟩ := cut_mem.mp (hm hq)
  exact (Nat.coprime_primes h2 h4).mpr (Nat.cast_lt.mp (h3.trans_le h1)).ne'

theorem Placed.top_coprime (he : Placed N L y w e) (hw : w ≤ y) (hn : 0 < N)
    (hd : d ⊆ large N L y w) (hm : m ⊆ factors N L w) :
    (e.1*e.2.1).Coprime (e.2.2 * (modulus d * modulus m)) := by
  have ht (p : ℕ) (hp : p.Prime) (h : power N y ≤ (p:ℝ)) :
      p.Coprime (e.2.2 * (modulus d * modulus m)) := by
    have h0 (q : ℕ) (hq : q ∈ factors N L y) : p.Coprime q :=
      (Nat.coprime_primes hp (cut_mem.mp hq).2.2.1).mpr
        (Nat.cast_lt.mp ((cut_mem.mp hq).2.1.trans_le h)).ne'
    exact Nat.coprime_mul_iff_right.mpr ⟨h0 _ (Finset.mem_sdiff.mp he.last).1,
      Nat.coprime_mul_iff_right.mpr
      ⟨Nat.Coprime.prod_right fun _ h => h0 _ (Finset.mem_sdiff.mp (hd h)).1,
        Nat.Coprime.prod_right fun _ h => h0 _ (factors_mono hn hw _ (hm h))⟩⟩
  exact Nat.coprime_mul_iff_left.mpr
    ⟨ht _ he.p (he.above.trans (Nat.cast_le.mpr he.pq.le)),ht _ he.q he.above⟩

theorem Placed.last_dvd (he : Placed N L y w e)
    (hd : d ⊆ large N L y w) (hm : m ⊆ factors N L w) :
    e.2.2 ∣ modulus d * modulus m ↔ e.2.2 ∈ d := by
  have hp : ∀ p ∈ d, p.Prime := fun _ h => (large_mem.mp (hd h)).2.2.2.1
  have hx : e.2.2.Coprime (modulus m) := by
    refine Nat.Coprime.prod_right fun p h => (Nat.coprime_primes he.r (cut_mem.mp (hm h)).2.2.1).mpr ?_
    exact (Nat.cast_lt.mp ((cut_mem.mp (hm h)).2.1.trans_le he.last_bounds.1)).ne'
  constructor
  · intro hv
    by_contra h
    exact he.r.coprime_iff_not_dvd.mp (insert_coprime he.r hp h)
      (hx.dvd_of_dvd_mul_right hv)
  · intro h
    exact (dvd_prod_of_mem (fun p => p) h).trans (dvd_mul_right _ _)

theorem Placed.totient (he : Placed N L y w e) (hw : w ≤ y) (hn : 0 < N)
    (hd : d ⊆ large N L y w) (hm : m ⊆ factors N L w) :
    (1:ℝ)/(pstar e * (modulus d * modulus m)).totient =
      rate e * mix e.2.2 (1/((modulus d).totient:ℝ)/(modulus m).totient)
        (if e.2.2 ∈ d then 0 else 1/((modulus d).totient:ℝ)/(modulus m).totient) := by
  have hpq := (Nat.coprime_primes he.p he.q).mpr he.pq.ne'
  have hr := he.r.pos
  have hr' : 0 < (e.2.2:ℝ)-1 := sub_pos.mpr (by exact_mod_cast he.r.one_lt)
  rw [pstar,mul_assoc (e.1*e.2.1),Nat.totient_mul (he.top_coprime hw hn hd hm),
    Nat.totient_mul hpq,rate,← prime_eq he.p,← prime_eq he.q]
  by_cases h : e.2.2 ∈ d
  · rw [Nat.totient_mul_of_dvd ((he.last_dvd hd hm).mpr h),
      Nat.totient_mul (apart hd hm),ite_eq_left h,mix,primeRate]
    push_cast
    rw [mul_zero,add_zero,div_eq_mul_inv ((e.2.2:ℝ)-1)]
    field_simp
  · rw [Nat.totient_mul_of_prime_of_not_dvd he.r (mt (he.last_dvd hd hm).mp h),
      Nat.totient_mul (apart hd hm),ite_eq_right h,mix_eq hr,primeRate]
    simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
    rw [Nat.cast_sub he.r.one_le,Nat.cast_one]
    ring

end K3.Pair.Triples
end

/-! Signed products of weights as linear functionals on
arithmetic progressions. -/
noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Triples

def term (N L : ℕ) (y w D M : ℝ) (e : Index) (i j : Bool) (F : ℕ → ℝ) :=
  ∑ d ∈ selected i D (large N L y w), ∑ m ∈ selected j M (factors N L w),
    sign d * sign m * F (pstar e * (modulus d * modulus m))

def test (N L : ℕ) (y w D M : ℝ) (e : Index) (F : ℕ → ℝ) :=
  term N L y w D M e false true F - (term N L y w D M e true true F -
    term N L y w D M e true false F)

def average (d : ℕ) := 1/(d.totient:ℝ)

theorem selected_subset {d s : Finset ℕ} {i : Bool} {D : ℝ} (h : d ∈ selected i D s) :
    d ⊆ s := mem_powerset.mp (mem_filter.mp h).1

theorem hits_quotient {a b c : ℕ} (h : b.Coprime c) (n : ℕ) :
    hits n (a*(b*c)) = hits n a * (hits (n/a) b * hits (n/a) c) := by
  rw [hits_coprime h.symm]
  by_cases ha : a ∣ n
  · simp only [hits,ite_eq_left ha,Nat.dvd_div_iff_mul_dvd ha,one_mul]
  · have ht : ¬a*(b*c) ∣ n := fun h' => ha ((dvd_mul_right _ _).trans h')
    simp [hits,ha,ht]

variable {N L : ℕ} {y w : ℝ} {e : Index}

theorem term_hits (N L : ℕ) (y w D M : ℝ) (e : Index) (i j : Bool) (n : ℕ) :
    term N L y w D M e i j (hits n) = hits n (pstar e) *
      (sums D (large N L y w) (hits (n/pstar e)) i *
       sums M (factors N L w) (hits (n/pstar e)) j) := by
  have hp (p : ℕ) (h : p ∈ large N L y w) := (large_mem.mp h).2.2.2.1
  have hq (p : ℕ) (h : p ∈ factors N L w) := (cut_mem.mp h).2.2.1
  rw [term,sums,sums,total_hits hp,total_hits hq,sum_mul,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [hits_quotient (apart (selected_subset hd) (selected_subset hm))]
  ring

theorem test_hits (N L : ℕ) (y w D M : ℝ) (e : Index) (n : ℕ) :
    test N L y w D M e (hits n) =
      hits n (pstar e) * combined N L y w D M (hits (n/pstar e)) := by
  simp only [test,term_hits,combined,vector,mul_sub]

theorem test_le (he : Placed N L y w e) (hw : w ≤ y) (hn : 0 < N) (D M : ℝ) (n : ℕ) :
    test N L y w D M e (hits n) ≤ hits n (pstar e) * sift (primes L (e.2.2-1)) n := by
  rw [test_hits]
  by_cases hd : pstar e ∣ n
  · exact mul_le_mul_of_nonneg_left ((combined_le hn L hw D M _).trans (he.quotient hd))
      (hits_bounds _ _).1
  · simp [hits,hd]

end K3.Pair.Triples
end

/-! Deleting a prescribed prime keeps the tests on all remaining
divisors unchanged. -/
noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Triples

variable {N L : ℕ} {y w : ℝ} {e : Index}

theorem Placed.same_small (he : Placed N L y w e) :
    factors N (L*e.2.2) w = factors N L w := by
  ext p
  rw [cut_mem,cut_mem]
  by_cases hp : p.Prime
  · rw [hp.dvd_mul]
    have hf (h : (p:ℝ) < power N w) :
        ¬p ∣ e.2.2 := fun hd => (Nat.cast_lt.mp (h.trans_le he.last_bounds.1)).ne
      ((Nat.dvd_prime he.r).mp hd |>.resolve_left hp.ne_one)
    tauto
  · simp [hp]

theorem Placed.erase_large (he : Placed N L y w e) :
    large N (L*e.2.2) y w = (large N L y w).erase e.2.2 := by
  ext p
  rw [mem_erase,large_mem,large_mem]
  by_cases hp : p.Prime
  · rw [hp.dvd_mul,Nat.dvd_prime he.r]
    have h0 := hp.ne_one
    tauto
  · simp [hp]

theorem erase_selected (s : Finset ℕ) (r : ℕ) (D : ℝ) (i : Bool) :
    selected i D (s.erase r) = (selected i D s).filter (fun d => r ∉ d) := by
  ext d
  simp only [selected,mem_filter,mem_powerset,subset_iff,mem_erase]
  grind

theorem sum_erase_selected (s : Finset ℕ) (r : ℕ) (D : ℝ) (i : Bool) (f : Finset ℕ → ℝ) :
    ∑ d ∈ selected i D (s.erase r), f d =
      ∑ d ∈ selected i D s, if r ∈ d then 0 else f d := by
  rw [erase_selected,sum_filter]
  simp only [ite_not]

theorem large_primes (p : ℕ) (h : p ∈ large N L y w) : p.Prime := (large_mem.mp h).2.2.2.1

theorem small_primes (p : ℕ) (h : p ∈ factors N L w) : p.Prime := (cut_mem.mp h).2.2.1

theorem term_average (he : Placed N L y w e) (hw : w ≤ y) (hn : 0 < N)
    (D M : ℝ) (i j : Bool) :
    term N L y w D M e i j average = rate e *
      mix e.2.2 (sums D (large N L y w) primeRate i)
        (sums D (large N (L*e.2.2) y w) primeRate i) * sums M (factors N L w) primeRate j := by
  simp only [term,sums,total_rate large_primes,total_rate small_primes]
  rw [he.erase_large,sum_erase_selected,mix,mul_sum (s:=selected i D _),
    mul_sum (s:=selected i D _),← sum_add_distrib,mul_sum (s:=selected i D _),sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [average,he.totient hw hn (selected_subset hd) (selected_subset hm),mix]
  split <;> ring

theorem test_average (he : Placed N L y w e) (hw : w ≤ y) (hn : 0 < N) (D M : ℝ) :
    test N L y w D M e average = rate e *
      mix e.2.2 (combined N L y w D M primeRate)
        (combined N (L*e.2.2) y w D M primeRate) := by
  simp only [test,term_average he hw hn,combined,vector,he.same_small,mix]
  ring

end K3.Pair.Triples
end

/-! No absolute values are taken inside the sum over the
arithmetic progressions. The same logarithmic normalization is
used in both terms of the discrepancy. -/
noncomputable section
open Filter Finset K3.Rosser
namespace K3.Pair.Triples

def defect (N Q a h d : ℕ) :=
  logn N * (inProgression (primeSet N Q a) (fun _ => logn N) (translated h) d -
    volume N Q * average d)

theorem defect_eq (N Q a h d : ℕ) :
    defect N Q a h d = logn N^2 * ∑ n ∈ primeSet N Q a, hits (n+h) d -
      logn N * volume N Q * average d := by
  rw [defect,inProgression,← mul_sum]
  unfold translated
  ring

theorem term_defect (N Q a h : ℕ) (y w D M : ℝ) (e : Index) (i j : Bool) :
    term N (Q*h) y w D M e i j (defect N Q a h) =
      logn N^2 * ∑ n ∈ primeSet N Q a, term N (Q*h) y w D M e i j (hits (n+h)) -
      logn N * volume N Q * term N (Q*h) y w D M e i j average := by
  rw [term]
  conv_rhs =>
    enter [1,2]
    simp only [term]
    rw [sum_comm]
  rw [term,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm (s:=primeSet N Q a),mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [defect_eq,← mul_sum]
  ring

theorem test_defect (N Q a h : ℕ) (y w D M : ℝ) (e : Index) :
    test N (Q*h) y w D M e (defect N Q a h) =
      logn N^2 * ∑ n ∈ primeSet N Q a, test N (Q*h) y w D M e (hits (n+h)) -
      logn N * volume N Q * test N (Q*h) y w D M e average := by
  simp only [test,term_defect,sum_sub_distrib]
  ring

theorem test_ge {N Q h : ℕ} {y w D M k : ℝ} {e : Index} {u ρ : ℝ} {x : Space}
    (he : e ∈ box N (Q*h) u ρ x) (hs : Placed N (Q*h) y w e) (hw : w ≤ y) (hn : 0 < N)
    (hm : ∀ L, Q*h ∣ L → k * pairScale N Q h ≤
      logn N * volume N Q * combined N L y w D M primeRate) :
    k * pairScale N Q h * rate e ≤ logn N * volume N Q * test N (Q*h) y w D M e average := by
  have ht := mix_ge hs.r.pos (hm _ (dvd_refl _)) (hm _ (dvd_mul_right _ e.2.2))
  apply le_trans (mul_le_mul_of_nonneg_right ht (rate_nonneg he))
  rw [test_average hs hw hn,mix,mix]
  exact le_of_eq (by ring)

theorem test_lower {N Q a h : ℕ} {y w D M k : ℝ} {e : Index} {u ρ : ℝ} {x : Space}
    (he : e ∈ box N (Q*h) u ρ x) (hs : Placed N (Q*h) y w e) (hw : w ≤ y) (hn : 0 < N)
    (hm : ∀ L, Q*h ∣ L → k * pairScale N Q h ≤
      logn N * volume N Q * combined N L y w D M primeRate) :
    k * pairScale N Q h * rate e + test N (Q*h) y w D M e (defect N Q a h) ≤
      logn N^2 * atom N Q a h e := by
  have ht : (∑ n ∈ primeSet N Q a, test N (Q*h) y w D M e (hits (n+h))) ≤ atom N Q a h e :=
    sum_le_sum fun n _ => test_le hs hw hn D M _
  rw [test_defect]
  linarith only [test_ge he hs hw hn hm,mul_le_mul_of_nonneg_left ht (sq_nonneg (logn N))]

end K3.Pair.Triples
end

/-! Choose the sieve parameter before shrinking the cube. All
exponent inequalities then have fixed slack, also on the boundary
between the two choices of the distinguished factor. -/
noncomputable section
open Filter
open scoped Topology
namespace K3.Pair.Triples

def upperSum (x : Space) (ρ : ℝ) := (x.1+ρ)+(x.2.1+ρ)+(x.2.2+ρ)

structure Room (x : Space) (ρ s δ : ℝ) : Prop where
  levelPos : 2 < s
  margin : 0 < δ
  range : δ < 0.0001
  width : 2*ρ ≤ δ/10
  support : upperSum x ρ + s*(x.2.2+ρ) + 3*δ ≤ level x.1 x.2.1 x.2.2
  placement :
    (level x.1 x.2.1 x.2.2 = cutLevel x.1 ∧
      0.40 < cutLevel x.1-x.1 ∧
      2*(x.2.1+ρ)+(x.1+ρ)+2*δ ≤ cutLevel x.1) ∨
    (level x.1 x.2.1 x.2.2 = cutLevel (x.2.1+x.2.2) ∧
      0.335 < cutLevel (x.2.1+x.2.2)-(x.2.1+x.2.2) ∧
      2*(x.1+ρ)+(x.2.1+x.2.2+2*ρ)+2*δ ≤ cutLevel (x.2.1+x.2.2))

variable {u s ρ δ k : ℝ} {x : Space} {P : LinearProfile}

theorem room (hu : 0 < u) (hx : insideAt u x) (hs : 2 < s) (hs' : s < exponent x) :
    ∃ δ : ℝ, ∀ᶠ ρ in 𝓝[>] (0:ℝ), Room x ρ s δ := by
  have hv := hu.trans hx.1
  have h0 : 2*x.2.2 < level x.1 x.2.1 x.2.2-x.1-x.2.1-x.2.2 :=
    (lt_div_iff₀ hv).mp (hs.trans hs')
  have h1 := (lt_div_iff₀ hv).mp hs'
  have hb : Box x.1 x.2.1 x.2.2 := ⟨hv,hx.2.1,hx.2.2.1,hx.2.2.2⟩
  have h2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ ρ in 𝓝[>] (0:ℝ),
      upperSum x ρ + s*(x.2.2+ρ) + 3*δ ≤ level x.1 x.2.1 x.2.2 := by
    let gap := level x.1 x.2.1 x.2.2-x.1-x.2.1-x.2.2-s*x.2.2
    have hp : 0 < gap := sub_pos.mpr h1
    filter_upwards [Ioo_mem_nhdsGT (show 0 < gap/6 by positivity)] with δ hd
    filter_upwards [Ioo_mem_nhdsGT (show 0 < gap/(2*(3+s)) by
      have h : 0 < s := by linarith
      positivity)] with ρ hr
    have ht := (lt_div_iff₀ (by linarith : 0 < 2*(3+s))).mp hr.2
    unfold upperSum
    unfold gap at *
    linarith only [ht,hd.2]
  suffices he : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ ρ in 𝓝[>] (0:ℝ), Room x ρ s δ from he.exists
  rcases choose_level hb h0 with ⟨he,hm,h3,_⟩|⟨he,hm,h3⟩
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 0.0001 by norm_num),h2,
      Ioo_mem_nhdsGT (show 0 < (cutLevel x.1-x.1-2*x.2.1)/3 by linarith)]
      with δ hd hδ ht
    filter_upwards [Ioo_mem_nhdsGT (div_pos hd.1 (show (0:ℝ)<20 by norm_num)),hδ] with ρ hr hρ
    exact ⟨hs,hd.1,hd.2,by linarith only [hr.2],hρ,Or.inl ⟨he,hm,by linarith only [ht.2,hr.2,hd.1]⟩⟩
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 0.0001 by norm_num),h2,
      Ioo_mem_nhdsGT (show 0 < (cutLevel (x.2.1+x.2.2)-(x.2.1+x.2.2)-2*x.1)/3 by linarith)]
      with δ hd hδ ht
    filter_upwards [Ioo_mem_nhdsGT (div_pos hd.1 (show (0:ℝ)<20 by norm_num)),hδ] with ρ hr hρ
    exact ⟨hs,hd.1,hd.2,by linarith only [hr.2],hρ,Or.inr ⟨he,hm,by linarith only [ht.2,hr.2,hd.1]⟩⟩

theorem parameters (hu : 0 < u) (hx : insideAt u x) (he : 2 < exponent x)
    (hk : k < P.f (exponent x)/x.2.2) :
    ∃ s δ : ℝ, ∀ᶠ ρ in 𝓝[>] (0:ℝ),
      Small u ρ x ∧ Room x ρ s δ ∧ k*(x.2.2+ρ) < P.f s := by
  have h0 := (lt_div_iff₀ (hu.trans hx.1)).mp hk
  have hs := (P.contf.tendsto (exponent x)).eventually (lt_mem_nhds h0)
  obtain ⟨s,h1,h2⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT he)).and
    (hs.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨δ,hδ⟩ := room hu hx h1.1 h1.2
  have hc : ContinuousAt (fun ρ => k*(x.2.2+ρ)) (0:ℝ) := by fun_prop
  have ht : k*(x.2.2+0) < P.f s := by simpa using h2
  exact ⟨s,δ,(small_box hx).and (hδ.and ((hc.eventually (gt_mem_nhds ht)).filter_mono
    nhdsWithin_le_nhds))⟩

end K3.Pair.Triples
end

/-! The distribution estimate needed after the three Buchstab
steps. Its terms are signed discrepancies at moduli P_* d m.
The two Rosser sums and their main terms have already been
separated. -/
noncomputable section
open Filter Finset K3.Rosser
open scoped Topology
namespace K3.Pair.Triples

def residual (N Q a h : ℕ) (x : Space) (u ρ s δ w : ℝ) (i j : Bool) :=
  ∑ e ∈ box N (Q*h) u ρ x,
    term N (Q*h) (x.2.2+ρ) w (power N (s*(x.2.2+ρ))) (power N δ) e i j (defect N Q a h)

def Distributed (Q : ℕ) (x : Space) (u ρ s δ w : ℝ) : Prop :=
  ∀ i j : Bool, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∀ a h, PairRange N Q a h → |residual N Q a h x u ρ s δ w i j| ≤ ε*N

def Distribution (Q : ℕ) : Prop :=
  ∀ (x : Space) (u ρ s δ w : ℝ), 0 < u → Small u ρ x → Room x ρ s δ →
    0 < w → w < u → 2*w < δ → Distributed Q x u ρ s δ w

variable {x : Space} {u ρ s δ w ε k : ℝ} {N Q a h b : ℕ}

theorem total_lower (hs : Small u ρ x) (hw : w < u) (hn : 0 < N) (hl : 0 < logn N)
    (hm : ∀ L, Q*h ∣ L → k * pairScale N Q h ≤ logn N * volume N Q *
      combined N L (x.2.2+ρ) w (power N (s*(x.2.2+ρ))) (power N δ) primeRate) :
    k * pairScale N Q h * boxRate N (Q*h) u ρ x +
      (residual N Q a h x u ρ s δ w false true - (residual N Q a h x u ρ s δ w true true -
        residual N Q a h x u ρ s δ w true false)) ≤ logn N^2 * localized N Q a h u ρ x := by
  have hwy : w ≤ x.2.2+ρ := by linarith only [hw,hs.lo,hs.pos]
  simp only [boxRate,residual,localized,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_le_sum fun _ he => test_lower he (placed hn hl hs hw he) hwy hn hm

theorem error_budget (hb : 2 ≤ b) (hu : 0 < u) (hs : Small u ρ x)
    (hd : Distributed (2*primorialOdd b) x u ρ s δ w) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a h, PairRange N (2*primorialOdd b) a h →
      let Q := 2*primorialOdd b
      0 -(ε * pairScale N Q h * boxRate N (Q*h) u ρ x) ≤
        residual N Q a h x u ρ s δ w false true - (residual N Q a h x u ρ s δ w true true -
          residual N Q a h x u ρ s δ w true false) := by
  let Q := 2*primorialOdd b
  have hq : 0 < Q := Nat.mul_pos (by decide) (primorialOdd_pos b)
  let c := (2*ρ)^3 * density x ρ
  have hc : 0 < c := by
    have h0 := hs.pos
    have h1 := unit_pos (show 0 < x.1 by linarith only [hu,hs.lo,hs.mid,hs.hi,h0]) h0 hs.one
    have h2 := unit_pos (show 0 < x.2.1 by linarith only [hu,hs.lo,hs.mid,h0]) h0 hs.one
    have h3 := unit_pos (show 0 < x.2.2 by linarith only [hu,hs.lo,h0]) h0 hs.one
    unfold c density
    positivity
  let η := ε*c/(6*Q)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [hd false true η hη,hd true false η hη,hd true true η hη,
    boxRate_lb hq hu hs,eventually_gt_atTop 0] with N h1 h2 h3 ht hn
  intro a h ha
  have h4 : 3*(η*N) ≤ ε * pairScale N Q h * boxRate N (Q*h) u ρ x := by
    have h5 : 3*(η*N) = ε*((N:ℝ)/(2*Q))*c := by unfold η;field_simp;ring
    rw [h5]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pairScale_lower hb ha.pos N) he.le)
      (ht a h ha) hc.le (mul_pos he (scale_pos hb hn ha)).le
  dsimp only
  unfold Q at h4
  linarith only [h4,(abs_le.mp (h1 a h ha)).1,(abs_le.mp (h2 a h ha)).1,
    (abs_le.mp (h3 a h ha)).2]

end K3.Pair.Triples
end

noncomputable section
open Filter
namespace K3.Pair.Triples

theorem allocation {b : ℕ} (hb : 2 ≤ b) {P : LinearProfile} (hP : Main P)
    (hd : Distribution (2*primorialOdd b)) : Allocation (2*primorialOdd b) P := by
  intro u hu _ x hx he k hk hk'
  obtain ⟨l,hl,hl'⟩ := exists_between hk'
  obtain ⟨s,δ,ht⟩ := parameters hu hx he hl'
  filter_upwards [ht] with ρ hρ
  obtain ⟨hs,hr,ht'⟩ := hρ
  have hy : u ≤ x.2.2+ρ := by linarith only [hs.lo,hs.pos]
  obtain ⟨w,hw,hw',hw'',hm⟩ :=
    main_lower hb hP hr.levelPos.le hu hy hr.margin (hk.trans hl) ht'
  have hv := hd x u ρ s δ w hu hs hr hw hw' hw''
  filter_upwards [hm,error_budget hb hu hs hv (sub_pos.mpr hl),eventually_gt_atTop 0,logn_pos]
    with N h1 h2 hn hl
  intro a h ha
  have h3 := total_lower (a:=a) hs hw' hn hl (h1 a h ha)
  have h4 := h2 a h ha
  dsimp only at h4
  linarith only [h3,h4]

theorem from_distribution {b : ℕ} (hb : 2 ≤ b) {P : LinearProfile} (hP : Main P)
    (hd : Distribution (2*primorialOdd b)) :
    TripleBound (2*primorialOdd b) (lowerIntegral P) :=
  allocation_bound hb (allocation hb hP hd)

end K3.Pair.Triples
end
