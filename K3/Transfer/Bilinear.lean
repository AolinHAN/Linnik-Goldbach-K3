import K3.Transfer.Windows

/-! # Type I and Type II estimates -/

/-! Testing a rectangular bilinear sum by a single L² function.
We sum the Fourier weights before taking an absolute value. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace K3

def modeForm (Z : ℕ) (b : ℕ → ℂ) (g : Torus → ℂ) (k : ℤ) :=
  testIntegral (mode Z b k) g

def modePair (Z : ℕ) (b : ℕ → ℂ) (g : Torus → ℂ) (k : ℤ) (p : PairCircle) :=
  (mode Z b k p.1 * conj (g p.1)) * conj (mode Z b k p.2 * conj (g p.2))

def allSquares (M Z : ℕ) (b : ℕ → ℂ) (g : Torus → ℂ) : ℝ :=
  ∑ u ∈ range (2*M), ∑ v ∈ range (2*M), ‖modeForm Z b g (freq M u v)‖^2

theorem conj_int {f : Torus → ℂ} (hf : Integrable f haar) :
    Integrable (fun x => conj (f x)) haar :=
  hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.1)
    (Filter.Eventually.of_forall fun _ => (Complex.norm_conj _).le)

set_option maxHeartbeats 1500000 in
theorem modePair_int (Z : ℕ) (b : ℕ → ℂ) {g : Torus → ℂ} (hg : OnCircle g) (k : ℤ) :
    Integrable (modePair Z b g k) productHaar := by
  have hu := test_int (continuous_L2 (mode_cont Z b k)) hg
  unfold modePair productHaar
  exact hu.mul_prod (conj_int hu)

theorem modePair_value (Z : ℕ) (b : ℕ → ℂ) (g : Torus → ℂ) (k : ℤ) :
    (∫ p, modePair Z b g k p ∂productHaar) = ((‖modeForm Z b g k‖^2:ℝ):ℂ) := by
  unfold modePair productHaar
  rw [integral_prod_mul (fun x => mode Z b k x * conj (g x))
    (fun x => conj (mode Z b k x * conj (g x))),integral_conj,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  rfl

theorem allSquares_nonneg (M Z : ℕ) (b : ℕ → ℂ) (g : Torus → ℂ) :
    0 ≤ allSquares M Z b g := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem allSquares_value (M Z : ℕ) (b : ℕ → ℂ) {g : Torus → ℂ} (hg : OnCircle g) :
    ((allSquares M Z b g:ℝ):ℂ) =
      ∫ p : PairCircle, packet M Z b p * (conj (g p.1) * g p.2) ∂productHaar := by
  let s := range (2*M)
  let h := fun u v => modePair Z b g (freq M u v)
  have hh (u v) : Integrable (h u v) productHaar := modePair_int _ _ hg _
  have hi (u : ℕ) : Integrable (fun p => ∑ v ∈ s, h u v p) productHaar :=
    integrable_finsetSum s fun v _ => hh u v
  have he (p : PairCircle) : packet M Z b p * (conj (g p.1) * g p.2) =
      ∑ u ∈ s, ∑ v ∈ s, h u v p := by
    simp only [packet,sum_mul]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp only [h,modePair,map_mul,starRingEnd_self_apply]
    ring
  simp_rw [he]
  rw [integral_finsetSum s (f:=fun u p => ∑ v ∈ s, h u v p) (fun u _ => hi u)]
  unfold allSquares
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum s (fun v _ => hh u v),Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => (modePair_value _ _ _ _).symm

theorem allSquares_bound {M Z : ℕ} (hM : 0 < M) {b : ℕ → ℂ} {g : Torus → ℂ}
    {B : ℝ} (hb : ∀ s ∈ interval Z, ‖b s‖ ≤ B) (hg : OnCircle g) :
    allSquares M Z b g ≤ B^2*(2*(M:ℝ)) * pairMass M Z g := by
  have hi := pairMass_integrable M Z hg
  calc
    _ = ‖((allSquares M Z b g:ℝ):ℂ)‖ := by
      rw [Complex.norm_real,Real.norm_of_nonneg (allSquares_nonneg _ _ _ _)]
    _ ≤ ∫ p : PairCircle, ‖packet M Z b p * (conj (g p.1)*g p.2)‖ ∂productHaar := by
      rw [allSquares_value _ _ _ hg]
      exact norm_integral_le_integral_norm _
    _ ≤ _ := by
      have h1 : Integrable (fun p : PairCircle => conj (g p.1)*g p.2) productHaar :=
        ((conj_L2 hg).integrable (by norm_num)).mul_prod (hg.integrable (by norm_num))
      obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
        (packet_cont M Z b).continuousOn
      have h2 := h1.bdd_mul (c:=C) (packet_cont M Z b).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => hC p (Set.mem_univ p))
      rw [pairMass,← integral_const_mul]
      refine integral_mono h2.norm (hi.const_mul _) ?_
      intro p
      dsimp only
      rw [norm_mul,norm_mul,Complex.norm_conj]
      exact (mul_le_mul_of_nonneg_right (packet_bound hM hb p) (by positivity)).trans_eq (by ring)

theorem bilinear_test_formula (M Z : ℕ) (a b : ℕ → ℂ) {g : Torus → ℂ} (hg : OnCircle g) :
    testIntegral (bilinear M Z a b) g = ∑ k ∈ interval M, a k * modeForm Z b g k := by
  unfold bilinear
  rw [test_sum (interval M) (a:=fun k x => a k * mode Z b k x)
    (fun k _ => (continuous_L2 (mode_cont _ _ _)).const_mul _) hg]
  simp only [test_const,modeForm]

theorem bilinear_squares {M Z : ℕ} {a : ℕ → ℂ} (b : ℕ → ℂ)
    {g : Torus → ℂ} {A : ℝ} (ha : ∀ k ∈ interval M, ‖a k‖ ≤ A) (hg : OnCircle g) :
    ‖testIntegral (bilinear M Z a b) g‖^2 ≤ A^2 * allSquares M Z b g := by
  rw [bilinear_test_formula _ _ _ _ hg]
  refine (sum_sq_norm (interval M) (fun k => a k * modeForm Z b g k)).trans ?_
  rw [interval_card]
  have h : (∑ k ∈ interval M, ‖a k * modeForm Z b g k‖^2) ≤
      A^2 * ∑ k ∈ interval M, ‖modeForm Z b g k‖^2 := by
    rw [mul_sum]
    refine sum_le_sum (fun k hk => ?_)
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha k hk) _) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg M)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (triangle_cover M (fun k => ‖modeForm Z b g k‖^2) fun _ => sq_nonneg _) (sq_nonneg _)

theorem bilinear_test {M Z : ℕ} (hM : 0 < M) {a b : ℕ → ℂ}
    {g : Torus → ℂ} {H : Torus → ℝ} {A B : ℝ}
    (ha : ∀ k ∈ interval M, ‖a k‖ ≤ A) (hb : ∀ s ∈ interval Z, ‖b s‖ ≤ B)
    (hg : OnCircle g) (hH : Continuous H) (hp : ∀ x, 0 ≤ H x)
    (hs : ∀ x, g x ≠ 0 → 1 ≤ H x) :
    ‖testIntegral (bilinear M Z a b) g‖^2 ≤
    2*(M:ℝ)*A^2*B^2 * weightedRow M Z H g := by
  refine (bilinear_squares b ha hg).trans ?_
  have h := (allSquares_bound hM hb hg).trans
    (mul_le_mul_of_nonneg_left (weighted_schur M Z hg hH hp hs) (by positivity))
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)

end K3
end

/-! Translation of the majorant and the test. We use the convention
H_v(y) = H(y-v) and g_v(x) = conj(z(x)) f(x-v). -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace K3

def coverShift (v : Torus) (H : Torus → ℝ) (x : Torus) := H (x-v)

def testShift (N : ℕ) (v : Torus) (f : Torus → ℂ) (x : Torus) :=
  conj (z N (length N) x) * f (x-v)

theorem coverShift_cont {H : Torus → ℝ} (h : Continuous H) (v : Torus) :
    Continuous (coverShift v H) := h.comp (continuous_id.sub continuous_const)

theorem coeff_move (v : Torus) (H : Torus → ℝ) (k : ℤ) :
    hCoeff (coverShift v H) k = wave (-k) v * hCoeff H k := by
  rw [hCoeff,← integral_add_right_eq_self _ v,hCoeff,← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by simp only [coverShift,add_sub_cancel_right,wave_add_arg];ring

theorem coeff_norm_move (v : Torus) (H : Torus → ℝ) (k : ℤ) :
    ‖hCoeff (coverShift v H) k‖ = ‖hCoeff H k‖ := by
  rw [coeff_move,norm_mul,wave_norm,one_mul]

theorem mass_move (v : Torus) (H : Torus → ℝ) (N : ℕ) :
    coeffMass (coverShift v H) N = coeffMass H N := by
  simp only [coeffMass,coeffPair,coeff_norm_move]

theorem band_move {H : Torus → ℝ} {N : ℕ} (h : BandLimited H N) (v : Torus) :
    BandLimited (coverShift v H) N := fun k hk => by rw [coeff_move,h _ hk,mul_zero]

theorem testShift_bound (N : ℕ) (v : Torus) (f : Torus → ℂ) (x : Torus) :
    ‖testShift N v f x‖ ≤ ‖f (x-v)‖ := by
  rw [testShift,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_z_le _ _ _)

theorem testShift_L2 (N : ℕ) (v : Torus) {f : Torus → ℂ} (hf : OnCircle f) :
    OnCircle (testShift N v f) := by
  have hm : OnCircle (fun x => f (x-v)) := by
    simp only [sub_eq_add_neg]
    exact move_L2 (-v) hf
  have hz : Continuous (fun x => conj (z N (length N) x)) :=
    Complex.continuous_conj.comp (continuous_poly _ _)
  exact hm.mono (hz.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (Filter.Eventually.of_forall (testShift_bound N v f))

theorem testShift_integral (N : ℕ) (v : Torus) (T f : Torus → ℂ) :
    testIntegral (zTimes N v (move v T)) f = testIntegral T (testShift N v f) := by
  rw [testIntegral,testIntegral,← integral_add_right_eq_self
    (fun x => T x * conj (testShift N v f x)) v]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [zTimes,move,testShift,add_sub_cancel_right,map_mul,starRingEnd_self_apply]
  ring

theorem weightedShift_le (M Z N : ℕ) (v : Torus) {H : Torus → ℝ}
    (hH : Continuous H) (hp : ∀ y, 0 ≤ H y) {f : Torus → ℂ} (hf : OnCircle f) :
    weightedRow M Z (coverShift v H) (testShift N v f) ≤
      ∫ x, ‖f x‖^2*rowMass M Z (coverShift v H) (x+v) ∂haar := by
  have hc := coverShift_cont hH v
  have h1 := weighted_integrable M Z (testShift_L2 N v hf) hc
  have h2 := weighted_integrable M Z (move_L2 (-v) hf) hc
  have he : weightedRow M Z (coverShift v H) (move (-v) f) =
      ∫ x, ‖f x‖^2*rowMass M Z (coverShift v H) (x+v) ∂haar := by
    rw [weightedRow, ← integral_add_right_eq_self _ v]
    simp only [move,add_neg_cancel_right]
  rw [← he]
  refine integral_mono h1 h2 (fun x => ?_)
  have ht : ‖testShift N v f x‖ ≤ ‖move (-v) f x‖ := by
    rw [move,← sub_eq_add_neg]
    exact testShift_bound _ _ _ _
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) ht 2)
      (row_nonneg (H:=coverShift v H) (fun y => hp _) _ _ _)

theorem translated_bilinear {M Z N : ℕ} (hM : 0 < M) {a b : ℕ → ℂ}
    {f : Torus → ℂ} {H : Torus → ℝ} {A B U V : ℝ} (v : Torus)
    (ha : ∀ k ∈ interval M, ‖a k‖ ≤ A) (hb : ∀ s ∈ interval Z, ‖b s‖ ≤ B)
    (hf : OnCircle f) (hH : Continuous H) (hp : ∀ x, 0 ≤ H x)
    (hs : ∀ x, f x ≠ 0 → 1 ≤ H x) (hl : BandLimited H N)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (ht : ∀ n ∈ Icc 1 N, (n.divisors.card:ℝ) ≤ V)
    (hw : ∀ d : ℕ, 0 < d → d*Z ≤ N → windowMass d Z v f ≤ U) :
    ‖testIntegral (zTimes N v (move v (bilinear M Z a b))) f‖^2 ≤
      2*(M:ℝ)*A^2*B^2 *
        (whole f * ((Z:ℝ)^2 * ‖hCoeff H 0‖) + V * coeffMass H N * U) := by
  have he : ∀ x, testShift N v f x ≠ 0 → 1 ≤ coverShift v H x := by
    intro x hx
    exact hs _ (right_ne_zero_of_mul hx)
  rw [testShift_integral]
  have hc := coverShift_cont hH v
  have h := bilinear_test hM ha hb (testShift_L2 N v hf) hc (fun _ => hp _) he
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hm := row_integral_bound hM hc (band_move hl v) v hf hU hV ht hw
  rw [mass_move,coeff_norm_move] at hm
  exact (weightedShift_le _ _ _ _ hH hp hf).trans hm

end K3
end

/-! Bilinear sums of type II. The bound N^(1-46σ) holds uniformly
over the two coefficient sequences and the rational translate. -/
noncomputable section
open MeasureTheory Filter Finset
namespace K3

structure Rectangle where
  M : ℕ
  Z : ℕ
  a : ℕ → ℂ
  b : ℕ → ℂ

def Rectangle.sum (r : Rectangle) := bilinear r.M r.Z r.a r.b

structure Rectangle.Good (r : Rectangle) (N i : ℕ) : Prop where
  left : 0 < r.M
  size : r.M * r.Z ≤ N
  block : BlockRange N i r.Z
  aBound : ∀ k ∈ interval r.M, ‖r.a k‖ ≤ power N sigmaScale
  bBound : ∀ s ∈ interval r.Z, ‖r.b s‖ ≤ power N sigmaScale

def TypeIITest (N q i : ℕ) [NeZero q] (e : ℝ) (v : Torus) (r : Rectangle) :=
  testIntegral (zTimes N v (move v r.sum)) (trimmed N q i e)

def TypeIIEstimate (q i : ℕ) [NeZero q] (e : ℝ) : Prop :=
  EventuallyEven fun N => ∀ v : ZMod q, ∀ r : Rectangle, r.Good N i →
    ‖TypeIITest N q i e (shift v) r‖ ≤ power N (1-46*sigmaScale)

theorem typeII_single {N q i : ℕ} [NeZero q] (hn : 0 < N) (hc : (4:ℝ) ≤ power N sigmaScale)
    {e : ℝ} (hv : whole (trimmed N q i e) ≤ power N (1+sigmaScale))
    (ht : ∀ n ∈ Icc 1 N, (n.divisors.card:ℝ) ≤ power N sigmaScale)
    (v : ZMod q) (r : Rectangle) (hr : r.Good N i)
    (hw : ∀ d : ℕ, 0 < d → d*r.Z ≤ N →
      windowMass d r.Z (shift v) (trimmed N q i e) ≤ power N (1+sigmaScale))
    {H : Torus → ℝ} (hH : Covers N i H) (h0 : (r.Z:ℝ)*‖hCoeff H 0‖ ≤ saving N)
    (h1 : coeffMass H N ≤ (r.Z:ℝ)*saving N) :
    ‖TypeIITest N q i e (shift v) r‖ ≤ power N (1-46*sigmaScale) := by
  have hs : ∀ x, trimmed N q i e x ≠ 0 → 1 ≤ H x :=
    fun x hx => hH.major x (by by_contra h;exact hx (trimmed_support _ _ _ _ x h))
  have hu := translated_bilinear hr.left (shift v) hr.aBound hr.bBound
    (trimmed_L2 N q i e) hH.cont hH.nonneg hs hH.degree
    (power_nonneg _ _) (power_nonneg _ _) ht hw
  have hz : (r.Z:ℝ)^2 * ‖hCoeff H 0‖ ≤ (r.Z:ℝ)*saving N := by
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)
  apply le_of_sq_le_sq _ (power_nonneg _ _)
  refine hu.trans (le_trans ?_ (scaled_gain hn hr.size hc))
  have h2 := power_nonneg N sigmaScale
  have h3 := power_nonneg N (1+sigmaScale)
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hv hz (by positivity) h3)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) h3)) (by positivity)

theorem typeII_estimate {q i : ℕ} [NeZero q] {e : ℝ} (he : 0 < e)
    (hs : StepBound) (hc : SpectralCover i)
    (hb : LinearBound fun N => whole (trimmed N q i e)) :
    TypeIIEstimate q i e := by
  have hv := full_small hb sigma_pos
  have hw := window_estimate_of_step hs q i he sigmaScale sigma_pos
  unfold TypeIIEstimate EventuallyEven at *
  filter_upwards [const_power q gamma_pos,spectral_bound hc,hv,hw,tau_uniform sigma_pos 1 le_rfl,
      const_power 4 sigma_pos,eventually_gt_atTop 0] with N hq hH hN hz ht h4 hn hev
  intro v r hr
  have hq' : q ≤ r.Z := by exact_mod_cast hq.trans hr.block.1
  obtain ⟨H,hm,h0,h1⟩ := hH _ hr.block
  have hu (n : ℕ) (h : n ∈ Icc 1 N) : (n.divisors.card:ℝ) ≤ power N sigmaScale := by
    simpa only [pow_one] using ht n (mem_Icc.mp h).1 (mem_Icc.mp h).2
  exact typeII_single hn h4 (hN hev) hu v r hr
    (fun d hd h => hz v d r.Z hd hq' h) hm h0 h1

end K3
end

/-! The type I integral in §6. A logarithmic loss in the first
summand is absorbed in the extra γ, and the second is bounded by
the same envelope as in the definition of the test function. -/
noncomputable section
open Filter MeasureTheory
namespace K3

def outerSize (N i : ℕ) := power N (meshH i + 2*gamma)

def TypeIPoint (i : ℕ) (T : ℕ → Torus → ℂ) : Prop :=
  (∀ N, Continuous (T N)) ∧
  ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, ∀ x : Torus,
    ‖T N x‖ ≤ outerSize N i + envelope N e x

theorem range_exponent (i : ℕ) :
    (-meshT i - kSmall) + (meshH i + 2*gamma)*2 = 1 - 6*gamma := by
  unfold meshH gamma kSmall
  ring

theorem measure_cost {i : ℕ} (h : LayerMeasure i) :
    Sublinear fun N => haar.real (layerSet N i)*outerSize N i^2 := by
  obtain ⟨C,hC,h⟩ := h
  have hl : 1 - 6*gamma < 1 := by linarith only [gamma_pos]
  apply ((subpower hl).mul C hC.le).mono
  unfold EventuallyEven
  filter_upwards [h,eventually_gt_atTop 0] with N hN hn _
  refine (mul_le_mul_of_nonneg_right hN (sq_nonneg (outerSize N i))).trans_eq ?_
  rw [outerSize,mul_assoc,power_pow hn, power_mul hn,Nat.cast_ofNat,range_exponent]

theorem typeI_finite {N i : ℕ} {e : ℝ} {T : Torus → ℂ} (ht : Continuous T)
    (h : ∀ x, ‖T x‖ ≤ outerSize N i + envelope N e x) (v : Torus) :
    onSet (largeArc N i) (move v T) ≤
      2 * (haar.real (layerSet N i)*outerSize N i ^ 2 +
        ∫ x in largeArc N i, (envelope N e (x+v))^2 ∂haar) := by
  have he : Continuous fun x : Torus => envelope N e (x+v)^2 :=
    ((continuous_envelope N e).comp (continuous_id.add continuous_const)).pow 2
  have ha := (integrable_const (μ:=haar.restrict (largeArc N i)) (outerSize N i^2))
  have hb := (circle_int he).integrableOn (s:=largeArc N i)
  calc
    _ ≤ ∫ x in largeArc N i, 2*(outerSize N i^2 + envelope N e (x+v)^2) ∂haar := by
      apply integral_mono (int_sq (continuous_L2 (continuous_move _ ht))).integrableOn
        ((ha.add hb).const_mul 2)
      intro x
      refine (pow_le_pow_left₀ (norm_nonneg _) (h (x+v)) 2).trans ?_
      dsimp only [Pi.add_apply]
      nlinarith only [sq_nonneg (outerSize N i - envelope N e (x+v))]
    _ = 2*(haar.real (largeArc N i)*outerSize N i ^ 2 +
        ∫ x in largeArc N i, (envelope N e (x+v))^2 ∂haar) := by
      rw [integral_const_mul, integral_add ha hb,setIntegral_const,smul_eq_mul]
    _ ≤ _ := by
      have hm : largeArc N i ⊆ layerSet N i := Set.sdiff_subset
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
        (measureReal_mono hm) (sq_nonneg _)) le_rfl) (by norm_num)

theorem typeI_integral {q i : ℕ} [NeZero q] {T : ℕ → Torus → ℂ} {e : ℝ}
    (he : 0 < e) (ht : TypeIPoint i T) (hm : LayerMeasure i) (hu : Tube q i e)
    (j : ZMod q) : Sublinear fun N => onSet (largeArc N i) (move (shift j) (T N)) := by
  apply (((measure_cost hm).add (hu j)).mul 2 (by norm_num)).mono
  unfold EventuallyEven
  filter_upwards [ht.2 e he] with N hN _
  exact typeI_finite (ht.1 N) hN (shift j)

theorem typeI_test {q i : ℕ} [NeZero q] {T : ℕ → Torus → ℂ} {e : ℝ}
    (he : 0 < e) (ht : TypeIPoint i T) (hm : LayerMeasure i) (hu : Tube q i e)
    (hf : LinearBound fun N => whole (trimmed N q i e)) (j : ZMod q) :
    Sublinear fun N => ‖testIntegral (zTimes N (shift j) (move (shift j) (T N)))
      (trimmed N q i e)‖ := by
  have hl (N : ℕ) := continuous_L2 (continuous_move (shift j) (ht.1 N))
  exact test_small (V:=fun N => largeArc N i) (a:=fun N =>
      zTimes N (shift j) (move (shift j) (T N)))
    (fun N => mul_wave_L2 (hl N) N (shift j)) (fun _ => trimmed_L2 _ _ _ _)
    (fun N => trimmed_out _ _ _ _)
    ((typeI_integral he ht hm hu j).of_le fun N => onSet_mul_wave_le _ (hl N) _ _) hf

end K3
end

/-! Finite linear combinations of the rectangular sums in (6.9).
The last argument is an upper bound for the sum of absolute values of
the multipliers. It is independent of the function used to test the sum. -/
noncomputable section
open Finset MeasureTheory Filter
namespace K3

inductive Rectangles (N i : ℕ) : (Torus → ℂ) → ℝ → Prop where
  | zero : Rectangles N i 0 0
  | single (r : Rectangle) (h : r.Good N i) : Rectangles N i r.sum 1
  | add {f g : Torus → ℂ} {A B : ℝ} (hf : Rectangles N i f A)
      (hg : Rectangles N i g B) : Rectangles N i (f+g) (A+B)
  | scale (c : ℂ) {f : Torus → ℂ} {A : ℝ} (hf : Rectangles N i f A) :
      Rectangles N i (fun x => c * f x) (‖c‖ * A)
  | weaken {f : Torus → ℂ} {A B : ℝ} (h : Rectangles N i f A)
      (hle : A ≤ B) : Rectangles N i f B

theorem Rectangles.cont {N i : ℕ} {f : Torus → ℂ} {A : ℝ} (h : Rectangles N i f A) :
    Continuous f := by
  induction h with
  | zero => exact continuous_const
  | single => exact bilinear_cont _ _ _ _
  | add _ _ h1 h2 => exact h1.add h2
  | scale _ _ ih => exact continuous_const.mul ih
  | weaken _ _ ih => exact ih

theorem rect_sum {N i : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Torus → ℂ}
    {a : ι → ℝ} (h : ∀ j ∈ s, Rectangles N i (f j) (a j)) :
    Rectangles N i (fun x => ∑ j ∈ s, f j x) (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Rectangles.zero
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))

theorem z_move_cont (N : ℕ) (v : Torus) {f : Torus → ℂ} (hf : Continuous f) :
    Continuous (zTimes N v (move v f)) :=
  (continuous_move v (continuous_poly _ _)).mul (continuous_move v hf)

theorem z_test_add (N : ℕ) (v : Torus) {f g b : Torus → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hb : OnCircle b) :
    testIntegral (zTimes N v (move v (f+g))) b =
    testIntegral (zTimes N v (move v f)) b + testIntegral (zTimes N v (move v g)) b := by
  have hi := test_int (continuous_L2 (z_move_cont N v hf)) hb
  have hj := test_int (continuous_L2 (z_move_cont N v hg)) hb
  unfold testIntegral
  rw [← integral_add hi hj]
  simp only [zTimes,move,Pi.add_apply,mul_add,add_mul]

theorem z_test_scale (N : ℕ) (v : Torus) (c : ℂ) (f b : Torus → ℂ) :
    testIntegral (zTimes N v (move v (fun x => c * f x))) b =
    c * testIntegral (zTimes N v (move v f)) b := by
  have he : zTimes N v (move v (fun x => c * f x)) =
      fun x => c * zTimes N v (move v f) x := by
    funext x
    exact mul_left_comm _ _ _
  rw [he,test_const]

theorem Rectangles.test_bound {N i : ℕ} {f : Torus → ℂ} {A : ℝ}
    (hr : Rectangles N i f A) (v : Torus) {b : Torus → ℂ} (hb : OnCircle b)
    {U : ℝ} (hu : 0 ≤ U)
    (h : ∀ r : Rectangle, r.Good N i → ‖testIntegral (zTimes N v (move v r.sum)) b‖ ≤ U) :
    ‖testIntegral (zTimes N v (move v f)) b‖ ≤ A * U := by
  induction hr with
  | zero => simp [zTimes,move,testIntegral]
  | single r hh => simpa only [one_mul] using h r hh
  | add ha hc h1 h2 =>
    rw [z_test_add _ _ ha.cont hc.cont hb,add_mul]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  | scale c _ ih =>
    rw [z_test_scale,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
  | weaken _ hle ih => exact ih.trans (mul_le_mul_of_nonneg_right hle hu)

def Decomposition (i : ℕ) : Prop :=
  ∃ T : ℕ → Torus → ℂ, TypeIPoint i T ∧
    ∀ᶠ N : ℕ in atTop,
      Rectangles N i (poly N (W N i) - T N) (power N sigmaScale)

theorem rectangles_small {i q : ℕ} [NeZero q] {e : ℝ} (h : TypeIIEstimate q i e)
    {R : ℕ → Torus → ℂ}
    (hs : ∀ᶠ N : ℕ in atTop, Rectangles N i (R N) (power N sigmaScale))
    (j : ZMod q) :
    Sublinear fun N => ‖testIntegral (zTimes N (shift j) (move (shift j) (R N))) (trimmed N q i e)‖ := by
  apply (subpower (show sigmaScale + (1-46*sigmaScale) < 1 by linarith only [sigma_pos])).mono
  unfold TypeIIEstimate EventuallyEven at *
  filter_upwards [h,hs,eventually_gt_atTop 0] with N hN hR hn hev
  exact ((hR.test_bound (shift j) (trimmed_L2 N q i e) (power_nonneg _ _) (hN hev j))).trans_eq
    (power_mul hn _ _)

theorem test_W_of_decomposition {q i : ℕ} [NeZero q] {e : ℝ}
    (he : 0 < e) (hs : StepBound) (hm : LayerMeasure i) (hc : SpectralCover i)
    (hu : Tube q i e) (hf : LinearBound fun N => whole (trimmed N q i e))
    (hd : Decomposition i) : TestedW q i e := by
  obtain ⟨T,ht,hr⟩ := hd
  have hh := typeII_estimate he hs hc hf
  intro j
  have h1 := typeI_test he ht hm hu hf j
  have h2 := rectangles_small hh (R:=fun N => poly N (W N i) - T N) hr j
  apply (h1.add h2).of_le
  intro N
  have eq := z_test_add N (shift j) (ht.1 N) ((continuous_poly N (W N i)).sub (ht.1 N))
    (trimmed_L2 N q i e)
  rw [add_sub_cancel] at eq
  rw [eq]
  exact norm_add_le _ _

end K3
end

/-! A lattice-point proof of the estimate for sums of type I.
The determinant is integral. On each line the order of the signed
second coordinate is determined by the shortest vector. -/
noncomputable section
open Finset
namespace K3

theorem spaced_card {α : Type*} [LinearOrder α] (s : Finset α) (f : α → ℝ)
    {δ R : ℝ} (hd : 0 < δ) (hr : 0 ≤ R)
    (hf : ∀ j ∈ s, 0 ≤ f j ∧ f j ≤ R)
    (h : ∀ i ∈ s, ∀ j ∈ s, i < j → δ ≤ f j - f i) :
    (s.card:ℝ) * δ ≤ R + δ := by
  let g := fun i => ⌊f i / δ⌋₊
  have hg : ∀ i ∈ s, ∀ j ∈ s, i < j → g i < g j := by
    intro i hi j hj hij
    have hu := Nat.floor_le (div_nonneg (hf i hi).1 hd.le)
    have he : (↑(g i+1:ℕ):ℝ) ≤ f j / δ := by
      rw [Nat.cast_add,Nat.cast_one,le_div_iff₀ hd]
      have ha := (le_div_iff₀ hd).mp hu
      unfold g
      linarith only [ha,h i hi j hj hij]
    exact Nat.le_floor he
  have inj : Set.InjOn g (s : Set α) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact ((hg i hi j hj h).ne he).elim
    · exact h
    · exact ((hg j hj i hi h).ne he.symm).elim
  have hle : s.card ≤ (range (⌊R/δ⌋₊+1)).card :=
    card_le_card_of_injOn g (fun i hi => mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (hf i hi).2 hd.le)))) inj
  rw [card_range] at hle
  have hh : (s.card:ℝ) ≤ (⌊R/δ⌋₊:ℝ)+1 := by exact_mod_cast hle
  have he := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hr hd.le))
  linarith only [he,mul_le_mul_of_nonneg_right hh hd.le]

def signedRep (x : Torus) (k : ℕ) : ℝ := (short_rep (k • x)).choose

theorem signedRep_eq (x : Torus) (k : ℕ) :
    (signedRep x k : Torus) = k • x := (short_rep (k • x)).choose_spec.1

theorem signedRep_norm (x : Torus) (k : ℕ) : |signedRep x k| = ‖k • x‖ :=
  (short_rep (k • x)).choose_spec.2.1

theorem rep_dist (x : Torus) {i j : ℕ} (h : i ≤ j) :
    ‖(j-i) • x‖ ≤ |signedRep x j - signedRep x i| := by
  have he : (((signedRep x j - signedRep x i:ℝ)):Torus) = (j-i) • x := by
    rw [AddCircle.coe_sub,signedRep_eq,signedRep_eq,sub_eq_iff_eq_add,← add_smul,Nat.sub_add_cancel h]
  rw [← he,UnitAddCircle.norm_eq]
  simpa only [Int.cast_zero,sub_zero] using round_le (signedRep x j - signedRep x i) 0

theorem determinant_integral (x : Torus) (q j : ℕ) :
    ∃ n : ℤ, (n:ℝ) = q * signedRep x j - j * signedRep x q := by
  have he : (((q * signedRep x j - j * signedRep x q:ℝ)):Torus) = 0 := by
    rw [AddCircle.coe_sub, ← nsmul_eq_mul,← nsmul_eq_mul,
      AddCircle.coe_nsmul,AddCircle.coe_nsmul,signedRep_eq,signedRep_eq,
      ← mul_smul,← mul_smul,Nat.mul_comm q,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp he
  rw [zsmul_eq_mul,mul_one] at hn
  exact ⟨n,hn⟩

def detIndex (x : Torus) (q j : ℕ) : ℤ := (determinant_integral x q j).choose

theorem detIndex_eq (x : Torus) (q j : ℕ) :
    (detIndex x q j:ℝ) = q * signedRep x j - j * signedRep x q :=
  (determinant_integral x q j).choose_spec

def lineCoord (x : Torus) (q : ℕ) (X T : ℝ) (j : ℕ) : ℝ :=
  1 + X*j + T*(if 0 ≤ signedRep x q then signedRep x j else -signedRep x j)

theorem line_diff (x : Torus) {q i j : ℕ} (hq : 0 < q) (hi : i < j)
    (he : detIndex x q i = detIndex x q j) (X T : ℝ) :
    lineCoord x q X T j - lineCoord x q X T i =
      X*((j-i:ℕ):ℝ) + T*|signedRep x j - signedRep x i| := by
  have hi' : (i:ℝ) ≤ j := by exact_mod_cast hi.le
  have h1 := congrArg (fun n : ℤ => (n:ℝ)) he
  rw [detIndex_eq,detIndex_eq] at h1
  have h2 : (q:ℝ)*(signedRep x j - signedRep x i) = (j-(i:ℝ))*signedRep x q := by
    linarith only [h1]
  have hp : (0:ℝ) < q := by positivity
  rw [Nat.cast_sub hi.le,lineCoord,lineCoord]
  by_cases h : 0 ≤ signedRep x q
  · have hu := nonneg_of_mul_nonneg_right
      (h2.symm ▸ mul_nonneg (sub_nonneg.mpr hi') h : 0 ≤ (q:ℝ)*(signedRep x j - signedRep x i)) hp
    rw [ite_eq_left h,ite_eq_left h,abs_of_nonneg hu];ring
  · have hu := nonpos_of_mul_nonpos_right
      (h2.symm ▸ mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi') (le_of_not_ge h) :
        (q:ℝ)*(signedRep x j - signedRep x i) ≤ 0) hp
    rw [ite_eq_right h,ite_eq_right h,abs_of_nonpos hu];ring

theorem line_bounds {x : Torus} (q : ℕ) {X T : ℝ} {j : ℕ} (hx : 0 < X) (ht : 0 < T)
    (h1 : X*j ≤ 1) (h2 : T*‖j • x‖ ≤ 1) :
    0 ≤ lineCoord x q X T j ∧ lineCoord x q X T j ≤ 3 := by
  have hl : |T*signedRep x j| ≤ 1 := by rw [abs_mul,abs_of_pos ht,signedRep_norm]; exact h2
  have hu := mul_nonneg hx.le (Nat.cast_nonneg (α:=ℝ) j)
  rw [abs_le] at hl
  unfold lineCoord
  split <;> constructor <;> linarith only [h1,hu,hl.1,hl.2]

end K3
end

/-! Counting the multiples l x in a short interval. The bound includes the
origin only through B and so avoids a separate term of size N. -/
noncomputable section
open Finset
namespace K3

def scaleCost (x : Torus) (X T : ℝ) (j : ℕ) := X*j + T*‖j • x‖

theorem fibre_count {K q : ℕ} (x : Torus) {X T : ℝ} (hx : 0 < X) (ht : 0 < T)
    (hq : 0 < q) {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 2)
    (hmin : ∀ j ∈ Icc 1 K, δ ≤ scaleCost x X T j)
    (s : Finset ℕ) (hs : s ⊆ Icc 1 K)
    (hg : ∀ j ∈ s, X*j ≤ 1 ∧ T*‖j • x‖ ≤ 1)
    (n : ℤ) : (((s.filter fun j => detIndex x q j = n).card:ℝ) * δ) ≤ 5 := by
  let v := s.filter fun j => detIndex x q j = n
  have hb (j : ℕ) (hj : j ∈ v) : 0 ≤ lineCoord x q X T j ∧ lineCoord x q X T j ≤ 3 := by
    obtain ⟨h1,h2⟩ := hg j (mem_filter.mp hj).1
    exact line_bounds _ hx ht h1 h2
  refine (spaced_card v _ hd (by norm_num : (0:ℝ) ≤ 3) hb ?_).trans (by linarith only [hu])
  intro i hi j hj hij
  have h1 := (mem_Icc.mp (hs (mem_filter.mp hj).1)).2
  rw [line_diff x hq hij ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)]
  exact (hmin (j-i) (mem_Icc.mpr (by omega))).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (rep_dist x hij.le) ht.le))

theorem index_bound {K q j : ℕ} (x : Torus) {X T : ℝ} (ht : 0 < T) (hK : 1 ≤ K*X)
    (hj : j ≤ K) (hb : T * ‖j • x‖ ≤ 1) :
    |(detIndex x q j:ℝ)| ≤ (K:ℝ) * scaleCost x X T q / T := by
  rw [le_div_iff₀ ht,detIndex_eq]
  apply (mul_le_mul_of_nonneg_right (abs_sub _ _) ht.le).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),
    signedRep_norm,signedRep_norm,scaleCost]
  have h1 := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) q)
  have h2 := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α:=ℝ) q)
  have h4 := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hj : (j:ℝ) ≤ K) (mul_nonneg ht.le (norm_nonneg (q • x)))
  linarith only [h1,h2,h4]

theorem integer_image_bound (s : Finset ℕ) (f : ℕ → ℤ) {R : ℝ} (hr : 0 ≤ R)
    (hf : ∀ j ∈ s, |(f j:ℝ)| ≤ R) : ((s.image f).card:ℝ) ≤ 2*R + 1 := by
  have h1 (n : ℤ) (hn : n ∈ s.image f) : 0 ≤ (n:ℝ)+R ∧ (n:ℝ)+R ≤ 2*R := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    have h := abs_le.mp (hf j hj)
    constructor <;> linarith only [h.1,h.2]
  have h2 (m : ℤ) (_ : m ∈ s.image f) (n : ℤ) (_ : n ∈ s.image f) (hm : m < n) :
      (1:ℝ) ≤ ((n:ℝ)+R) - (m+R) := by
    have h0 : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
    linarith only [h0]
  simpa only [mul_one] using spaced_card (s.image f) (fun n => (n:ℝ)+R)
    one_pos (mul_nonneg (by norm_num) hr) h1 h2

theorem lattice_count {N K : ℕ} (hn : 0 < N) (x : Torus) {X T : ℝ}
    (hx : 0 < X) (ht : 0 < T) (hK : 1 ≤ K*X) (hnx : T ≤ N*X)
    (s : Finset ℕ) (hs : s ⊆ Icc 1 K)
    (hg : ∀ j ∈ s, X*j ≤ 1 ∧ T*‖j • x‖ ≤ 1) :
    (s.card:ℝ)*T ≤ 10*(K:ℝ) + 5*((N:ℝ)/arcB N x) := by
  have hp := B_pos N x
  by_cases h0 : s.Nonempty
  · obtain ⟨a,ha⟩ := h0
    obtain ⟨q,hq,hmin⟩ := exists_min_image (Icc 1 K) (scaleCost x X T) ⟨a,hs ha⟩
    let δ := scaleCost x X T q
    have hq' : 0 < q := (mem_Icc.mp hq).1
    have hd : 0 < δ := by unfold δ scaleCost; positivity
    have hu : δ ≤ 2 := by
      apply (hmin a (hs ha)).trans
      unfold scaleCost
      linarith only [(hg _ ha).1,(hg _ ha).2]
    let I := s.image (detIndex x q)
    have hI : (I.card:ℝ) ≤ 2*((K:ℝ)*δ/T)+1 :=
      integer_image_bound s _ (by positivity) fun j hj =>
        index_bound x ht hK (mem_Icc.mp (hs hj)).2 (hg _ hj).2
    have hsum : (s.card:ℝ)*δ ≤ (I.card:ℝ)*5 := by
      have hm : (s:Set ℕ).MapsTo (detIndex x q) (I:Set ℤ) :=
        fun j hj => mem_image_of_mem _ hj
      rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum,sum_mul,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun n _ => fibre_count x hx ht hq' hd hu hmin s hs hg n
    have hstep : (s.card:ℝ)*T ≤ 10*(K:ℝ)+5*(T/δ) := by
      apply (mul_le_mul_iff_left₀ hd).mp
      have he := mul_le_mul_of_nonneg_right hsum ht.le
      have hf := (mul_le_mul_iff_left₀ ht).mpr hI
      rw [add_mul,mul_assoc 2,div_mul_cancel₀ _ ht.ne'] at hf
      rw [add_mul,mul_assoc 5,div_mul_cancel₀ _ hd.ne']
      linarith only [he,hf]
    have hprice : T/δ ≤ (N:ℝ)/arcB N x := by
      rw [div_le_div_iff₀ hd hp]
      have hl := mul_le_mul_of_nonneg_left (B_le N q hq' x) ht.le
      have hr := mul_le_mul_of_nonneg_right hnx (Nat.cast_nonneg (α:=ℝ) q)
      unfold δ scaleCost
      linarith only [hl,hr]
    exact hstep.trans (by gcongr)
  · rw [not_nonempty_iff_eq_empty.mp h0,card_empty,Nat.cast_zero,zero_mul]
    positivity

end K3
end

/-! A uniform bound for the sum of the absolute values of the
geometric progressions. Each length may be chosen separately. -/
noncomputable section
open Filter Finset
namespace K3

theorem large_blocks {N K : ℕ} (hn : 0 < N) (hk : 0 < K) (x : Torus)
    (H : ℕ → ℕ) (hl : ∀ j ∈ Icc 1 K, j * H j ≤ N)
    (T : ℝ) (ht : 0 < T) :
    (((Icc 1 K).filter fun j => T ≤ ‖block j (H j) x‖).card:ℝ)*T ≤
      10*(K:ℝ) + 5*((N:ℝ)/arcB N x) := by
  let X := max (1/(K:ℝ)) (T/N)
  have hp : (0:ℝ) < K := by positivity
  have hv : (0:ℝ) < N := by positivity
  have hx : 0 < X := (one_div_pos.mpr hp).trans_le (le_max_left _ _)
  have hK : 1 ≤ K*X := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp (le_max_left _ _)
  have hn' : T ≤ N*X := by
    rw [mul_comm]
    exact (div_le_iff₀ hv).mp (le_max_right _ _)
  refine lattice_count hn x hx ht hK hn' _ (filter_subset _ _) ?_
  intro j hj
  obtain ⟨hj,hm⟩ := mem_filter.mp hj
  have h1 : (j:ℝ)*H j ≤ N := by exact_mod_cast hl j hj
  have h2 := mul_le_mul_of_nonneg_left (hm.trans (block_bound _ _ _)) (Nat.cast_nonneg (α:=ℝ) j)
  have h3 : (j:ℝ) ≤ K := by exact_mod_cast (mem_Icc.mp hj).2
  refine ⟨?_,?_⟩
  · unfold X
    rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
    apply max_le
    · rw [one_div,inv_mul_le_iff₀ hp,mul_one];exact h3
    · rw [div_mul_eq_mul_div,div_le_one hv,mul_comm];exact h2.trans h1
  · exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans
      ((block_geom_bound _ _ _).trans (by norm_num))

theorem dyadic_ge {N : ℕ} {v : ℝ} (hv : v ≤ N) :
    v ≤ 1 + ∑ k ∈ range (Nat.log 2 N + 1),
      (if (2:ℝ)^k ≤ v then 2*(2:ℝ)^k else 0) := by
  have h0 (k : ℕ) : (0:ℝ) ≤ if (2:ℝ)^k ≤ v then 2*(2:ℝ)^k else 0 :=
    ite_nonneg (by positivity) le_rfl
  by_cases h : v < 1
  · exact h.le.trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => h0 _))
  have hp : 1 ≤ v := le_of_not_gt h
  let k := Nat.log 2 ⌊v⌋₊
  have hu : 1 ≤ ⌊v⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hp)
  have hl : ⌊v⌋₊ ≤ N := Nat.floor_le_of_le hv
  have hk : k ∈ range (Nat.log 2 N + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hl))
  have ha : (2:ℝ)^k ≤ v := by
    apply le_trans _ (Nat.floor_le (by linarith only [hp] : 0 ≤ v))
    exact_mod_cast Nat.pow_log_le_self 2 (show ⌊v⌋₊ ≠ 0 from by omega)
  have hb : v < 2*(2:ℝ)^k := by
    apply lt_of_lt_of_le (Nat.lt_floor_add_one v)
    have he : ⌊v⌋₊ + 1 ≤ 2 * 2^k := by
      rw [mul_comm,← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide : 1<2) _
    exact_mod_cast he
  refine (le_add_of_nonneg_of_le (by norm_num : (0:ℝ) ≤ 1) ?_)
  have he := single_le_sum (s:=range (Nat.log 2 N + 1))
    (f:=fun k => if (2:ℝ)^k ≤ v then 2*(2:ℝ)^k else 0) (fun j _ => h0 j) hk
  rw [ite_eq_left ha] at he
  exact hb.le.trans he

theorem block_sum_finite {N K : ℕ} (hn : 0 < N) (hk : 0 < K) (x : Torus)
    (H : ℕ → ℕ) (hl : ∀ j ∈ Icc 1 K, j * H j ≤ N) :
    (∑ j ∈ Icc 1 K, ‖block j (H j) x‖) ≤ (K:ℝ) +
      ((Nat.log 2 N:ℝ)+1)*(2*(10*(K:ℝ) + 5*((N:ℝ)/arcB N x))) := by
  have hv (j) (hj : j ∈ Icc 1 K) : ‖block j (H j) x‖ ≤ N := by
    refine (block_bound _ _ _).trans ?_
    exact_mod_cast (Nat.le_mul_of_pos_left (H j) (mem_Icc.mp hj).1).trans (hl j hj)
  apply (sum_le_sum fun j hj => dyadic_ge (hv j hj)).trans
  rw [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one,sum_comm]
  refine add_le_add le_rfl ?_
  have hh : ((Nat.log 2 N:ℝ)+1)*(2*(10*(K:ℝ)+5*((N:ℝ)/arcB N x))) =
      ∑ _k ∈ range (Nat.log 2 N+1), 2*(10*(K:ℝ)+5*((N:ℝ)/arcB N x)) := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [hh]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have he := large_blocks hn hk x H hl ((2:ℝ)^k) (by positivity)
  linarith only [he]

/-- A single logarithm suffices for the use of (4.11) in this proof. -/
theorem block_sum_le {N K : ℕ} (hn : 0 < N) (hn' : 1 ≤ logn N) (x : Torus)
    (H : ℕ → ℕ) (hl : ∀ j ∈ Icc 1 K, j * H j ≤ N) :
    (∑ j ∈ Icc 1 K, ‖block j (H j) x‖) ≤
    61 * logn N * ((K:ℝ) + (N:ℝ)/arcB N x) := by
  have hb := B_pos N x
  have hp : 0 < logn N := zero_lt_one.trans_le hn'
  have h1 := div_nonneg (Nat.cast_nonneg N) hb.le
  by_cases hk : 0 < K
  · apply (block_sum_finite hn hk x H hl).trans
    have he := mul_le_mul_of_nonneg_right (natlog_bound le_rfl hn hn')
      (show 0 ≤ 2*(10*(K:ℝ)+5*((N:ℝ)/arcB N x)) by positivity)
    linarith only [he,mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α:=ℝ) K),
      mul_nonneg hp.le h1]
  · have he : K = 0 := by omega
    rw [he,show Icc 1 0 = (∅ : Finset ℕ) by decide,sum_empty];positivity

end K3
end
