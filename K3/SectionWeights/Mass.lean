import K3.SectionWeights.Profile

/-! # The section integral for a general weight

Use the disjoint prime rectangles and the section parametrization of
§7.1. Only local constancy off finitely many proper hyperplanes is
required to pass to the upper limit. -/

noncomputable section
open Finset Filter MeasureTheory K3.Slice
open scoped Classical Topology
namespace K3.SectionWeight

variable {k N i : ℕ} {p : Fin k → ℕ} {j : Fin k} {x y : Fin k → ℝ} {C : ℝ}

def density (P : Profile) (y : Fin k → ℝ) :=
  P.val k y / (∏ r, y r)

def target (P : Profile) (i : ℕ) (j : Fin k) (x : Fin k → ℝ) :=
  if x j ≤ 1 ∧ ∀ r, meshT i ≤ fill j x r then density P (fill j x) else 0

def cellBound (C : ℝ) (i k : ℕ) := C / meshT i^k

theorem target_measurable (P : Profile) (i : ℕ) (j : Fin k) :
    Measurable (target P i j) := by
  have hm : Measurable (fun y : Fin k → ℝ => density P y) :=
    (P.step k).measurable.div (Finset.measurable_fun_prod
      (f:=fun r (y : Fin k → ℝ) => y r) univ fun r _ => measurable_pi_apply r)
  exact Measurable.ite ((measurableSet_le (measurable_pi_apply j) measurable_const).inter
    ((fill_cont j).measurable (above_measurable _)))
    (hm.comp (fill_cont j).measurable) measurable_const

theorem density_bounds (P : Profile) (hi : i < 104) (hc : ∀ y, P.val k y ≤ C)
    (hy : ∀ r, meshT i ≤ y r) : 0 ≤ density P y ∧ density P y ≤ cellBound C i k := by
  have ht := mesh_pos hi
  have hv : meshT i^k ≤ ∏ r, y r := by
    simpa using prod_le_prod₀ (s:=univ) (f:=fun _ => meshT i)
      (fun _ _ => ht.le) (fun r _ => hy r)
  have h := pow_pos ht k
  exact ⟨div_nonneg (P.nonneg _ _) (h.le.trans hv),
    div_le_div₀ ((P.nonneg k y).trans (hc y)) (hc y) h hv⟩

theorem target_bounds (P : Profile) (hi : i < 104) (hc : ∀ y, P.val k y ≤ C)
    (j : Fin k) (x : Fin k → ℝ) :
    0 ≤ target P i j x ∧ target P i j x ≤ cellBound C i k := by
  rw [target]
  split
  · next h => exact density_bounds P hi hc h.2
  · exact ⟨le_rfl,div_nonneg ((P.nonneg k x).trans (hc x)) (pow_nonneg (mesh_pos hi).le _)⟩

theorem density_cont (P : Profile) (hi : i < 104)
    (hx : ∀ᶠ y in 𝓝 (fill j x), P.val k y = P.val k (fill j x))
    (hp : ∀ r, meshT i ≤ fill j x r) :
    ContinuousAt (fun y : Fin k → ℝ => density P y) (fill j x) := by
  have hv : ContinuousAt (P.val k) (fill j x) :=
    (continuousAt_const (y:=P.val k (fill j x))).congr (EventuallyEq.symm hx)
  have hq : Continuous (fun y : Fin k → ℝ => ∏ r, y r) := by fun_prop
  exact hv.div hq.continuousAt
    (prod_ne_zero_iff.mpr fun r _ => ((mesh_pos hi).trans_le (hp r)).ne')

def spread (P : Profile) (N i : ℕ) (j : Fin k) (x : Fin k → ℝ) :=
  ∑ p ∈ orderedPrimes N i k,
    (tile N p j).indicator (fun _ => density P (logs N p)) x

def orderedMass (P : Profile) (N i : ℕ) (k : ℕ) :=
  (∑ p ∈ orderedPrimes N i k, contribution P N p) / (N:ℝ)

theorem spread_integrable (N i : ℕ) (P : Profile) (j : Fin k) :
    Integrable (spread P N i j) (measure k) :=
  integrable_finsetSum _ fun _ _ =>
    (integrable_const _).indicator (tile_measurable _ _ _)

theorem single_mass (hi : i < 104) (hn : 0 < N) (hl : 0 < logn N)
    (hp : p ∈ orderedPrimes N i k) (P : Profile) (j : Fin k) (hs : tile N p j ⊆ domain k) :
    contribution P N p / N ≤
      ∫ x, (tile N p j).indicator (fun _ => density P (logs N p)) x ∂measure k := by
  have h0 : 0 < ∏ r, logs N p r :=
    prod_pos fun r _ => (mesh_pos hi).trans_le (coordinates hp hn hl r).1
  have h1 : 0 ≤ P.val k (logs N p) :=
    P.nonneg _ _
  rw [Slice.measure,setIntegral_indicator (tile_measurable _ _ _),Set.inter_eq_right.mpr hs,
    setIntegral_const,smul_eq_mul,density,contribution]
  apply le_trans _ (mul_le_mul_of_nonneg_right (volume_lower hp hn hl j)
    (div_nonneg h1 h0.le))
  apply le_of_eq
  field_simp

theorem spread_upper (primes : ProgressionError) (hi : i < 104) (P : Profile) (j : Fin k) :
    ∀ᶠ N : ℕ in atTop, orderedMass P N i k ≤
      ∫ x, spread P N i j x ∂measure k := by
  filter_upwards [eventually_gt_atTop 0,logn_pos,supported primes hi j] with N hn hl hs
  unfold orderedMass spread
  rw [sum_div,integral_finsetSum]
  · exact sum_le_sum fun p hp => single_mass hi hn hl hp P j (hs p hp)
  · exact fun _ _ => (integrable_const _).indicator (tile_measurable _ _ _)

theorem point_value (N i : ℕ) (P : Profile) (j : Fin k) (x : Fin k → ℝ) :
    spread P N i j x = 0 ∨ ∃ p ∈ orderedPrimes N i k, x ∈ tile N p j ∧
      spread P N i j x = density P (logs N p) := by
  by_cases he : ∃ p ∈ orderedPrimes N i k, x ∈ tile N p j
  · obtain ⟨p,hp,hx⟩ := he
    refine Or.inr ⟨p,hp,hx,?_⟩
    rw [spread,sum_eq_single_of_mem p hp,Set.indicator_of_mem hx]
    exact fun q _ hq => Set.indicator_of_notMem (fun he => hq (tile_unique he hx)) _
  · push Not at he
    exact Or.inl (sum_eq_zero fun p hp => Set.indicator_of_notMem (he p hp) _)

theorem price_lt (primes : ProgressionError) (hi : i < 104) (P : Profile) (hx : ∀ᶠ y in 𝓝 (fill j x), P.val k y = P.val k (fill j x))
    {b : ℝ} (hb : target P i j x < b) :
    ∀ᶠ N : ℕ in atTop, ∀ p ∈ orderedPrimes N i k, x ∈ tile N p j → density P (logs N p) < b := by
  by_cases ht : x j ≤ 1
  · by_cases hp : ∀ r, meshT i ≤ fill j x r
    · rw [target,ite_eq_left ⟨ht,hp⟩] at hb
      exact approaching j x ((density_cont P hi hx hp).tendsto.eventually_lt_const hb)
    · push Not at hp
      obtain ⟨r,hr⟩ := hp
      have ht := (continuous_apply r (A:=fun _ : Fin k => ℝ)).continuousAt (x:=fill j x)
      filter_upwards [approaching (i:=i) j x (ht.tendsto.eventually_lt_const hr),
        eventually_gt_atTop 0,logn_pos] with N h hn hl
      exact fun p hm hu => False.elim ((not_lt.mpr (coordinates hm hn hl r).1) (h p hm hu))
  · have ht' := lt_of_not_ge ht
    filter_upwards [top_bound primes hi j (show 0 < (x j-1)/2 by linarith)] with N hn
    exact fun p hp hy => False.elim (by linarith only [hn p hp x hy,ht'])

def major (P : Profile) (N i : ℕ) (j : Fin k) (x : Fin k → ℝ) :=
  max (target P i j x) (spread P N i j x)

theorem major_limit (primes : ProgressionError) (hi : i < 104) (P : Profile) (hc : ∀ y, P.val k y ≤ C)
    (hx : ∀ᶠ y in 𝓝 (fill j x), P.val k y = P.val k (fill j x)) :
    Tendsto (fun N => major P N i j x) atTop (𝓝 (target P i j x)) := by
  apply tendsto_order.mpr
  constructor
  · exact fun b hb => Eventually.of_forall fun N => hb.trans_le (le_max_left _ _)
  · intro b hb
    filter_upwards [price_lt primes hi P hx hb] with N hn
    apply max_lt hb
    rcases point_value N i P j x with he|⟨p,hp,ht,he⟩
    · rw [he]
      exact (target_bounds P hi hc j x).1.trans_lt hb
    · rw [he]
      exact hn _ hp ht

theorem major_bound (hi : i < 104) (P : Profile) (hc : ∀ y, P.val k y ≤ C) (j : Fin k)
    (hn : 0 < N) (hl : 0 < logn N) (x : Fin k → ℝ) :
    ‖major P N i j x‖ ≤ cellBound C i k := by
  obtain ⟨h0,h1⟩ := target_bounds P hi hc j x
  rw [Real.norm_eq_abs,major,abs_of_nonneg (h0.trans (le_max_left _ _))]
  apply max_le h1
  rcases point_value N i P j x with he|⟨p,hp,_,he⟩
  · rw [he]
    exact h0.trans h1
  · rw [he]
    exact (density_bounds P hi hc (fun r => (coordinates hp hn hl r).1)).2

theorem major_measurable (N i : ℕ) (P : Profile) (j : Fin k) :
    AEStronglyMeasurable (major P N i j) (measure k) :=
  ((target_measurable P i j).max (show Measurable (spread P N i j) from
    Finset.measurable_fun_sum _ fun p _ =>
      measurable_const.indicator (tile_measurable N p j))).aestronglyMeasurable

theorem mass_ceiling (primes : ProgressionError) (hi : i < 104) (P : Profile) (hc : ∀ y, P.val k y ≤ C) (j : Fin k)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, orderedMass P N i k ≤ (∫ x, target P i j x ∂measure k) + ε := by
  have hlim : Tendsto (fun N => ∫ x, major P N i j x ∂measure k) atTop
      (𝓝 (∫ x, target P i j x ∂measure k)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => cellBound C i k)
    · exact Eventually.of_forall fun _ => major_measurable _ _ _ _
    · filter_upwards [eventually_gt_atTop 0,logn_pos] with N hn hl
      exact Eventually.of_forall (major_bound hi P hc j hn hl)
    · exact integrable_const _
    · exact ae_restrict_of_ae (((P.step k).stable j).mono fun x hx => major_limit primes hi P hc hx)
  filter_upwards [spread_upper primes hi P j,eventually_gt_atTop 0,logn_pos,
    hlim.eventually_lt_const (lt_add_of_pos_right _ he)] with N hs hn hl ht
  have hm := Integrable.of_bound (major_measurable N i P j) (cellBound C i k)
    (Eventually.of_forall (major_bound hi P hc j hn hl))
  exact hs.trans ((integral_mono (spread_integrable _ _ _ _) hm
    (fun x => le_max_right _ _)).trans ht.le)

def integral (P : Profile) (i : ℕ) (k : ℕ) :=
  if h : 0 < k then ∫ x, target P i ⟨0,h⟩ x ∂measure k else 0

def mean (P : Profile) (i : ℕ) :=
  ∑ k ∈ listLengths i, integral P i k / (k.factorial:ℝ)

theorem gather (N i : ℕ) (P : Profile) :
    totalWeight N (ordered P i N) / N =
      ∑ k ∈ listLengths i, orderedMass P N i k / (k.factorial:ℝ) := by
  unfold totalWeight ordered
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun k _ => ?_
  have ht (p : Fin k → ℕ) (hp : p ∈ orderedPrimes N i k) :
      (∏ j, p j) ∈ Ioc 0 N := by
    exact mem_Ioc.mpr ⟨prod_pos (fun j _ => (member hp j).2.1.pos),(mem_filter.mp hp).2.1⟩
  rw [← sum_div,div_right_comm,orderedMass]
  exact congrArg (fun a : ℝ => a/N/k.factorial)
    (sum_fiberwise_of_maps_to (g:=fun p : Fin k → ℕ => ∏ j, p j) ht
      (fun p => contribution P N p))

theorem upper (primes : ProgressionError) {i : ℕ} (hi : i < 104) (P : Profile) :
    MassCeiling (ordered P i) (mean P i) := by
  intro ε he
  obtain ⟨C,_,hc⟩ := P.bounded
  have h0 : ∀ᶠ N : ℕ in atTop, ∀ k ∈ listLengths i,
      orderedMass P N i k / (k.factorial:ℝ) ≤ integral P i k / (k.factorial:ℝ) + ε/13 := by
    apply (listLengths i).eventually_all.mpr
    intro k hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hk).1
    have hf : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    filter_upwards [mass_ceiling primes hi P (hc k h2) ⟨0,h1⟩ (show 0 < ε/13*k.factorial by positivity)]
      with N hN
    rw [div_le_iff₀ hf,add_mul,div_mul_cancel₀ _ hf.ne',integral,dite_eq_left (show 0 < k from h1)]
    exact hN
  have hcard : (listLengths i).card ≤ 13 := (card_filter_le _ _).trans (by simp)
  filter_upwards [h0,eventually_gt_atTop 0] with N h hn
  rw [← div_le_iff₀ (by positivity : (0:ℝ)<N),gather]
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
    (by positivity : 0 ≤ ε/13)).trans_eq (by push_cast;ring))

end K3.SectionWeight
end
