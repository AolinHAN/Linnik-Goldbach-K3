import K3.LocalFactors.Orders
import K3.Sifted.Progressions
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # From tuples of primes to the section integral -/

/-! Lay out the logarithmic masses of the primes consecutively.
For one distinguished prime use the unweighted Chebyshev measure
instead, rescaled by the product of the other coordinates. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology
namespace K3.Slice

def theta (n : ℕ) := thetaAP 1 0 n

theorem theta_mono : Monotone theta := by
  intro a b h
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
    (fun p _ _ => ite_nonneg (theta_nonneg' p) le_rfl)

theorem theta_jump {p : ℕ} (hp : p.Prime) :
    theta p - theta (p-1) = logn p := by
  unfold theta thetaAP
  rw [Nat.sub_add_cancel hp.one_le,sum_range_succ,add_sub_cancel_left]
  simp [thetaEntry,Nat.ModEq,Nat.mod_one,primeLog,hp]

theorem theta_upper (primes : ProgressionError) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, theta n ≤ (1+ε)*n := by
  filter_upwards [theta_control primes,
    const_power (4/ε) (by norm_num : (0:ℝ)<0.4999),eventually_gt_atTop 0] with n ht h hn
  have ha := (abs_le.mp (ht 1 Nat.one_pos hn 0 (by decide) 0 n (by omega) le_rfl)).2
  rw [theta_interval (by omega)] at ha
  have hz : thetaAP 1 0 0 = 0 := by simp [thetaAP,thetaEntry,primeLog]
  rw [hz,Nat.totient_one,Nat.cast_zero,Nat.cast_one,div_one,zero_div,sub_zero,sub_zero] at ha
  rw [div_le_iff₀ he] at h
  have h1 := mul_le_mul_of_nonneg_right h (power_nonneg n 0.5001)
  rw [mul_right_comm, power_mul hn, show (0.4999:ℝ)+0.5001=1 by norm_num,power_one] at h1
  unfold theta
  linarith only [ha,h1]

theorem weighted_mono : Monotone logPrimeSum := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [logPrime_next]
  apply le_add_of_nonneg_right
  split
  · next h =>
    exact div_nonneg (Real.log_natCast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast h.one_le))
  · exact le_rfl

theorem weighted_jump {p : ℕ} (hp : p.Prime) :
    logPrimeSum p - logPrimeSum (p-1) = logn p / ((p:ℝ)-1) := by
  have h := logPrime_next (p-1)
  rw [Nat.sub_add_cancel hp.one_le,ite_eq_left hp] at h
  rw [h,add_sub_cancel_left]

theorem weighted_prev {p : ℕ} (hp : p.Prime) : logn p - 2 ≤ logPrimeSum (p-1) := by
  have hh : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have ht : logn p / ((p:ℝ)-1) ≤ 1 :=
    (div_le_one (sub_pos.mpr hh)).mpr (Real.log_le_sub_one_of_pos (by positivity))
  have h := logPrime_lower hp.pos
  unfold logn at *
  linarith only [show logPrimeSum p-logPrimeSum (p-1) ≤ 1 from (weighted_jump hp).trans_le ht,h]

end K3.Slice
end

/-! A rectangle for each ordered tuple, including repeated primes.
All but the distinguished interval have logarithmic prime mass. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology Classical
namespace K3.Slice

variable {k N i : ℕ} {p q : Fin k → ℕ} {j r : Fin k} {x : Fin k → ℝ}

def logs (N : ℕ) (p : Fin k → ℕ) (r : Fin k) := factorLog N (p r)
def scale (N : ℕ) (p : Fin k → ℕ) (j : Fin k) :=
  (∏ r ∈ univ.erase j, (p r:ℝ)) / N

def axis (N : ℕ) (p : Fin k → ℕ) (j r : Fin k) (n : ℕ) :=
  if r=j then scale N p j * theta n else logPrimeSum n / logn N

def tile (N : ℕ) (p : Fin k → ℕ) (j : Fin k) :=
  Set.univ.pi (fun r => Set.Ioc (axis N p j r (p r-1)) (axis N p j r (p r)))

theorem tile_measurable (N : ℕ) (p : Fin k → ℕ) (j : Fin k) :
    MeasurableSet (tile N p j) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem member (hp : p ∈ orderedPrimes N i k) (r : Fin k) :
    p r ≤ N ∧ (p r).Prime ∧ power N (meshT i) ≤ (p r:ℝ) := by
  have hm := mem_filter.mp (Fintype.mem_piFinset.mp (mem_filter.mp hp).1 r)
  exact ⟨(Nat.mem_primesLE.mp hm.1).1,(Nat.mem_primesLE.mp hm.1).2,hm.2⟩

theorem log_lower (hn : 0 < N) (hl : 0 < logn N) (p : ℕ) (t : ℝ) (hp : 0 < p) :
    t ≤ factorLog N p ↔ power N t ≤ (p:ℝ) := by
  rw [factorLog,le_div_iff₀ hl,← Real.log_le_log_iff (power_pos hn t) (by positivity : (0:ℝ)<p)]
  unfold power logn
  rw [Real.log_rpow (by positivity)]

theorem coordinates (hp : p ∈ orderedPrimes N i k) (hn : 0 < N) (hl : 0 < logn N)
    (r : Fin k) : meshT i ≤ logs N p r ∧ logs N p r ≤ 1 := by
  obtain ⟨h1,h2,h3⟩ := member hp r
  exact ⟨(log_lower hn hl _ _ h2.pos).mpr h3,(div_le_one hl).mpr
    (Real.log_le_log (by exact_mod_cast h2.pos : (0:ℝ)<p r) (Nat.cast_le.mpr h1))⟩

theorem other_pos (hp : p ∈ orderedPrimes N i k) (j : Fin k) :
    0 < ∏ r ∈ univ.erase j, (p r:ℝ) :=
  prod_pos fun r _ => Nat.cast_pos.mpr (member hp r).2.1.pos

theorem scale_le (hp : p ∈ orderedPrimes N i k) (hn : 0 < N) (j : Fin k) :
    scale N p j * p j ≤ 1 := by
  rw [scale,div_mul_eq_mul_div,prod_erase_mul _ _ (mem_univ _),← Nat.cast_prod,
    div_le_one (by positivity)]
  exact Nat.cast_le.mpr (mem_filter.mp hp).2.1

theorem at_other (hr : r ≠ j) (hx : x ∈ tile N p j) :
    logPrimeSum (p r-1) / logn N < x r ∧ x r ≤ logPrimeSum (p r) / logn N := by
  simpa only [axis,ite_eq_right hr,Set.mem_Ioc] using (Set.mem_univ_pi.mp hx r)

theorem at_first (hx : x ∈ tile N p j) :
    scale N p j * theta (p j-1) < x j ∧ x j ≤ scale N p j * theta (p j) := by
  simpa only [axis,ite_true,Set.mem_Ioc] using (Set.mem_univ_pi.mp hx j)

theorem tile_unique (hp : x ∈ tile N p j) (hq : x ∈ tile N q j) :
    p = q := by
  have hs (m n : ℕ) (f : ℕ → ℝ) (hf : Monotone f) (y : ℝ)
      (h : f (m-1) < y ∧ y ≤ f m) (g : f (n-1) < y ∧ y ≤ f n) : m=n := by
    rcases lt_trichotomy m n with hmn|e|hnm
    · exact False.elim ((not_lt.mpr (hf (by omega : m ≤ n-1))) (g.1.trans_le h.2))
    · exact e
    · exact False.elim ((not_lt.mpr (hf (by omega : n ≤ m-1))) (h.1.trans_le g.2))
  have he (r) (hr : r ≠ j) : p r = q r :=
    hs _ _ (fun m => logPrimeSum m / logn N)
      (fun _ _ h => div_le_div_of_nonneg_right (weighted_mono h) (Real.log_natCast_nonneg _))
      (x r) (at_other hr hp) (at_other hr hq)
  have hscale : scale N p j = scale N q j := by
    unfold scale
    rw [prod_congr rfl (g:=fun r => (q r:ℝ)) (fun r hr =>
      congrArg (Nat.cast : ℕ → ℝ) (he r (mem_erase.mp hr).1))]
  funext r
  by_cases hr : r=j
  · subst r
    have hu := at_first hq
    rw [← hscale] at hu
    exact hs _ _ (fun m => scale N p j * theta m)
      (fun _ _ h => mul_le_mul_of_nonneg_left (theta_mono h) (by unfold scale;positivity))
      (x j) (at_first hp) hu
  · exact he r hr

end K3.Slice
end

/-! The Jacobian factor on the limiting section comes from
multiplying the widths of the intervals. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology Classical
namespace K3.Slice

variable {k N i : ℕ} {p : Fin k → ℕ} {j r : Fin k} {x : Fin k → ℝ}

def width (N : ℕ) (p : Fin k → ℕ) (j r : Fin k) :=
  axis N p j r (p r) - axis N p j r (p r-1)

theorem one_width (hp : p ∈ orderedPrimes N i k) (j : Fin k) :
    width N p j j = scale N p j * logn (p j) := by
  simp only [width,axis,ite_true,← mul_sub,theta_jump (member hp j).2.1]

theorem other_width (hp : p ∈ orderedPrimes N i k) (hr : r ≠ j) :
    logs N p r / p r ≤ width N p j r := by
  have h := (member hp r).2.1
  have hh : (1:ℝ) < p r := by exact_mod_cast h.one_lt
  rw [width,axis,axis,ite_eq_right hr,ite_eq_right hr,← sub_div,
    weighted_jump h,div_right_comm,logs,factorLog]
  apply div_le_div_of_nonneg_left _ (sub_pos.mpr hh) (by linarith)
  exact div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

theorem volume_lower (hp : p ∈ orderedPrimes N i k) (hn : 0 < N) (hl : 0 < logn N)
    (j : Fin k) :
    logn N / N * (∏ r, logs N p r) ≤ volume.real (tile N p j) := by
  have h0 (r : Fin k) : 0 ≤ logs N p r / p r :=
    div_nonneg (div_nonneg (Real.log_natCast_nonneg _) hl.le) (Nat.cast_nonneg _)
  have hj : 0 ≤ width N p j j := by
    rw [one_width hp]
    exact mul_nonneg (by unfold scale;positivity) (Real.log_natCast_nonneg _)
  have hb : (fun r => axis N p j r (p r-1)) ≤ (fun r => axis N p j r (p r)) := by
    intro r
    apply sub_nonneg.mp
    by_cases hr : r=j
    · subst r;exact hj
    · exact (h0 r).trans (other_width hp hr)
  rw [measureReal_def,tile,Real.volume_pi_Ioc_toReal hb]
  change _ ≤ ∏ r, width N p j r
  rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase univ (width N p j) (mem_univ j)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (s:=univ.erase j) (fun r _ => h0 r)
      (fun _ hr => other_width hp (mem_erase.mp hr).1)) hj)
  have ha := other_pos hp j
  rw [one_width hp,prod_div_distrib,scale,logs,factorLog]
  field_simp
  exact le_rfl

end K3.Slice
end

/-! All boxes eventually lie in a fixed compact set. Their
distinguished coordinate is at most 1+o(1). -/
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical
namespace K3.Slice

variable {k N i : ℕ} {p : Fin k → ℕ} {j r : Fin k} {x : Fin k → ℝ}

def domain (k : ℕ) := Set.Icc (fun _ : Fin k => (0:ℝ)) (fun _ => 2)

theorem mesh_pos (hi : i < 104) : 0 < meshT i :=
  lt_of_lt_of_le (by norm_num) (t_range hi).1

theorem prime_tends (hi : i < 104) {P : ℕ → Prop} (h : ∀ᶠ p : ℕ in atTop, P p) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, power N (meshT i) ≤ (p:ℝ) → P p := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  filter_upwards [const_power m (mesh_pos hi)] with N hn
  exact fun _ hp => hm _ (Nat.cast_le.mp (hn.trans hp))

theorem top_bound (primes : ProgressionError) (hi : i < 104) (j : Fin k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p ∈ orderedPrimes N i k, ∀ x ∈ tile N p j, x j ≤ 1+ε := by
  filter_upwards [prime_tends hi (theta_upper primes he),eventually_gt_atTop 0] with N h hn
  intro p hp x hx
  apply (at_first hx).2.trans
  apply (mul_le_mul_of_nonneg_left (h _ (member hp j).2.2)
    (by unfold scale;positivity : 0 ≤ scale N p j)).trans
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (scale_le hp hn j)

theorem other_error (hp : p ∈ orderedPrimes N i k) (hl : 0 < logn N)
    (hx : x ∈ tile N p j) (hr : r ≠ j) :
    |logs N p r-x r| ≤ 4/logn N := by
  have hm := at_other hr hx
  have h1 := weighted_prev (member hp r).2.1
  have h2 := logPrime_upper (member hp r).2.1.pos
  rw [logs,factorLog,abs_le]
  have h3 := (div_lt_iff₀ hl).mp hm.1
  have h4 := (le_div_iff₀ hl).mp hm.2
  unfold logn at *
  constructor <;> field_simp <;> linarith only [h1,h2,h3,h4]

theorem axis_nonneg (N : ℕ) (p : Fin k → ℕ) (j r : Fin k) (n : ℕ) :
    0 ≤ axis N p j r n := by
  have ha : 0 ≤ theta n := (show theta 0=0 from by simp [theta,thetaAP,thetaEntry,
    primeLog]) ▸ theta_mono (Nat.zero_le n)
  have hb : 0 ≤ logPrimeSum n := by
    have h : logPrimeSum 0 = 0 := by simp [logPrimeSum]
    exact h.ge.trans (weighted_mono (Nat.zero_le _))
  unfold axis scale
  have hN : 0 ≤ logn N := Real.log_natCast_nonneg _
  split <;> positivity

theorem supported (primes : ProgressionError) (hi : i < 104) (j : Fin k) :
    ∀ᶠ N : ℕ in atTop, ∀ p ∈ orderedPrimes N i k, tile N p j ⊆ domain k := by
  filter_upwards [top_bound primes hi j (by norm_num : (0:ℝ)<1),eventually_gt_atTop 0,logn_pos,
    logn_top.eventually (eventually_ge_atTop 4)] with N h hn hl hv
  intro p hp x hx
  refine ⟨fun r => (axis_nonneg _ _ _ _ _).trans (Set.mem_univ_pi.mp hx r).1.le,
    fun r => ?_⟩
  change x r ≤ 2
  by_cases hr : r=j
  · subst r
    exact (h _ hp _ hx).trans (by norm_num)
  have h1 := (abs_le.mp (other_error hp hl hx hr)).1
  have h2 := (coordinates hp hn hl r).2
  linarith only [h1,h2,(div_le_one hl).mpr hv]

end K3.Slice
end

/-! The logarithmic product constraint forces the omitted
coordinate onto the affine section as N tends to infinity. -/
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical
namespace K3.Slice

variable {k N i : ℕ} {p : Fin k → ℕ} {j r : Fin k} {x : Fin k → ℝ}

def fill (j : Fin k) (x : Fin k → ℝ) (r : Fin k) :=
  if r=j then 1-∑ l ∈ univ.erase j, x l else x r

theorem fill_sum (j : Fin k) (x : Fin k → ℝ) : ∑ r, fill j x r = 1 := by
  rw [← add_sum_erase _ _ (mem_univ j)]
  have he : ∑ r ∈ univ.erase j, fill j x r = ∑ r ∈ univ.erase j, x r :=
    sum_congr rfl fun r hr => ite_eq_right (mem_erase.mp hr).1
  rw [he,fill,ite_eq_left rfl,sub_add_cancel]

theorem fill_cont (j : Fin k) : Continuous (fill j) := by
  apply continuous_pi
  intro r
  unfold fill
  by_cases h : r=j <;> simp only [h,ite_true,ite_false] <;> fun_prop

def excess (N : ℕ) := 10*Real.log (logn N) / logn N

theorem excess_small : Tendsto excess atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero.comp
    logn_top).const_mul 10
  unfold excess
  simpa only [Function.comp_def,Real.rpow_one,mul_zero,mul_div_assoc] using h

theorem sum_error (hp : p ∈ orderedPrimes N i k) (hn : 0 < N) (hl : 0 < logn N) :
    |∑ r, logs N p r - 1| ≤ excess N := by
  have h0 := (mem_filter.mp hp).2
  have h1 : 0 < (N:ℝ)/(Real.log N)^10 := div_pos (by positivity) (pow_pos hl _)
  have h2 := Real.log_le_log h1 h0.2.le
  have h3 := Real.log_le_log (h1.trans h0.2) (Nat.cast_le.mpr h0.1)
  have hne : ∀ r ∈ (univ : Finset (Fin k)), (p r:ℝ) ≠ 0 :=
    fun r _ => Nat.cast_ne_zero.mpr (member hp r).2.1.ne_zero
  rw [Real.log_div (by positivity) (pow_ne_zero _ hl.ne'),Real.log_pow,
    Nat.cast_prod,Real.log_prod hne] at h2
  rw [Nat.cast_prod,Real.log_prod hne] at h3
  simp only [logs,factorLog,logn,← sum_div,excess] at *
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hl).mpr h3))]
  push_cast at h2
  field_simp
  linarith only [h2]

theorem fill_error (hp : p ∈ orderedPrimes N i k) (hn : 0 < N) (hl : 0 < logn N)
    (hx : x ∈ tile N p j) :
    |logs N p j - fill j x j| ≤ excess N + (k:ℝ)*(4/logn N) := by
  let s := univ.erase j
  have h1 : |∑ r ∈ s, (x r-logs N p r)| ≤ (k:ℝ)*(4/logn N) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (g:=fun _ => 4/logn N) (fun r hr => by
      rw [abs_sub_comm];exact other_error hp hl hx (mem_erase.mp hr).1)).trans
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (card_erase_le.trans_eq (by simp))
  have he : logs N p j - fill j x j =
      (∑ r, logs N p r - 1) + ∑ r ∈ s, (x r-logs N p r) := by
    rw [sum_sub_distrib,← add_sum_erase _ (logs N p) (mem_univ j),fill,ite_eq_left rfl]
    unfold s
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (sum_error hp hn hl) h1)

theorem approaching (j : Fin k) (x : Fin k → ℝ)
    {P : (Fin k → ℝ) → Prop} (h : ∀ᶠ y in 𝓝 (fill j x), P y) :
    ∀ᶠ N : ℕ in atTop, ∀ p ∈ orderedPrimes N i k, x ∈ tile N p j → P (logs N p) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp h
  have h0 := (tendsto_const_nhds (x:=(4:ℝ))).div_atTop logn_top
  have h1 := excess_small.add (h0.const_mul (k:ℝ))
  rw [mul_zero,add_zero] at h1
  filter_upwards [h0.eventually_lt_const hδ,h1.eventually_lt_const hδ,
    eventually_gt_atTop 0,logn_pos] with N ha hb hn hl
  intro p hp hx
  apply hd
  rw [dist_pi_lt_iff hδ]
  intro r
  rw [Real.dist_eq]
  by_cases hr : r=j
  · subst r
    exact (fill_error hp hn hl hx).trans_lt hb
  · rw [fill,ite_eq_right hr]
    exact (other_error hp hl hx hr).trans_lt ha

end K3.Slice
end

/-! Only proper nonempty subset sums can jump on a face of the
section. Each such level set has Lebesgue measure zero. -/
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical
namespace K3.Slice

variable {k : ℕ} {s : Finset (Fin k)} {j : Fin k} {x : Fin k → ℝ}

theorem avoid (hs : s.Nonempty) (c : ℝ) :
    ∀ᵐ x : Fin k → ℝ, (∑ i ∈ s, x i) ≠ c := by
  let L : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
    ∑ i ∈ s, LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin k => ℝ) i
  have he (y : Fin k → ℝ) : L y = ∑ i ∈ s, y i := by
    unfold L
    rw [LinearMap.sum_apply]; rfl
  have hpos : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have ht : L.ker ≠ ⊤ := by
    rw [Ne,LinearMap.ker_eq_top]
    intro h
    have hv := he (fun _ => 1)
    rw [h,LinearMap.zero_apply,sum_const,nsmul_eq_mul,mul_one] at hv
    exact hpos.ne hv
  let u : Fin k → ℝ := fun _ => -c/s.card
  have hu : L u = -c := by
    rw [he]
    unfold u
    rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hpos.ne']
  have hset : {x : Fin k → ℝ | ¬ (∑ i ∈ s, x i) ≠ c} =
      (fun x => x+u) ⁻¹' (L.ker : Set (Fin k → ℝ)) := by
    ext x
    simp only [Set.mem_ofPred_eq,not_not,Set.mem_preimage,SetLike.mem_coe,LinearMap.mem_ker,
      map_add,hu,he x,← sub_eq_add_neg,sub_eq_zero]
  rw [ae_iff,hset,measure_preimage_add_right]
  exact Measure.addHaar_submodule volume _ ht

theorem off_axis (hj : j ∉ s) (x : Fin k → ℝ) :
    ∑ i ∈ s, fill j x i = ∑ i ∈ s, x i :=
  sum_congr rfl fun i hi => ite_eq_right (by rintro rfl;exact hj hi)

theorem avoid_section (j : Fin k) (hs : s.Nonempty) (hs' : s ≠ univ) (c : ℝ) :
    ∀ᵐ x : Fin k → ℝ, (∑ i ∈ s, fill j x i) ≠ c := by
  by_cases hj : j ∈ s
  · have hh : (univ \ s).Nonempty :=
      sdiff_nonempty.mpr (fun h => hs' (Subset.antisymm (subset_univ _) h))
    filter_upwards [avoid hh (1-c)] with x hx
    have he := sum_sdiff (f:=fill j x) (subset_univ s)
    rw [fill_sum,off_axis (show j ∉ univ \ s by simp [hj])] at he
    exact fun h => hx (by linarith only [he,h])
  · filter_upwards [avoid hs c] with x hx
    rwa [off_axis hj]

def Regular (y : Fin k → ℝ) : Prop :=
  ∀ s : Finset (Fin k), s.Nonempty → s ≠ univ →
    ∀ n : ℕ, (∑ i ∈ s, y i) ≠ (n:ℝ)/800

theorem regular_ae (j : Fin k) : ∀ᵐ x : Fin k → ℝ, Regular (fill j x) := by
  unfold Regular
  refine ae_all_iff.mpr fun s => ?_
  by_cases hs : s.Nonempty ∧ s ≠ univ
  · filter_upwards [ae_all_iff.mpr (fun n : ℕ => avoid_section j hs.1 hs.2 (n/800))]
      with x hx
    exact fun _ _ => hx
  · exact Eventually.of_forall fun _ h h' => False.elim (hs ⟨h,h'⟩)

theorem y_ne (h : Regular (fill j x)) (r : Fin k) : fill j x r ≠ meshY := by
  rw [y_exact]
  by_cases hr : ({r}:Finset (Fin k)) = univ
  · have he := fill_sum j x
    rw [← hr,sum_singleton] at he
    rw [he];norm_num
  · simpa using h {r} (singleton_nonempty _) hr 122

end K3.Slice
end

/-! The score and both normalizations are locally constant in their
step-function arguments at almost every point of the section. -/
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical
namespace K3.Slice

variable {k i : ℕ} {j : Fin k} {x y : Fin k → ℝ}

def barrier (i : ℕ) (y : Fin k → ℝ) :=
  mixing i + (1-mixing i)*(if ∀ r, meshY ≤ y r then (1:ℝ) else 0)

def phi (i : ℕ) (divide : Bool) (y : Fin k → ℝ) :=
  sectionScore i univ y^2 / (if divide then barrier i y else 1)

def price (i : ℕ) (divide : Bool) (y : Fin k → ℝ) :=
  phi i divide y / (∏ r, y r)

theorem cStar_constant {t : ℝ} (i : ℕ) (h : ∀ n : ℕ, t ≠ (n:ℝ)/800) :
    ∀ᶠ u in 𝓝 t, cStar i u = cStar i t := by
  rcases lt_or_ge t 0 with ht|ht
  · filter_upwards [eventually_lt_nhds ht] with u hu
    simp only [cStar,ht,hu,ite_true]
  let n := ⌊800*t⌋₊
  have h1 : (n:ℝ) < 800*t := lt_of_le_of_ne (Nat.floor_le (by positivity))
    (by intro he;apply h n;linarith only [he])
  have h2 : 800*t < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hv : Continuous (fun u : ℝ => 800*u) := by fun_prop
  filter_upwards [hv.continuousAt.tendsto.eventually_const_lt h1,
    hv.continuousAt.tendsto.eventually_lt_const h2] with u hu hu'
  have hn : (n:ℝ) < 800*u := hu
  have hu0 : 0 ≤ u := by linarith only [hn,Nat.cast_nonneg (α:=ℝ) n]
  have he : ⌊800*u⌋₊ = n := (Nat.floor_eq_iff (by positivity)).mpr ⟨hn.le,hu'⟩
  rw [cStar,cStar,ite_eq_right (not_lt.mpr hu0),ite_eq_right (not_lt.mpr ht),he]

theorem stable_score (hi : i < 104) (hx : Regular (fill j x)) :
    ∀ᶠ y in 𝓝 (fill j x), sectionScore i univ y = sectionScore i univ (fill j x) := by
  have hs (s : Finset (Fin k)) :
      ∀ᶠ y in 𝓝 (fill j x), cStar i (∑ r ∈ s, y r) = cStar i (∑ r ∈ s, fill j x r) := by
    have hc : Continuous (fun y : Fin k → ℝ => ∑ r ∈ s, y r) := by fun_prop
    rcases s.eq_empty_or_nonempty with rfl|hn
    · simp
    by_cases he : s=univ
    · subst s
      have hh : meshH i < ∑ r, fill j x r := by
        rw [fill_sum,meshH]
        linarith only [(t_range hi).2]
      filter_upwards [hc.continuousAt.tendsto.eventually_const_lt hh] with y hy
      rw [cStar_out hy.le,cStar_out hh.le]
    · exact hc.continuousAt.tendsto.eventually (cStar_constant i (hx _ hn he))
  filter_upwards [eventually_all.mpr hs] with y hy
  rw [sectionScore,sectionScore]
  exact congrArg (_ - ·) (sum_congr rfl fun s _ => by rw [hy s])

theorem stable_barrier (i : ℕ) (hx : Regular (fill j x)) :
    ∀ᶠ y in 𝓝 (fill j x), barrier i y = barrier i (fill j x) := by
  have hs (r : Fin k) :
      ∀ᶠ y in 𝓝 (fill j x), meshY ≤ y r ↔ meshY ≤ fill j x r := by
    have ht := (continuous_apply r (A:=fun _ : Fin k => ℝ)).continuousAt (x:=fill j x)
    rcases (y_ne hx r).lt_or_gt with h|h
    · filter_upwards [ht.tendsto.eventually_lt_const h] with y hy
      exact iff_of_false (not_le.mpr hy) (not_le.mpr h)
    · filter_upwards [ht.tendsto.eventually_const_lt h] with y hy
      exact iff_of_true hy.le h.le
  filter_upwards [eventually_all.mpr hs] with y hy
  simp only [barrier,hy]

theorem price_cont (hi : i < 104) (hx : Regular (fill j x))
    (hp : ∀ r, meshT i ≤ fill j x r) (d : Bool) :
    ContinuousAt (@price k i d) (fill j x) := by
  have hc : ContinuousAt (@phi k i d) (fill j x) := by
    apply (continuousAt_const (y:=phi i d (fill j x))).congr
    filter_upwards [stable_barrier i hx,stable_score hi hx] with y hb hs
    simp only [phi,hs,hb]
  exact hc.div (by fun_prop : ContinuousAt (fun y : Fin k → ℝ => ∏ r, y r) (fill j x))
    (prod_ne_zero_iff.mpr fun r _ => ((mesh_pos hi).trans_le (hp r)).ne')

end K3.Slice
end

/-! The extra coordinate integrates over a unit interval. The
measure on the remaining k-1 coordinates is ordinary volume. -/
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical
namespace K3.Slice

variable {k N i : ℕ} {p : Fin k → ℕ} {j : Fin k} {x y : Fin k → ℝ}

def wanted (i : ℕ) (d : Bool) (j : Fin k) (x : Fin k → ℝ) :=
  if x j ≤ 1 ∧ ∀ r, meshT i ≤ fill j x r then price i d (fill j x) else 0

def bound (i k : ℕ) := 8193^2 / mixing i / meshT i^k

def measure (k : ℕ) : Measure (Fin k → ℝ) := volume.restrict (domain k)

instance finite (k : ℕ) : IsFiniteMeasure (measure k) :=
  isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne

theorem step_measurable (i : ℕ) : Measurable (cStar i) := by
  have hm : Measurable (fun x : ℝ => ⌊800*x⌋₊) := by fun_prop
  unfold cStar
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (((measurable_of_countable (fun n => (cNum i n:ℝ))).comp hm).div_const _)

theorem score_measurable (i : ℕ) :
    Measurable (fun y : Fin k → ℝ => sectionScore i univ y) := by
  have hs (s : Finset (Fin k)) : Measurable (fun y : Fin k → ℝ =>
      (-1:ℝ)^s.card * cStar i (∑ r ∈ s, y r)) :=
    measurable_const.mul ((step_measurable i).comp
      (Finset.measurable_fun_sum (f:=fun r (y : Fin k → ℝ) => y r) s fun r _ => measurable_pi_apply r))
  have hc : Measurable (fun _ : Fin k → ℝ => if (univ : Finset (Fin k)).card=1 then (1:ℝ) else 0) :=
    measurable_const
  exact hc.sub (Finset.measurable_fun_sum (univ : Finset (Fin k)).powerset fun s _ => hs s)

theorem above_measurable (t : ℝ) :
    MeasurableSet {y : Fin k → ℝ | ∀ r, t ≤ y r} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun r => measurableSet_le measurable_const (measurable_pi_apply r)

theorem price_measurable (i : ℕ) (d : Bool) :
    Measurable (@price k i d) := by
  have hb : Measurable (@barrier k i) := by
    unfold barrier
    exact measurable_const.add (measurable_const.mul
      (Measurable.ite (above_measurable _) measurable_const measurable_const))
  have hd : Measurable (fun y : Fin k → ℝ => if d then barrier i y else 1) := by
    cases d
    · exact measurable_const
    · exact hb
  exact (((score_measurable (k:=k) i).pow_const (2:ℕ)).div hd).div
    (Finset.measurable_fun_prod (f:=fun r (y : Fin k → ℝ) => y r) univ fun r _ => measurable_pi_apply r)

theorem wanted_measurable (i : ℕ) (d : Bool) (j : Fin k) :
    Measurable (wanted i d j) := by
  unfold wanted
  exact Measurable.ite ((measurableSet_le (measurable_pi_apply j) measurable_const).inter
    ((fill_cont j).measurable (above_measurable _)))
    ((price_measurable i d).comp (fill_cont j).measurable) measurable_const

theorem tuple_phi (hp : p ∈ orderedPrimes N i k) (hn : 0 < N) (hl : 0 < logn N) (d : Bool) :
    tupleValue N i d p = logn N * phi i d (logs N p) := by
  have he : (∀ r, meshY ≤ logs N p r) ↔ (∀ r, power N meshY ≤ (p r:ℝ)) :=
    forall_congr' fun r => log_lower hn hl _ _ (member hp r).2.1.pos
  rw [tupleValue,phi,barrier,tupleB,if_congr he rfl rfl,mul_div_assoc]
  rfl

theorem denom_lower (hi : i < 104) (d : Bool) (y : Fin k → ℝ) :
    mixing i ≤ if d then barrier i y else 1 := by
  have hf := (mix_range hi).2
  split
  · unfold barrier
    apply le_add_of_nonneg_right
    exact mul_nonneg (sub_nonneg.mpr hf) (by split <;> norm_num)
  · exact hf

theorem price_bounds (hi : i < 104) (hk : k ≤ 13)
    (hy : ∀ r, meshT i ≤ y r) (d : Bool) :
    0 ≤ price i d y ∧ price i d y ≤ bound i k := by
  have hm := (mix_range hi).1
  have ht := mesh_pos hi
  have ha := hm.trans_le (denom_lower hi d y)
  have hb : meshT i^k ≤ ∏ r, y r := by
    simpa using prod_le_prod₀ (s:=univ) (f:=fun _ => meshT i)
      (fun _ _ => ht.le) (fun r _ => hy r)
  have hp := pow_pos ht k
  have hs := pow_le_pow_left₀ (abs_nonneg _) (sectionScore_le hk i y) 2
  rw [sq_abs] at hs
  unfold price phi bound
  constructor
  · exact div_nonneg (div_nonneg (sq_nonneg _) ha.le) (hp.le.trans hb)
  · exact div_le_div₀ (by positivity) (div_le_div₀ (by norm_num) hs hm (denom_lower hi d y))
      hp hb

theorem wanted_bounds (hi : i < 104) (hk : k ≤ 13) (d : Bool) (j : Fin k) (x : Fin k → ℝ) :
    0 ≤ wanted i d j x ∧ wanted i d j x ≤ bound i k := by
  rw [wanted]
  split
  · next h => exact price_bounds hi hk h.2 d
  · have hm := (mix_range hi).1
    have ht := mesh_pos hi
    exact ⟨le_rfl,by unfold bound;positivity⟩

end K3.Slice
end

/-! A disjoint sum of rectangles with constant densities
dominates the normalized count, tuple by tuple. -/
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical
namespace K3.Slice

variable {k N i : ℕ} {p : Fin k → ℕ} {j : Fin k} {x : Fin k → ℝ}

def spread (N i : ℕ) (d : Bool) (j : Fin k) (x : Fin k → ℝ) :=
  ∑ p ∈ orderedPrimes N i k,
    (tile N p j).indicator (fun _ => price i d (logs N p)) x

def orderedMass (N i : ℕ) (d : Bool) (k : ℕ) :=
  (∑ p ∈ orderedPrimes N i k, tupleValue N i d p) / (N:ℝ)

theorem spread_integrable (N i : ℕ) (d : Bool) (j : Fin k) :
    Integrable (spread N i d j) (measure k) :=
  integrable_finsetSum _ fun _ _ =>
    (integrable_const _).indicator (tile_measurable _ _ _)

theorem single_mass (hi : i < 104) (hn : 0 < N) (hl : 0 < logn N)
    (hp : p ∈ orderedPrimes N i k) (d : Bool) (j : Fin k) (hs : tile N p j ⊆ domain k) :
    tupleValue N i d p / N ≤
      ∫ x, (tile N p j).indicator (fun _ => price i d (logs N p)) x ∂measure k := by
  have h0 : 0 < ∏ r, logs N p r :=
    prod_pos fun r _ => (mesh_pos hi).trans_le (coordinates hp hn hl r).1
  have h1 : 0 ≤ phi i d (logs N p) :=
    div_nonneg (sq_nonneg _) ((mix_range hi).1.trans_le (denom_lower hi _ _)).le
  rw [measure,setIntegral_indicator (tile_measurable _ _ _),Set.inter_eq_right.mpr hs,
    setIntegral_const,smul_eq_mul,price,tuple_phi hp hn hl]
  apply le_trans _ (mul_le_mul_of_nonneg_right (volume_lower hp hn hl j)
    (div_nonneg h1 h0.le))
  apply le_of_eq
  field_simp

theorem spread_upper (primes : ProgressionError) (hi : i < 104) (d : Bool) (j : Fin k) :
    ∀ᶠ N : ℕ in atTop, orderedMass N i d k ≤
      ∫ x, spread N i d j x ∂measure k := by
  filter_upwards [eventually_gt_atTop 0,logn_pos,supported primes hi j] with N hn hl hs
  unfold orderedMass spread
  rw [sum_div,integral_finsetSum]
  · exact sum_le_sum fun p hp => single_mass hi hn hl hp d j (hs p hp)
  · exact fun _ _ => (integrable_const _).indicator (tile_measurable _ _ _)

theorem point_value (N i : ℕ) (d : Bool) (j : Fin k) (x : Fin k → ℝ) :
    spread N i d j x = 0 ∨ ∃ p ∈ orderedPrimes N i k, x ∈ tile N p j ∧
      spread N i d j x = price i d (logs N p) := by
  by_cases he : ∃ p ∈ orderedPrimes N i k, x ∈ tile N p j
  · obtain ⟨p,hp,hx⟩ := he
    refine Or.inr ⟨p,hp,hx,?_⟩
    rw [spread,sum_eq_single_of_mem p hp,Set.indicator_of_mem hx]
    exact fun q _ hq => Set.indicator_of_notMem (fun he => hq (tile_unique he hx)) _
  · push Not at he
    exact Or.inl (sum_eq_zero fun p hp => Set.indicator_of_notMem (he p hp) _)

theorem price_lt (primes : ProgressionError) (hi : i < 104) (d : Bool) (hx : Regular (fill j x))
    {b : ℝ} (hb : wanted i d j x < b) :
    ∀ᶠ N : ℕ in atTop, ∀ p ∈ orderedPrimes N i k, x ∈ tile N p j → price i d (logs N p) < b := by
  by_cases ht : x j ≤ 1
  · by_cases hp : ∀ r, meshT i ≤ fill j x r
    · rw [wanted,ite_eq_left ⟨ht,hp⟩] at hb
      exact approaching j x ((price_cont hi hx hp d).tendsto.eventually_lt_const hb)
    · push Not at hp
      obtain ⟨r,hr⟩ := hp
      have ht := (continuous_apply r (A:=fun _ : Fin k => ℝ)).continuousAt (x:=fill j x)
      filter_upwards [approaching (i:=i) j x (ht.tendsto.eventually_lt_const hr),
        eventually_gt_atTop 0,logn_pos] with N h hn hl
      exact fun p hm hu => False.elim ((not_lt.mpr (coordinates hm hn hl r).1) (h p hm hu))
  · have ht' := lt_of_not_ge ht
    filter_upwards [top_bound primes hi j (show 0 < (x j-1)/2 by linarith)] with N hn
    exact fun p hp hy => False.elim (by linarith only [hn p hp x hy,ht'])

end K3.Slice
end

/-! Dominated convergence from above suffices for both masses.
The pointwise maximum avoids any regularity assumption at a jump. -/
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical
namespace K3.Slice

variable {k N i : ℕ} {p : Fin k → ℕ} {j : Fin k} {x : Fin k → ℝ}

def major (N i : ℕ) (d : Bool) (j : Fin k) (x : Fin k → ℝ) :=
  max (wanted i d j x) (spread N i d j x)

theorem major_limit (primes : ProgressionError) (hi : i < 104) (hk : k ≤ 13) (d : Bool)
    (hx : Regular (fill j x)) :
    Tendsto (fun N => major N i d j x) atTop (𝓝 (wanted i d j x)) := by
  apply tendsto_order.mpr
  constructor
  · exact fun b hb => Eventually.of_forall fun N => hb.trans_le (le_max_left _ _)
  · intro b hb
    filter_upwards [price_lt primes hi d hx hb] with N hn
    apply max_lt hb
    rcases point_value N i d j x with he|⟨p,hp,ht,he⟩
    · rw [he]
      exact (wanted_bounds hi hk d j x).1.trans_lt hb
    · rw [he]
      exact hn _ hp ht

theorem major_bound (hi : i < 104) (hk : k ≤ 13) (d : Bool) (j : Fin k)
    (hn : 0 < N) (hl : 0 < logn N) (x : Fin k → ℝ) :
    ‖major N i d j x‖ ≤ bound i k := by
  obtain ⟨h0,h1⟩ := wanted_bounds hi hk d j x
  rw [Real.norm_eq_abs,major,abs_of_nonneg (h0.trans (le_max_left _ _))]
  apply max_le h1
  rcases point_value N i d j x with he|⟨p,hp,_,he⟩
  · rw [he]
    exact h0.trans h1
  · rw [he]
    exact (price_bounds hi hk (fun r => (coordinates hp hn hl r).1) d).2

theorem major_measurable (N i : ℕ) (d : Bool) (j : Fin k) :
    AEStronglyMeasurable (major N i d j) (measure k) :=
  ((wanted_measurable i d j).max (show Measurable (spread N i d j) from
    Finset.measurable_fun_sum _ fun p _ =>
      measurable_const.indicator (tile_measurable N p j))).aestronglyMeasurable

theorem mass_ceiling (primes : ProgressionError) (hi : i < 104) (hk : k ≤ 13) (d : Bool) (j : Fin k)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, orderedMass N i d k ≤ (∫ x, wanted i d j x ∂measure k) + ε := by
  have hlim : Tendsto (fun N => ∫ x, major N i d j x ∂measure k) atTop
      (𝓝 (∫ x, wanted i d j x ∂measure k)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => bound i k)
    · exact Eventually.of_forall fun _ => major_measurable _ _ _ _
    · filter_upwards [eventually_gt_atTop 0,logn_pos] with N hn hl
      exact Eventually.of_forall (major_bound hi hk d j hn hl)
    · exact integrable_const _
    · exact ae_restrict_of_ae ((regular_ae j).mono fun x hx => major_limit primes hi hk d hx)
  filter_upwards [spread_upper primes hi d j,eventually_gt_atTop 0,logn_pos,
    hlim.eventually_lt_const (lt_add_of_pos_right _ he)] with N hs hn hl ht
  have hm := Integrable.of_bound (major_measurable N i d j) (bound i k)
    (Eventually.of_forall (major_bound hi hk d j hn hl))
  exact hs.trans ((integral_mono (spread_integrable _ _ _ _) hm
    (fun x => le_max_right _ _)).trans ht.le)

end K3.Slice
end

/-! The ordinary product masses reduce to the two section
integrals of Appendix C, with the same factorial weights. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical
namespace K3.Slice

def integral (i : ℕ) (d : Bool) (k : ℕ) :=
  if h : 0 < k then ∫ x, wanted i d ⟨0,h⟩ x ∂measure k else 0

def mean (i : ℕ) (d : Bool) :=
  ∑ k ∈ listLengths i, integral i d k / (k.factorial:ℝ)

theorem gather (N i : ℕ) (d : Bool) :
    totalWeight N (TupleWeights i d N) / N =
      ∑ k ∈ listLengths i, orderedMass N i d k / (k.factorial:ℝ) := by
  unfold totalWeight TupleWeights tupleSum
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun k _ => ?_
  have ht (p : Fin k → ℕ) (hp : p ∈ orderedPrimes N i k) :
      (∏ j, p j) ∈ Ioc 0 N := by
    exact mem_Ioc.mpr ⟨prod_pos (fun j _ => (member hp j).2.1.pos),(mem_filter.mp hp).2.1⟩
  rw [← sum_div,div_right_comm,orderedMass]
  exact congrArg (fun a : ℝ => a/N/k.factorial)
    (sum_fiberwise_of_maps_to (g:=fun p : Fin k → ℕ => ∏ j, p j) ht
      (fun p => tupleValue N i d p))

theorem upper (primes : ProgressionError) {i : ℕ} (hi : i < 104) (d : Bool) :
    MassCeiling (TupleWeights i d) (mean i d) := by
  intro ε he
  have h0 : ∀ᶠ N : ℕ in atTop, ∀ k ∈ listLengths i,
      orderedMass N i d k / (k.factorial:ℝ) ≤ integral i d k / (k.factorial:ℝ) + ε/13 := by
    apply (listLengths i).eventually_all.mpr
    intro k hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hk).1
    have hf : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    filter_upwards [mass_ceiling primes hi h2 d ⟨0,h1⟩ (show 0 < ε/13*k.factorial by positivity)]
      with N hN
    rw [div_le_iff₀ hf,add_mul,div_mul_cancel₀ _ hf.ne',integral,dite_eq_left (show 0 < k from h1)]
    exact hN
  have hc : (listLengths i).card ≤ 13 := (card_filter_le _ _).trans (by simp)
  filter_upwards [h0,eventually_gt_atTop 0] with N h hn
  rw [← div_le_iff₀ (by positivity : (0:ℝ)<N),gather]
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
    (by positivity : 0 ≤ ε/13)).trans_eq (by push_cast;ring))

end K3.Slice

namespace K3

def SectionBounds (i : ℕ) : Prop :=
  Slice.mean i false ≤ scoreD i ∧ Slice.mean i true ≤ scoreG i

theorem section_mass (primes : ProgressionError) {i : ℕ} (hi : i < 104) (h : SectionBounds i) : ProductMass i := by
  intro d ε he
  have hb : Slice.mean i d ≤ if d then scoreG i else scoreD i := by
    cases d
    · exact h.1
    · exact h.2
  filter_upwards [Slice.upper primes hi d ε he] with N hn
  exact hn.trans (mul_le_mul_of_nonneg_right (add_le_add hb le_rfl) (Nat.cast_nonneg N))

end K3
end

/-! Remove the auxiliary unit interval. This gives precisely the
k−1 free log-coordinates of (7.1), with no surface area factor. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace K3.Slice

variable {k i : ℕ}

def sectionAt (y : Fin k → ℝ) : Fin (k+1) → ℝ :=
  Fin.cons (1 - ∑ r, y r) y

def integrand (i : ℕ) (d : Bool) (y : Fin k → ℝ) :=
  if ∀ r, meshT i ≤ sectionAt y r then price i d (sectionAt y) else 0

def split (k : ℕ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0

theorem split_eval (x : Fin (k+1) → ℝ) :
    (split k x).1 = x 0 ∧ (split k x).2 = fun r => x r.succ := by
  refine ⟨rfl,?_⟩
  funext r
  change x (Fin.succAbove 0 r) = x r.succ
  rw [Fin.zero_succAbove]

theorem section_eq (x : Fin (k+1) → ℝ) :
    sectionAt (split k x).2 = fill 0 x := by
  rw [(split_eval x).2]
  funext r
  cases r using Fin.cases with
  | zero =>
    simp only [sectionAt,Fin.cons_zero,fill,ite_true,sum_erase_eq_sub (mem_univ _),
      Fin.sum_univ_succ]
    ring
  | succ j => simp [sectionAt,fill]

theorem domain_of_fill (hi : i < 104) (x : Fin (k+1) → ℝ)
    (h : ∀ r, meshT i ≤ fill 0 x r) (h0 : x 0 ∈ Set.Icc (0:ℝ) 1) : x ∈ domain (k+1) := by
  have h1 (r) : 0 ≤ fill 0 x r := (mesh_pos hi).le.trans (h r)
  have h2 (r) : fill 0 x r ≤ 1 :=
    (single_le_sum (f:=fill 0 x) (fun j _ => h1 j) (mem_univ r)).trans_eq (fill_sum 0 x)
  have he (r) : 0 ≤ x r ∧ x r ≤ 2 := by
    by_cases hr : r = 0
    · subst r; exact ⟨h0.1,h0.2.trans (by norm_num)⟩
    · have hl : fill 0 x r = x r := ite_eq_right hr
      exact ⟨(h1 r).trans_eq hl,hl.symm.trans_le ((h2 r).trans (by norm_num))⟩
  exact ⟨fun r => (he r).1,fun r => (he r).2⟩

theorem split_indicator (hi : i < 104) (d : Bool) (x : Fin (k+1) → ℝ) :
    (domain (k+1)).indicator (wanted i d 0) x =
      (Set.Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) (split k x).1 *
        integrand i d (split k x).2 := by
  rw [integrand,section_eq,(split_eval x).1]
  by_cases he : ∀ r, meshT i ≤ fill 0 x r
  · rw [ite_eq_left he]
    by_cases h0 : x 0 ∈ Set.Icc (0:ℝ) 1
    · rw [Set.indicator_of_mem (domain_of_fill hi x he h0),Set.indicator_of_mem h0,one_mul,
        wanted,ite_eq_left ⟨h0.2,he⟩]
    · rw [Set.indicator_of_notMem h0,zero_mul]
      by_cases hx : x ∈ domain (k+1)
      · rw [Set.indicator_of_mem hx,wanted,ite_eq_right (fun h => h0 ⟨hx.1 0,h.1⟩)]
      · exact Set.indicator_of_notMem hx _
  · rw [ite_eq_right he,mul_zero]
    by_cases hx : x ∈ domain (k+1)
    · rw [Set.indicator_of_mem hx,wanted,ite_eq_right (fun h => he h.2)]
    · exact Set.indicator_of_notMem hx _

theorem integral_eq (hi : i < 104) (d : Bool) (k : ℕ) :
    integral i d (k+1) = ∫ y : Fin k → ℝ, integrand i d y := by
  let f := (Set.Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ))
  have h1 : ∫ r, f r = 1 := by
    unfold f
    rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc]
    norm_num
  have he : MeasurePreserving (split k) := volume_preserving_piFinSuccAbove _ _
  rw [integral,dite_eq_left (Nat.succ_pos k),measure,← integral_indicator
    (show MeasurableSet (domain (k+1)) from measurableSet_Icc)]
  change (∫ x, (domain (k+1)).indicator (wanted i d 0) x) = _
  rw [funext (split_indicator (k:=k) hi d)]
  let g := fun z : ℝ × (Fin k → ℝ) => f z.1 * integrand i d z.2
  change (∫ x, g (split k x)) = _
  rw [he.integral_comp' g,Measure.volume_eq_prod]
  unfold g
  rw [integral_prod_mul,h1,one_mul]

end K3.Slice
end
