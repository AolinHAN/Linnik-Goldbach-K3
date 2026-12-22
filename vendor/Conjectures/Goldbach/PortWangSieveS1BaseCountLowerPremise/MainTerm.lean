import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Sieve
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Integrals
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density

section

/-!
Uniform mass estimates for the ordinary and exceptional sieve weights.
The estimate for the good lower weight follows from positivity of the
pruned branches in the weighted comparison.
-/

noncomputable section
namespace WangSieve
open Finset Filter Dyadic2k.RI
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

def lowerFactor := suzukiContinuousLowerFactor (607/100)

theorem exists_tolerance : ∃ e : ℝ, Tolerance lowerFactor e :=
  choose_tolerance (suzuki_lower_margin rosserSieveAmplitude_eq)

theorem upper_three_eq : suzukiContinuousUpperFactor 3 = upperThree := by
  have h := suzuki_delay.plus_three
  rw [rosserSieveAmplitude_eq] at h
  unfold suzukiContinuousUpperFactor upperThree
  linarith only [h]

theorem density_nonneg (a : ℝ) (N : ℕ) :
    0 ≤ rosserDensityProduct (primeSet a N) := by
  apply rosserDensityProduct_nonneg
  intro p hp
  obtain ⟨hpr,ho,_⟩ := primeSet_mem.mp hp
  exact lt_of_le_of_ne hpr.two_le (by rintro rfl; exact (by decide : ¬Odd (2:ℕ)) ho)

theorem density_band_nonneg (η a : ℝ) (N : ℕ) :
    0 ≤ rosserDensityProduct (band η a N) :=
  rosserDensityProduct_nonneg _ (fun _ hp => (band_gt hp).2)

theorem density_split {η a : ℝ} {N : ℕ} (hN : 1 ≤ N) (hη : η ≤ a) :
    rosserDensityProduct (primeSet η N) * rosserDensityProduct (band η a N) =
      rosserDensityProduct (primeSet a N) := by
  unfold rosserDensityProduct
  rw [← prod_union (band_disjoint _ _ _), band_union hN hη]

theorem oddMass_extend {M D : ℕ} (hle : M ≤ D) {w : ArithmeticFunction ℝ}
    (hw : Supported M w) : oddTotientMass D w = oddTotientMass M w := by
  symm
  apply sum_subset
  · intro d hd
    obtain ⟨hd,ho⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨Icc_subset_Icc_right hle hd,ho⟩
  · intro d hd hnot
    have he : ¬(Odd d ∧ d ≤ M) := by
      intro h
      exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,h.2⟩,h.1⟩)
    rw [hw d he, zero_div]

theorem band_upper_mass {a b e : ℝ} (ha : 0 < a) (hgap : a*3 < b) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ,
      oddTotientMass ⌊(N:ℝ)^b⌋₊ (rosserArithmeticWeight (band η a N) ⌊(N:ℝ)^b⌋₊ true) ≤
        rosserDensityProduct (band η a N) * (upperThree + e) := by
  have hb : 0 < b := by linarith
  filter_upwards [band_cut ha.le (by norm_num : (0:ℝ) < 3) hgap,
    (floor_power_tendsto hb).eventually
      (rosser_upper_density (by norm_num : (3:ℝ)/2 ≤ 3) (by norm_num) he)] with N hc hr η
  rw [← upper_three_eq]
  exact hr _ (fun _ hp => band_gt hp) (hc η)

theorem lower_mass {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, ∀ k : ℕ,
      rosserDensityProduct (largeQ η N) * (lowerFactor-e) ≤
        oddTotientMass (lowerLevel N) (largeLower η k N) := by
  filter_upwards [band_cut (by norm_num : (0:ℝ) ≤ 9/100)
    (by norm_num : (0:ℝ) < 607/100) (by norm_num : (9:ℝ)/100 * (607/100) < 54632/100000),
    cut_level (by norm_num : (0:ℝ) ≤ 9/100) zero_lt_one
      (by norm_num : (9:ℝ)/100 * 1 < 54632/100000),
    (floor_power_tendsto (by norm_num : (0:ℝ) < 54632/100000)).eventually
      (rosser_lower_density (by norm_num : (2:ℝ) ≤ 607/100) he)] with N hc hD hr η k
  rw [div_one, Real.rpow_one] at hD
  refine (hr (largeQ η N) (fun _ hp => band_gt hp) (hc η)).trans
    (goodLower_mass (fun _ hp => band_info hp) ?_ (WangS1.bad_odd k))
  exact fun p hp => (Nat.cast_lt (α := ℝ)).mp ((band_mem.mp hp).2.2.2.2.trans_lt hD)

structure RateReady (e : ℝ) (N : ℕ) : Prop where
  lower : ∀ η : ℝ, ∀ k : ℕ, rosserDensityProduct (largeQ η N) * (lowerFactor-e) ≤
    oddTotientMass (lowerLevel N) (largeLower η k N)
  upper : ∀ η : ℝ, oddTotientMass (lowerLevel N) (largeUpper η N) ≤
    rosserDensityProduct (largeQ η N) * (upperThree+e)
  repair : ∀ i : Fin 4, ∀ η : ℝ, oddTotientMass (repairLevel i N) (repairUpper η i N) ≤
    rosserDensityProduct (repairQ η i N) * (upperThree+e)
  large_ratio : densityLimit (9/100)-e ≤ densityRatio (9/100) N
  repair_ratio : ∀ i, densityRatio (repairExp i) N ≤ densityLimit (repairExp i)+e

theorem eventually_rates {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, RateReady e N := by
  have hb (i : Fin 4) := band_upper_mass
    (show 0 < repairExp i by linarith [(repairExp_bounds i).1])
    (show repairExp i * 3 < 3 * repairExp i + 1/10000 by linarith) he
  have hd (i : Fin 4) := densityRatio_bounds
    (show 0 < repairExp i by linarith [(repairExp_bounds i).1])
    (show repairExp i ≤ 1 by linarith [(repairExp_bounds i).2]) he
  filter_upwards [lower_mass he, band_upper_mass (by norm_num : (0:ℝ) < 9/100)
    (by norm_num : (9:ℝ)/100 * 3 < 49/100) he, eventually_all.mpr hb,
    densityRatio_bounds (by norm_num : (0:ℝ) < 9/100) (by norm_num) he,
    eventually_all.mpr hd, eventually_ge_atTop 1] with N hl hu hr hL hR hN
  refine ⟨hl,?_,hr,hL.1,fun i => (hR i).2⟩
  intro η
  rw [oddMass_extend (upperLevel_le hN) (w := largeUpper η N)
    (rosser_support (fun _ hp => band_info hp) le_rfl)]
  exact hu η

end WangSieve

end
end

section

/-! Ordinary main term and the total cost of the four exceptional sets. -/
noncomputable section
namespace WangSieve
open Finset Filter Dyadic2k.RI

variable {η e : ℝ} {k N : ℕ} {aL aU : ArithmeticFunction ℝ}

theorem mainWeight_density (hη : η < 1/100000) (hu : N ≤ 2^k) (hN : 1 ≤ N)
    (ht : Tolerance lowerFactor e) (hr : RateReady e N) (hs : SeedPair η e N aL aU) :
    rosserDensityProduct (primeSet (9/100) N) * cleanRate lowerFactor e ≤
      oddTotientMass (totalLevel k) (mainWeight η k N aL aU) := by
  have he := presievedRosser_totient_mass (band_disjoint η (9/100) N)
    aL aU (largeLower η k N) (largeUpper η N)
    hs.lower.prime hs.upper.prime largeLower_prime largeUpper_prime (lowerLevel_budget hu)
    hs.lower.support hs.upper.support largeLower_support (largeUpper_support hN)
  rw [mainWeight, he.1, ← density_split hN (show η ≤ 9/100 by linarith)]
  exact (presievedRosser_density_bounds (density_nonneg η N) (density_band_nonneg η (9/100) N)
    ht.factor (add_nonneg upperThree_pos.le ht.pos.le)
    hs.massL hs.massU hs.massV hs.massLU (hr.lower η k) (hr.upper η)).1

theorem mainWeight_mass (hη : η < 1/100000) (hu : N ≤ 2^k) (hN : 1 < N)
    (ht : Tolerance lowerFactor e) (hr : RateReady e N) (hs : SeedPair η e N aL aU) :
    (124758110/10000000 : ℝ) * base N ≤
      (N:ℝ) * oddTotientMass (totalLevel k) (mainWeight η k N aL aU) := by
  have h := ht.ordinary.trans (mul_le_mul_of_nonneg_right hr.large_ratio ht.rate)
  refine (mul_le_mul_of_nonneg_right h (base_pos universal_half hN).le).trans ?_
  rw [mul_right_comm (densityRatio _ _), densityRatio_eq hN, mul_assoc (N:ℝ)]
  exact mul_le_mul_of_nonneg_left (mainWeight_density hη hu hN.le ht hr hs) (Nat.cast_nonneg _)

def MarkReady (e : ℝ) (k : ℕ) : Prop :=
  ∀ i : Fin 4, ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ Odd p) →
    (∑ s ∈ badSets (WangS1.bad k) i Q, ∏ p ∈ s, phiWeight p) ≤ badLimit i + e

theorem repairMark_bounds (hk : 0 < k) (hb : MarkReady e k) (η : ℝ) (N : ℕ) (i : Fin 4) :
    0 ≤ oddTotientMass (markLevel i k) (repairMark η i k N) ∧
      oddTotientMass (markLevel i k) (repairMark η i k N) ≤ badLimit i + e := by
  have hp : ∀ p ∈ largeQ η N, p.Prime ∧ Odd p := fun _ h => band_info h
  rw [repairMark, marked_mass hk hp]
  refine ⟨?_, hb i _ hp⟩
  apply sum_nonneg
  intro s hs
  apply prod_nonneg
  intro p hp
  exact (phiWeight_bounds (band_gt ((mem_badSets.mp hs).1 hp)).2).1

theorem repairWeight_mass_eq (hk : 1000 ≤ k) (hu : N ≤ 2^k) (hN : 1 ≤ N)
    (hs : Seed η N aU) (i : Fin 4) :
    oddTotientMass (totalLevel k) (repairWeight η i k N aU) =
      oddTotientMass (smallLevel N) aU *
        (oddTotientMass (markLevel i k) (repairMark η i k N) *
          oddTotientMass (repairLevel i N) (repairUpper η i N)) := by
  have hk' : 0 < k := by omega
  have he := oddTotientMass_convolution (repairLevel_total hu i) hs.support
    (residual_support (i := i) (η := η) (N := N) hk')
    (fun _ _ => coprime_of_disjoint_prime_support (band_disjoint η (9/100) N)
      hs.prime (residual_prime hN))
  have hr := oddTotientMass_convolution (le_refl (markLevel i k * repairLevel i N))
    (repairMark_support (η := η) (N := N) (i := i) hk') (repairUpper_support (η := η))
    (fun _ _ => marked_repair_coprime hk hu)
  exact he.trans (congrArg (fun x : ℝ => oddTotientMass (smallLevel N) aU * x) hr)

theorem repairWeight_density (hη : η < 1/100000)
    (hk : 1000 ≤ k) (hu : N ≤ 2^k) (hN : 1 ≤ N)
    (ht : Tolerance lowerFactor e) (hr : RateReady e N) (hs : SeedPair η e N aL aU)
    (hb : MarkReady e k) (i : Fin 4) :
    oddTotientMass (totalLevel k) (repairWeight η i k N aU) ≤
      rosserDensityProduct (primeSet (repairExp i) N) *
        (Real.exp e * ((badLimit i + e) * (upperThree + e))) := by
  rw [repairWeight_mass_eq hk hu hN hs.upper i,
    ← density_split hN (hη.trans (repairExp_bounds i).1).le]
  have hm := repairMark_bounds (by omega : 0 < k) hb η N i
  have hU := (density_nonneg η N).trans hs.massV
  have hQ := density_band_nonneg η (repairExp i) N
  have h3 := add_nonneg upperThree_pos.le ht.pos.le
  have h₁ := (mul_le_mul_of_nonneg_left (hr.repair i η) hm.1).trans
    (mul_le_mul_of_nonneg_right hm.2 (mul_nonneg hQ h3))
  have h₂ := mul_le_mul_of_nonneg_left h₁ hU
  have h₃ := mul_le_mul_of_nonneg_right hs.massU
    (mul_nonneg (add_nonneg (repairLimit_pos i).le ht.pos.le) (mul_nonneg hQ h3))
  refine (h₂.trans h₃).trans_eq ?_
  ring

theorem repairWeight_mass (hη : η < 1/100000)
    (hk : 1000 ≤ k) (hu : N ≤ 2^k) (hN : 1 < N)
    (ht : Tolerance lowerFactor e) (hr : RateReady e N) (hs : SeedPair η e N aL aU)
    (hb : MarkReady e k) (i : Fin 4) :
    (N:ℝ) * oddTotientMass (totalLevel k) (repairWeight η i k N aU) ≤
      repairRate e i * base N := by
  have hd := repairWeight_density hη hk hu hN.le ht hr hs hb i
  refine (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg N)).trans ?_
  rw [← mul_assoc (N:ℝ), ← densityRatio_eq hN, mul_right_comm (densityRatio _ _)]
  apply mul_le_mul_of_nonneg_right _ (base_pos universal_half hN).le
  exact mul_le_mul_of_nonneg_right (hr.repair_ratio i)
    (mul_nonneg (Real.exp_pos e).le (mul_nonneg
      (add_nonneg (repairLimit_pos i).le ht.pos.le) (add_nonneg upperThree_pos.le ht.pos.le)))

theorem oddMass_sub_sum {ι : Type*} (D : ℕ) (f : ArithmeticFunction ℝ)
    (S : Finset ι) (g : ι → ArithmeticFunction ℝ) :
    oddTotientMass D (f - ∑ i ∈ S, g i) = oddTotientMass D f - ∑ i ∈ S, oddTotientMass D (g i) := by
  unfold oddTotientMass
  simp only [sub_apply, arith_sum_apply, sub_div, Finset.sum_div, sum_sub_distrib]
  rw [Finset.sum_comm (s := oddModuli D) (t := S)]

theorem finalWeight_mass (hη : η < 1/100000)
    (hk : 1000 ≤ k) (hu : N ≤ 2^k) (hN : 1 < N)
    (ht : Tolerance lowerFactor e) (hr : RateReady e N) (hs : SeedPair η e N aL aU)
    (hb : MarkReady e k) :
    (124757970/10000000 : ℝ) * base N ≤
      (N:ℝ) * oddTotientMass (totalLevel k) (finalWeight η k N aL aU) := by
  have h₁ := mainWeight_mass hη hu hN ht hr hs
  have h₂ : (N:ℝ) * (∑ i, oddTotientMass (totalLevel k) (repairWeight η i k N aU)) ≤
      14/1000000 * base N := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht.exceptional (base_pos universal_half hN).le)
    rw [Finset.mul_sum, Finset.sum_mul]
    exact sum_le_sum (fun i _ => repairWeight_mass hη hk hu hN ht hr hs hb i)
  rw [finalWeight, oddMass_sub_sum, mul_sub]
  linarith only [h₁,h₂]

end WangSieve

end
end

section

/-!
The S₁ estimate in terms of two independent analytic inputs.
The statements of MarkEstimate and Distribution are in Params and Weights.
-/

noncomputable section
namespace WangSieve

open Filter Finset Dyadic2k.RI
open scoped Classical

theorem lower_count (hm : MarkEstimate) (hd : Distribution) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (9356847524533 / 750000000000 : ℝ) ≤ normalizedSieve N := by
  obtain ⟨e,ht⟩ := exists_tolerance
  obtain ⟨η,hη,hη',hseed⟩ := exists_seed_pair ht.pos
  have hmark : ∀ᶠ k : ℕ in atTop, MarkReady e k := hm e ht.pos
  apply eventually_of_block
  filter_upwards [eventually_ge_atTop 1000, hmark, hd η hη hη',
    eventually_on_block hseed, eventually_on_block (eventually_rates ht.pos),
    eventually_on_block eventually_upper_ready, eventually_on_block (finish_count universal_half),
    eventually_on_block (eventually_gt_atTop 1)]
    with k hk hb hd' hs hr hupp hf hn N hl hu heven
  have hN := hn N hl
  obtain ⟨aL,aU,ha⟩ := hs N hl
  let w := finalWeight η k N aL aU
  have hp : ∀ m ≠ 0, divisorSum w m ≤ if hasSurvived N m then 1 else 0 :=
    fun _ h => finalWeight_pointwise hk hu hN.le hη' (hupp N hl η) ha h
  apply hf N hl (divisorSum w) hp
  change (124757968/10000000 : ℝ) * base N ≤ FIGold.upperSum N w
  have hmain := finalWeight_mass hη' hk hu hN ht (hr N hl) ha hb
  have herr := hd' N heven hl hu aL aU ha.lower ha.upper
  refine le_trans ?_ herr
  linarith only [hmain]

end WangSieve

end
end

section

theorem WangSieve.lower_frozen (hm : WangSieve.MarkEstimate) (hd : WangSieve.Distribution) : (by
  classical
  exact
    let defect : ℕ → ℝ := fun p =>
        if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
    let universal : ℝ := ∏' p : ℕ, (1 - defect p)
    let divisors : ℕ → ℝ := fun N =>
      ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let H : ℕ → ℝ := fun N =>
      universal * divisors N * (N : ℝ) / Real.log (N : ℝ) ^ 2
    let primeInputs : ℕ → Finset ℕ := fun N =>
      (Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)
    let allowed : ℕ → Finset ℕ := fun N =>
      (Finset.range (N + 1)).filter (fun q => q.Prime ∧ 2 < q ∧ ¬ q ∣ N)
    let hasSurvived : ℕ → ℕ → Prop := fun N m =>
      ∀ q ∈ allowed N, (q : ℝ) < (N : ℝ) ^ (9 / 100 : ℝ) → ¬ q ∣ m
    let normalizedSieve : ℕ → ℝ := fun N =>
      (∑ p ∈ Finset.range N, (@ite ℝ (p ∈ primeInputs N ∧ hasSurvived N (N - p))
      (@instDecidableAnd _ _ (Finset.decidableMem p (primeInputs N))
        (Classical.propDecidable (hasSurvived N (N - p))))
        1 0)) / H N
    show Prop from
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
        (9356847524533 / 750000000000 : ℝ) - ε ≤ normalizedSieve N) := by
  change ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    (9356847524533 / 750000000000 : ℝ) - ε ≤ WangSieve.normalizedSieve N
  intro ε hε
  obtain ⟨N₀,h₀⟩ := Filter.eventually_atTop.1 (WangSieve.lower_count hm hd)
  exact ⟨N₀,fun N hn hN => (sub_le_self _ hε.le).trans (h₀ N hn hN)⟩

end
