import K3.Sifted.Mellin
import K3.Sifted.TranslatedSieve

/-! # Distribution of the two weights in arithmetic progressions -/

/-! Uniform bounds for the two weights on ordered products. A
divisor bound suffices even on tuples with repeated coordinates. -/
noncomputable section
open Filter Finset
open scoped Classical
namespace K3

theorem tuple_count {n : ℕ} (hn : 0 < n) (N i : ℕ) {k : ℕ} (hk : k ≤ 13) :
    (tupleAt N i k n).card ≤ n.divisors.card ^ 13 := by
  have hs : tupleAt N i k n ⊆ Fintype.piFinset (fun _ : Fin k => n.divisors) := by
    intro p hp
    apply Fintype.mem_piFinset.mpr
    intro j
    apply Nat.mem_divisors.mpr
    refine ⟨?_,hn.ne'⟩
    rw [← (mem_filter.mp hp).2]
    exact dvd_prod_of_mem p (mem_univ _)
  apply (card_le_card hs).trans
  rw [Fintype.card_piFinset_const]
  exact Nat.pow_le_pow_right (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩) hk

theorem sectionScore_le {k : ℕ} (hk : k ≤ 13) (i : ℕ) (x : Fin k → ℝ) :
    |sectionScore i univ x| ≤ 8193 := by
  have h (t : Finset (Fin k)) (_ : t ∈ univ.powerset) :
      |(-1:ℝ)^t.card * cStar i (∑ j ∈ t, x j)| ≤ 1 := by
    obtain ⟨ha,hb⟩ := cStar_bound i (∑ j ∈ t, x j)
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg ha]
    exact hb.le
  have hs := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul,mul_one,card_powerset,card_univ,Fintype.card_fin] at hs
  have hu : (↑(2^k:ℕ):ℝ) ≤ 8192 := by exact_mod_cast
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans (by decide : 2^13 ≤ (8192:ℕ))
  rw [sectionScore]
  apply (abs_sub _ _).trans
  exact (add_le_add (show |(if (univ:Finset (Fin k)).card=1 then (1:ℝ) else 0)| ≤ 1
    by split <;> norm_num) (hs.trans hu)).trans (by norm_num)

theorem tupleValue_le {N i k : ℕ} (hi : i < 104) (hl : 0 < logn N) (hk : k ≤ 13)
    (divide : Bool) (p : Fin k → ℕ) :
    tupleValue N i divide p ≤ logn N*8193^2 / mixing i := by
  obtain ⟨hf,hf'⟩ := mix_range hi
  have h : mixing i ≤ (if divide then tupleB N i p else (1:ℝ)) := by
    rw [tupleB]
    split
    · apply le_add_of_nonneg_right
      exact mul_nonneg (sub_nonneg.mpr hf') (by split <;> norm_num)
    · exact hf'
  have ht := pow_le_pow_left₀ (abs_nonneg _)
    (sectionScore_le hk i (fun j => factorLog N (p j))) 2
  rw [sq_abs] at ht
  exact (div_le_div_of_nonneg_left (by positivity) hf h).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hl.le) hf.le)

theorem tupleSum_le {N i n : ℕ} (hi : i < 104) (hl : 0 < logn N)
    (hn : 0 < n) (divide : Bool) :
    tupleSum N i divide n ≤
    ((listLengths i).card*8193^2 / mixing i)*logn N*(n.divisors.card:ℝ)^13 := by
  have hf := (mix_range hi).1
  let U := logn N*8193^2 / mixing i
  have hu : 0 ≤ U := by unfold U;positivity
  have hc (k : ℕ) (hk : k ∈ listLengths i) :
      (∑ p ∈ tupleAt N i k n, tupleValue N i divide p)/(k.factorial:ℝ) ≤
      (n.divisors.card:ℝ)^13 * U := by
    have hk' := (mem_Icc.mp (mem_filter.mp hk).1).2
    apply (div_le_self (sum_nonneg fun p _ => tupleValue_nonneg hi hl _ p)
      (by exact_mod_cast Nat.factorial_pos k)).trans
    apply (sum_le_sum (s:=tupleAt N i k n) fun p _ => tupleValue_le hi hl hk' divide p).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast tuple_count hn N i hk') hu
  apply (sum_le_sum hc).trans
  rw [sum_const,nsmul_eq_mul]
  unfold U
  exact le_of_eq (by ring)

theorem tuple_uniform {i : ℕ} (hi : i < 104) :
    ∀ᶠ N : ℕ in atTop, ∀ (divide : Bool) (n : ℕ), 0 < n → n ≤ N →
      tupleSum N i divide n ≤ power N 0.02 := by
  filter_upwards [logn_pos,eventually_gt_atTop 0,
    absorb_log 1 ((listLengths i).card*8193^2/mixing i) (by norm_num : (0:ℝ) < 0.01),
    tau_uniform (by norm_num : (0:ℝ) < 0.01) 13 (by decide)]
    with N hl hN hx hd
  rw [pow_one] at hx
  intro divide n hn h
  apply (tupleSum_le hi hl hn divide).trans
  apply (mul_le_mul hx (hd n hn h) (by positivity) (power_nonneg _ _)).trans
  rw [power_mul hN,show (0.01:ℝ)+0.01=0.02 by norm_num]

end K3
end

/-! The loss at the principal character in §7. Uniformly for m ≤ N,
the part of either product weight supported off the units is at most
N^.95. This amount is divided by φ(m) in the progression estimate. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace K3

def unitLoss (N m : ℕ) (F : ℕ → ℝ) :=
  ∑ n ∈ (Ioc 0 N).filter (fun n => ¬ n.Coprime m), F n

def largeCommon (N i m : ℕ) :=
  (m.divisors.filter fun d : ℕ => power N (meshT i) ≤ (d:ℝ)).biUnion
    fun d => (Icc 1 N).filter fun n => d ∣ n

theorem tuple_nonunit {N i m n : ℕ} (hm : 0 < m) (hn : n ∈ Ioc 0 N)
    (hc : ¬ n.Coprime m) (he : n ∉ largeCommon N i m) (divide : Bool) :
    tupleSum N i divide n = 0 := by
  refine sum_eq_zero fun k _ => ?_
  have ht : tupleAt N i k n = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨hu,hp'⟩ := mem_filter.mp hp
    have hs := Fintype.mem_piFinset.mp (mem_filter.mp hu).1
    apply hc
    rw [← hp',Nat.coprime_prod_left_iff]
    intro j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp (hs j)
    rw [(Nat.mem_primesLE.mp h1).2.coprime_iff_not_dvd]
    intro h
    refine he (mem_biUnion.mpr ⟨p j,mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨h,hm.ne'⟩,h2⟩,mem_filter.mpr
      ⟨mem_Icc.mpr (mem_Ioc.mp hn),?_⟩⟩)
    rw [← hp']
    exact dvd_prod_of_mem p hj
  rw [ht,sum_empty,zero_div]

theorem largeCommon_card {N m : ℕ} (hm : 0 < m) (hle : m ≤ N) (i : ℕ) :
    ((largeCommon N i m).card:ℝ)*power N (meshT i) ≤ (m.divisors.card:ℝ)*N := by
  let s := m.divisors.filter fun d : ℕ => power N (meshT i) ≤ (d:ℝ)
  let M := fun d : ℕ => (Icc 1 N).filter fun n => d ∣ n
  have h (d : ℕ) (hd : d ∈ s) : ((M d).card:ℝ)*power N (meshT i) ≤ N := by
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    have h1 : d ∈ Icc 1 N := mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
      (Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1).trans hle⟩
    apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
    have hv : (M d).card ≤ N/d := by
      unfold M
      rw [grid_multiples h1]
      exact card_image_le.trans (by rw [Nat.card_Icc,Nat.add_sub_cancel])
    exact_mod_cast (Nat.mul_le_mul_right d hv).trans (Nat.div_mul_le_self N d)
  have hc : (largeCommon N i m).card ≤ ∑ d ∈ s, (M d).card := card_biUnion_le
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (power_nonneg _ _)).trans
  rw [Nat.cast_sum,sum_mul]
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (Nat.cast_nonneg _)

theorem tuple_unitLoss {i : ℕ} (hi : i < 104) :
    ∀ᶠ N : ℕ in atTop, ∀ (divide : Bool) (m : ℕ), 0 < m → m ≤ N →
      |unitLoss N m (tupleSum N i divide)| ≤ power N 0.95 := by
  filter_upwards [logn_pos,tuple_uniform hi,tau_uniform (by norm_num : (0:ℝ)<0.005) 1 le_rfl]
    with N hl hu hd
  intro divide m hm hle
  have hn := hm.trans_le hle
  let s := (Ioc 0 N).filter (fun n => ¬ n.Coprime m)
  let t := largeCommon N i m
  have he : unitLoss N m (tupleSum N i divide) =
      ∑ n ∈ s ∩ t, tupleSum N i divide n := by
    symm
    apply sum_subset inter_subset_left
    intro n h hnot
    exact tuple_nonunit hm (mem_filter.mp h).1 (mem_filter.mp h).2
      (fun hh => hnot (mem_inter.mpr ⟨h,hh⟩)) _
  rw [he,abs_of_nonneg (sum_nonneg (fun n _ => tupleSum_nonneg hi hl divide n))]
  apply (sum_le_sum fun n h => hu divide n (mem_Ioc.mp (mem_filter.mp
    (mem_inter.mp h).1).1).1 (mem_Ioc.mp (mem_filter.mp (mem_inter.mp h).1).1).2).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
    (inter_subset_right (s₁:=s) (s₂:=t)))) (power_nonneg _ _)).trans
  have hd' := hd m hm hle
  rw [pow_one] at hd'
  have ht : (t.card:ℝ)*power N (meshT i) ≤ power N 1.005 := by
    apply (largeCommon_card hm hle i).trans
    apply (mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg _)).trans
    rw [← power_one N,power_mul hn,show (0.005:ℝ)+1=1.005 by norm_num]
  apply le_of_mul_le_mul_right _ (power_pos hn (meshT i))
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right ht (power_nonneg _ _)).trans
  rw [power_mul hn,power_mul hn]
  exact power_mono hn (by linarith only [(t_range hi).1])

end K3
end

/-! Character orthogonality with the true principal term. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace K3

def twistWeight {m : ℕ} (χ : DirichletCharacter ℂ m) (N : ℕ) (F : ℕ → ℝ) :=
  ∑ n ∈ Ioc 0 N, χ n * (F n : ℂ)

def TwistedBound (F : ℕ → ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) [NeZero m], m ≤ N →
    ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
      ‖twistWeight χ N (F N)‖ ≤ power N (1/2+δ)

theorem principal_weight {m : ℕ} [NeZero m] (N : ℕ) (F : ℕ → ℝ) :
    twistWeight (1 : DirichletCharacter ℂ m) N F =
      ((totalWeight N F - unitLoss N m F:ℝ):ℂ) := by
  rw [twistWeight,totalWeight,unitLoss,sum_filter,← sum_sub_distrib,Complex.ofReal_sum]
  apply sum_congr rfl
  intro n _
  by_cases h : n.Coprime m
  · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n m).mpr h),one_mul,
      ite_eq_right (not_not.mpr h),sub_zero]
  · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n m).mp h),
      zero_mul,ite_eq_left h,sub_self,Complex.ofReal_zero]

theorem residue_projection {m a : ℕ} [NeZero m] (ha : a.Coprime m) (N : ℕ) (F : ℕ → ℝ) :
    ∑ χ : DirichletCharacter ℂ m, χ (a : ZMod m)⁻¹ * twistWeight χ N F =
    ((m.totient:ℝ)*classSum 0 N m a F:ℝ) := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr ha
  simp only [twistWeight,classSum,sum_filter,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_sum,mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [← sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,
    if_congr (Iff.trans eq_comm (ZMod.natCast_eq_natCast_iff n a m)) rfl rfl]
  split <;> simp

theorem weighted_AP {m N a : ℕ} [NeZero m] (ha : a.Coprime m) (F : ℕ → ℝ)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 → ‖twistWeight χ N F‖ ≤ B) :
    |classSum 0 N m a F - totalWeight N F / m.totient| ≤ B + |unitLoss N m F|/m.totient := by
  have hm : 0 < m := NeZero.pos m
  have hp : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hi : IsUnit (a : ZMod m)⁻¹ :=
    isUnit_of_dvd_one ⟨(a:ZMod m),
      (ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr ha)).symm⟩
  let s := (univ : Finset (DirichletCharacter ℂ m)).erase 1
  have he : ∑ χ ∈ s, χ (a:ZMod m)⁻¹ * twistWeight χ N F =
      ((m.totient*classSum 0 N m a F - (totalWeight N F-unitLoss N m F):ℝ):ℂ) := by
    rw [Complex.ofReal_sub,← residue_projection ha,← sum_erase_add _ _ (mem_univ
      (1:DirichletCharacter ℂ m)),MulChar.one_apply hi,one_mul,principal_weight,
      add_sub_cancel_right]
  have hu (χ : DirichletCharacter ℂ m) (hχ : χ ∈ s) :
      ‖χ (a:ZMod m)⁻¹ * twistWeight χ N F‖ ≤ B := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (h χ (mem_erase.mp hχ).1)
  have ht := (norm_sum_le _ _).trans (sum_le_sum hu)
  rw [he,Complex.norm_real,Real.norm_eq_abs,sum_const,nsmul_eq_mul] at ht
  have hc : s.card ≤ m.totient := by
    apply (card_le_univ s).trans
    rw [← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hv := ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hb)
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,mul_div_cancel₀ _ hp.ne',
    mul_add,mul_div_cancel₀ _ hp.ne']
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hv).1,(abs_le.mp hv).2,
    le_abs_self (unitLoss N m F),neg_le_abs (unitLoss N m F)]

theorem product_AP_of_twist {i : ℕ} (hi : i < 104)
    (h : ∀ d : Bool, TwistedBound (TupleWeights i d)) : ProductAP i := by
  intro d δ hδ
  filter_upwards [tuple_unitLoss hi,h d δ hδ] with N hp ht
  intro m hm hle a ha
  let : NeZero m := ⟨hm.ne'⟩
  exact (weighted_AP ha _ (power_nonneg _ _) (ht m hle)).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (hp d m hm hle) (Nat.cast_nonneg _)))

end K3
end

/-! The discontinuities of c_* are dealt with exactly. The bin
containing a boundary is the one on its right, including when the
product is 1 or the subset of coordinates is empty. -/
noncomputable section
open Filter Finset
open scoped Classical
namespace K3.Mellin

variable {k : ℕ} {F : Weight k}

def slice (N : ℕ) (s : Finset (Fin k)) (p : Fin k → ℕ) :=
  ∑ j ∈ s, factorLog N (p j)

theorem slice_nonneg {N : ℕ} (hl : 0 < logn N) (s : Finset (Fin k)) (p : Fin k → ℕ) :
    0 ≤ slice N s p :=
  sum_nonneg fun _ _ => div_nonneg (Real.log_natCast_nonneg _) hl.le

theorem slice_eq {N : ℕ} {p : Fin k → ℕ} (hp : p ∈ box N k) (s : Finset (Fin k)) :
    slice N s p = factorLog N (∏ j ∈ s, p j) := by
  unfold slice factorLog logn
  rw [← sum_div,Nat.cast_prod,Real.log_prod (fun j _ =>
    Nat.cast_ne_zero.mpr (box_prime hp j).2.ne_zero)]

theorem slice_lt {N : ℕ} (hn : 0 < N) (hl : 0 < logn N) {p : Fin k → ℕ}
    (hp : p ∈ box N k) (s : Finset (Fin k)) (a : ℝ) :
    800 * slice N s p < a ↔ (↑(∏ j ∈ s, p j):ℝ) < power N (a/800) := by
  rw [slice_eq hp,factorLog,← Real.log_lt_log_iff (Nat.cast_pos.mpr (box_product_pos hp s))
    (power_pos hn _),power,Real.log_rpow (by positivity),← lt_div_iff₀' (by norm_num : (0:ℝ)<800)]
  unfold logn at *
  rw [div_lt_iff₀ hl]

theorem Bound.bin (h : Bound F) (s : Finset (Fin k)) {j : ℕ} (hj : j < 800) :
    Bound (fun N p => if ⌊800 * slice N s p⌋₊ = j then F N p else 0) := by
  have h1 : (j:ℝ)+1 ≤ 800 := by exact_mod_cast (show j+1 ≤ 800 from hj)
  have h2 : (j:ℝ)/800 ≤ 1 := by linarith
  have h3 : ((j:ℝ)+1)/800 ≤ 1 := by linarith
  apply ((h.ge s h2).lt s h3).congr
  filter_upwards [eventually_gt_atTop 0,logn_pos] with N hn hl
  intro p hp
  have he : ⌊800 * slice N s p⌋₊ = j ↔
      power N (j/800) ≤ (↑(∏ a ∈ s, p a):ℝ) ∧
        (↑(∏ a ∈ s, p a):ℝ) < power N ((j+1)/800) := by
    rw [Nat.floor_eq_iff (mul_nonneg (by norm_num) (slice_nonneg hl s p)),
      ← not_lt, slice_lt hn hl hp, slice_lt hn hl hp, not_lt]
  rw [if_congr he rfl rfl]
  split_ifs <;> simp_all only [and_self,not_true_eq_false,and_false,false_and]

theorem cStar_as_sum {i : ℕ} (hi : i < 104) {x : ℝ} (hx : 0 ≤ x) (v : ℝ) :
    (∑ j ∈ range 800, ((cNum i j:ℝ)/4194304) *
      if ⌊800*x⌋₊=j then v else 0) = cStar i x*v := by
  by_cases h : ⌊800*x⌋₊ < 800
  · rw [sum_eq_single_of_mem _ (mem_range.mpr h),ite_eq_left rfl,cStar,ite_eq_right hx.not_gt]
    intro j _ hj
    rw [ite_eq_right (Ne.symm hj),mul_zero]
  · have ht : 1 ≤ x := by
      have hx' : ¬ 800*x < (↑(800:ℕ):ℝ) :=
        mt (Nat.floor_lt (by positivity : 0 ≤ 800*x)).mpr h
      norm_num at hx'
      linarith
    have hz : meshH i ≤ x := by rw [meshH];linarith only [ht,(t_range hi).2]
    rw [cStar_out hz,zero_mul]
    exact sum_eq_zero fun j hj => by
      rw [ite_eq_right (ne_of_gt ((mem_range.mp hj).trans_le (not_lt.mp h))),mul_zero]

theorem Bound.step (h : Bound F) (s : Finset (Fin k)) {i : ℕ} (hi : i < 104) :
    Bound (fun N p => cStar i (slice N s p) * F N p) := by
  let f (j : ℕ) (N : ℕ) (p : Fin k → ℕ) :=
    (cNum i j:ℝ)/4194304 * (if ⌊800 * slice N s p⌋₊=j then F N p else 0)
  apply (Bound.sum (range 800) f
    (fun j hj => (h.bin s (mem_range.mp hj)).scale _)).congr
  exact logn_pos.mono fun N hl p _ => cStar_as_sum hi (slice_nonneg hl _ _) _

end K3.Mellin
end

/-! Inserting the score twice and, if required, its positive
denominator. All operations use the fixed table of §8. -/
noncomputable section
open Filter Finset
open scoped Classical
namespace K3.Mellin

variable {k : ℕ} {F : Weight k}

def raw (i : ℕ) : Weight k :=
  fun N p => sectionScore i univ (fun j => factorLog N (p j))

theorem Bound.score (h : Bound F) {i : ℕ} (hi : i < 104) :
    Bound (fun N p => raw i N p * F N p) := by
  let c : ℝ := if (univ:Finset (Fin k)).card = 1 then 1 else 0
  let f (s : Finset (Fin k)) (N : ℕ) (p : Fin k → ℕ) :=
    (-1:ℝ)^s.card * (cStar i (slice N s p) * F N p)
  have hs := Bound.sum univ.powerset f (fun s _ => (h.step s hi).scale _)
  apply ((h.scale c).sub hs).congr
  exact Eventually.of_forall fun N p _ => by
    simp only [raw,sectionScore,sub_mul,Finset.sum_mul,c,f,slice,mul_assoc]

theorem Bound.allLarge (h : Bound F) {r : ℝ} (hr : r ≤ 1) (s : Finset (Fin k)) :
    Bound (fun N p => if ∀ j ∈ s, power N r ≤ (p j:ℝ) then F N p else 0) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert j s hj ih =>
    apply (ih.ge {j} hr).congr
    exact Eventually.of_forall fun N p _ => by
      simp only [prod_singleton,forall_mem_insert]
      split <;> simp_all only [true_and,false_and,ite_false]

theorem Bound.minimum (h : Bound F) {r : ℝ} (hr : r ≤ 1) :
    Bound (fun N p => if ∀ j, power N r ≤ (p j:ℝ) then F N p else 0) := by
  simpa only [mem_univ,forall_const] using h.allLarge hr univ

theorem Bound.divideB (h : Bound F) (i : ℕ) (divide : Bool) :
    Bound (fun N p => F N p / (if divide then tupleB N i p else 1)) := by
  cases divide
  · simpa only [Bool.false_eq_true,ite_false,div_one] using h
  have hu := h.minimum (show meshY ≤ 1 by rw [y_exact];norm_num)
  let c := (mixing i)⁻¹
  apply ((h.scale c).sub (hu.scale (c-1))).congr
  exact Eventually.of_forall fun N p _ => by
    rw [tupleB,ite_eq_left rfl]
    split
    · rw [mul_one,add_sub_cancel,div_one]
      ring
    · rw [mul_zero,mul_zero,add_zero,sub_zero,div_eq_mul_inv,mul_comm]

def scorePoly (i : ℕ) (divide : Bool) : Weight k :=
  fun N p => if ∀ j, power N (meshT i) ≤ (p j:ℝ) then
    raw i N p ^ 2 / (if divide then tupleB N i p else 1) else 0

theorem score_poly (hGRH : Goldbach.GRH) {i : ℕ} (hi : i < 104) (k : ℕ) (divide : Bool) :
    Bound (k:=k) (scorePoly i divide) := by
  have h := (((initial_bound hGRH k).score hi).score hi).divideB i divide
  have ht : meshT i ≤ 1 := by linarith only [(t_range hi).2]
  unfold scorePoly
  simpa only [sq,mul_one] using h.minimum ht

end K3.Mellin
end

/-! One further Mellin integral on a line just to the right of
one half imposes the condition on the whole product. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace K3.Mellin

variable {m k : ℕ} {F : Weight k}

def entry (χ : DirichletCharacter ℂ m) (N : ℕ) (F : Weight k) (p : Fin k → ℕ) :=
  χ (↑(∏ j, p j):ZMod m) * (F N p:ℂ)

def sharp (χ : DirichletCharacter ℂ m) (N X : ℕ) (F : Weight k) :=
  ∑ p ∈ box N k, if (∏ j, p j) ≤ X then entry χ N F p else 0

def window (χ : DirichletCharacter ℂ m) (N : ℕ) (F : Weight k) :=
  ∑ p ∈ box N k, if inWindow N (∏ j, p j) then entry χ N F p else 0

theorem all_translate (χ : DirichletCharacter ℂ m) (w : ℂ) (N : ℕ) (F : Weight k) :
    ∑ p ∈ box N k, entry χ N F p * (↑(∏ j, p j):ℂ)^(-w) =
      poly χ (fun _ => w) N F := by
  apply sum_congr rfl
  intro p _
  rw [entry,word,prod_cpow,Nat.cast_prod,map_prod]
  simp only [point,prod_mul_distrib]
  rw [mul_right_comm]

theorem Bound.sharp (h : Bound F) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) [NeZero m], m ≤ N →
      ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
      ∀ X ≤ N, ‖sharp χ N X F‖ ≤ power N (1/2+δ) := by
  let e := min (δ/5) (1/4)
  let σ := 1/2+e
  have he : 0 < e := by unfold e;positivity
  have h1 : e ≤ 1/4 := min_le_right _ _
  have h2 : 5*e ≤ δ := by linarith only [show e ≤ δ/5 from min_le_left _ _]
  have hs : 0 < σ := by unfold σ;positivity
  have hs' : σ ≤ 1 := by unfold σ;linarith
  filter_upwards [h _ _ he he,const_power (cutFactor σ e) he,eventually_gt_atTop 0]
    with N ht hc hn
  intro m _ hm χ hχ X hx
  have hu (t : ℝ) :
      ‖∑ p ∈ box N k, entry χ N F p * (↑(∏ j, p j):ℂ)^(-line σ t)‖ ≤
        power N e * H t^e := by
    rw [all_translate]
    apply ht m hm χ hχ
    exact ⟨H_one _,fun _ => by rw [line_re],
      fun _ => by rw [line_re];unfold σ;linarith,fun _ => by rw [line_im]⟩
  apply (finite_bound (box N k) (entry χ N F) (fun p => ∏ j, p j)
    (fun _ hp => box_product_pos hp univ) hx hs hs' he (by linarith)
    (power_nonneg _ _) hu).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (power_nonneg _ _))
    (power_nonneg _ _)).trans
  rw [power_mul hn,power_mul hn]
  exact power_mono hn (by unfold σ;linarith)

theorem window_eq {N : ℕ} (hl : 1 ≤ logn N) (χ : DirichletCharacter ℂ m)
    (F : Weight k) :
    window χ N F = sharp χ N N F - sharp χ N ⌊(N:ℝ)/logn N^10⌋₊ F := by
  have h0 := zero_lt_one.trans_le hl
  have ht : (N:ℝ)/logn N^10 ≤ N :=
    div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hl)
  rw [window,sharp,sharp,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  let n := ∏ j, p j
  have hv : n ≤ ⌊(N:ℝ)/logn N^10⌋₊ ↔ (n:ℝ) ≤ (N:ℝ)/logn N^10 :=
    Nat.le_floor_iff (by positivity)
  have he : inWindow N n ↔ n ≤ N ∧ ¬ n ≤ ⌊(N:ℝ)/logn N^10⌋₊ := by
    rw [inWindow,hv,not_le]
  rw [if_congr he rfl rfl]
  change (if n ≤ N ∧ ¬n ≤ ⌊(N:ℝ)/logn N^10⌋₊ then entry χ N F p else 0) =
    (if n ≤ N then entry χ N F p else 0) -
    (if n ≤ ⌊(N:ℝ)/logn N^10⌋₊ then entry χ N F p else 0)
  by_cases hh : n ≤ ⌊(N:ℝ)/logn N^10⌋₊
  · have hn : n ≤ N := Nat.cast_le.mp ((hv.mp hh).trans ht)
    simp only [hh,hn,not_true_eq_false,and_false,ite_false,ite_true,sub_self]
  · simp only [hh,not_false_eq_true,and_true,ite_false,sub_zero]

theorem Bound.window (h : Bound F) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) [NeZero m], m ≤ N →
      ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
        ‖window χ N F‖ ≤ power N (1/2+δ) := by
  filter_upwards [h.sharp (half_pos hδ),const_power 2 (half_pos hδ),eventually_gt_atTop 0,
    logn_top.eventually (eventually_ge_atTop 1)] with N ht hc hn hl
  intro m _ hm χ hχ
  have hx : ⌊(N:ℝ)/logn N^10⌋₊ ≤ N :=
    Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hl))
  rw [window_eq hl]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (ht m hm χ hχ N le_rfl) (ht m hm χ hχ _ hx)).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right hc (power_nonneg _ _)).trans
  rw [power_mul hn,show δ/2+(1/2+δ/2)=1/2+δ by ring]

end K3.Mellin
end

/-! Collecting the ordered tuples by their product recovers the
arithmetic sequence used in the sieve, with precisely the factor
log N / k! for each length. -/
noncomputable section
open Filter Finset Complex
open scoped Classical
namespace K3.Mellin

theorem ordered_filter (N i k : ℕ) :
    orderedPrimes N i k = (box N k).filter fun p =>
      (∀ j, power N (meshT i) ≤ (p j:ℝ)) ∧ inWindow N (∏ j, p j) := by
  ext p
  simp only [orderedPrimes,box,mem_filter,Fintype.mem_piFinset,primePool,forall_and,and_assoc]

theorem ordered_window {m : ℕ} (χ : DirichletCharacter ℂ m)
    (N i k : ℕ) (divide : Bool) :
    (∑ p ∈ orderedPrimes N i k, χ (↑(∏ j, p j):ZMod m) * (tupleValue N i divide p:ℂ)) =
      (logn N:ℂ) * window χ N (scorePoly (k:=k) i divide) := by
  rw [ordered_filter,sum_filter,window,mul_sum]
  apply sum_congr rfl
  intro p _
  by_cases hw : inWindow N (∏ j, p j)
  · rw [ite_eq_left hw,entry,scorePoly]
    by_cases hs : ∀ j, power N (meshT i) ≤ (p j:ℝ)
    · rw [ite_eq_left (And.intro hs hw),ite_eq_left hs,raw,tupleValue,ofReal_div,
        ofReal_mul,ofReal_div]
      ring
    · rw [ite_eq_right (fun h => hs h.1),ite_eq_right hs,ofReal_zero,mul_zero,mul_zero]
  · rw [ite_eq_right (fun h => hw h.2),ite_eq_right hw,mul_zero]

theorem by_product {m : ℕ} (χ : DirichletCharacter ℂ m)
    (N i k : ℕ) (divide : Bool) :
    ∑ n ∈ Ioc 0 N, χ n * ((↑(∑ p ∈ tupleAt N i k n, tupleValue N i divide p):ℂ)) =
      (logn N:ℂ) * window χ N (scorePoly (k:=k) i divide) := by
  rw [← ordered_window]
  simp only [tupleAt,sum_filter,ofReal_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have hx := (mem_filter.mp hp).2
  have hn : (∏ j, p j) ∈ Ioc 0 N := by
    have hb : p ∈ box N k := (mem_filter.mp ((ordered_filter N i k) ▸ hp)).1
    exact mem_Ioc.mpr ⟨box_product_pos hb univ,hx.1⟩
  rw [sum_eq_single_of_mem _ hn]
  · rw [ite_eq_left rfl]
  · intro n _ hn'
    rw [ite_eq_right (Ne.symm hn'),ofReal_zero,mul_zero]

theorem transform {m : ℕ} (χ : DirichletCharacter ℂ m)
    (N i : ℕ) (divide : Bool) :
    twistWeight χ N (tupleSum N i divide) =
    ∑ k ∈ listLengths i, (logn N:ℂ) *
      window χ N (scorePoly (k:=k) i divide) / (k.factorial:ℂ) := by
  unfold twistWeight tupleSum
  simp only [ofReal_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← by_product,sum_div]
  apply sum_congr rfl
  intro n _
  rw [ofReal_div,ofReal_natCast,mul_div_assoc]

end K3.Mellin
end

/-! We use GRH for Dirichlet L-functions to estimate the distribution
of weighted products of primes in arithmetic progressions. The products
may have repeated prime factors. -/
noncomputable section
open Filter Finset
open scoped Classical
namespace K3.Mellin

theorem tuple_nonprincipal (hGRH : Goldbach.GRH) {i : ℕ} (hi : i < 104) (divide : Bool) :
    TwistedBound (TupleWeights i divide) := by
  intro δ hd
  have hs : ∀ᶠ N : ℕ in atTop, ∀ k ∈ listLengths i, ∀ (m : ℕ) [NeZero m], m ≤ N →
      ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
        ‖window χ N (scorePoly (k:=k) i divide)‖ ≤ power N (1/2+δ/2) :=
    (Filter.eventually_all_finset _).mpr fun k _ => (score_poly hGRH hi k divide).window (half_pos hd)
  filter_upwards [hs,absorb_log 1 (listLengths i).card (half_pos hd),
    logn_pos,eventually_gt_atTop 0] with N ht hc hl hn
  intro m _ hm χ hχ
  have h (k : ℕ) (hk : k ∈ listLengths i) :
      ‖(logn N:ℂ)*window χ N (scorePoly (k:=k) i divide)/(k.factorial:ℂ)‖ ≤
        logn N*power N (1/2+δ/2) := by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl,Complex.norm_natCast]
    exact (div_le_self (mul_nonneg hl.le (norm_nonneg _))
      (by exact_mod_cast Nat.factorial_pos k)).trans
        (mul_le_mul_of_nonneg_left (ht k hk m hm χ hχ) hl.le)
  rw [TupleWeights,transform]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  rw [pow_one] at hc
  apply (mul_le_mul_of_nonneg_right hc (power_nonneg _ _)).trans
  rw [power_mul hn,show δ/2+(1/2+δ/2)=1/2+δ by ring]

end K3.Mellin

namespace K3

theorem product_AP (hGRH : Goldbach.GRH) {i : ℕ} (hi : i < 104) : ProductAP i :=
  product_AP_of_twist hi (Mellin.tuple_nonprincipal hGRH hi)

set_option maxRecDepth 8192 in
theorem base_rough_mass (hGRH : Goldbach.GRH) {i : ℕ} (hi : i < 104) (hm : ProductMass i) :
    RoughMass base i :=
  rough_mass_from_tuples (primorialOdd_odd 50000) hi
    (tuple_mass_from_AP i (Nat.mul_pos (by decide) base_pos) (product_AP hGRH hi) hm)

set_option maxRecDepth 8192 in
theorem base_rough_upper (hGRH : Goldbach.GRH) {i : ℕ} (hi : i < 104) (hm : ProductMass i)
    (ho : ∀ l < 104, Rosser.OrdinarySieve l) :
    RoughUpper base i :=
  rough_upper_from_tuples (b:=50000) (by decide) hi
    (tuple_sieve_from_AP (b:=50000) (by decide) hi (product_AP hGRH hi) hm ho)

end K3
end
