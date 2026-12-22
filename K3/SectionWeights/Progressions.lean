import K3.SectionWeights.Cuts

/-! # Distribution of general weights before sifting

The total mass gives the main term. The loss outside the units is
counted separately so that it is divided by the totient. -/

noncomputable section
open Filter Finset K3.Mellin
open scoped Classical
namespace K3.SectionWeight

theorem ordered_le {N i n : ℕ} (P : Profile) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k ≤ 13, ∀ x, P.val k x ≤ C) (hl : 0 < logn N) (hn : 0 < n) :
    ordered P i N n ≤
      ((listLengths i).card*C)*logn N*(n.divisors.card:ℝ)^13 := by
  let U := logn N*C
  have hu : 0 ≤ U := by unfold U;positivity
  have hc (k : ℕ) (hk : k ∈ listLengths i) :
      (∑ p ∈ tupleAt N i k n, contribution P N p)/(k.factorial:ℝ) ≤
      (n.divisors.card:ℝ)^13 * U := by
    have hk' := (mem_Icc.mp (mem_filter.mp hk).1).2
    apply (div_le_self (sum_nonneg fun p _ => contribution_nonneg P N p)
      (by exact_mod_cast Nat.factorial_pos k)).trans
    apply (sum_le_sum (s:=tupleAt N i k n) (fun p _ =>
      mul_le_mul_of_nonneg_left (h k hk' (Slice.logs N p)) hl.le)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast tuple_count hn N i hk') hu
  apply (sum_le_sum hc).trans
  rw [sum_const,nsmul_eq_mul]
  unfold U
  exact le_of_eq (by ring)

theorem uniform (P : Profile) (i : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ N → ordered P i N n ≤ power N 0.02 := by
  obtain ⟨C,hC,hc⟩ := P.bounded
  filter_upwards [logn_pos,eventually_gt_atTop 0,
    absorb_log 1 ((listLengths i).card*C) (by norm_num : (0:ℝ) < 0.01),
    tau_uniform (by norm_num : (0:ℝ) < 0.01) 13 (by decide)]
    with N hl hN hx hd
  rw [pow_one] at hx
  intro n hn h
  apply (ordered_le P hC hc hl hn).trans
  apply (mul_le_mul hx (hd n hn h) (by positivity) (power_nonneg _ _)).trans
  rw [power_mul hN,show (0.01:ℝ)+0.01=0.02 by norm_num]

theorem nonunit {N i m n : ℕ} (hm : 0 < m) (hn : n ∈ Ioc 0 N)
    (hc : ¬ n.Coprime m) (he : n ∉ largeCommon N i m) (P : Profile) :
    ordered P i N n = 0 := by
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

theorem unit_loss {i : ℕ} (hi : i < 104) (P : Profile) :
    ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ), 0 < m → m ≤ N →
      |unitLoss N m (ordered P i N)| ≤ power N 0.95 := by
  filter_upwards [logn_pos,uniform P i,tau_uniform (by norm_num : (0:ℝ)<0.005) 1 le_rfl]
    with N hl hu hd
  intro m hm hle
  have hn := hm.trans_le hle
  let s := (Ioc 0 N).filter (fun n => ¬ n.Coprime m)
  let t := largeCommon N i m
  have he : unitLoss N m (ordered P i N) =
      ∑ n ∈ s ∩ t, ordered P i N n := by
    symm
    apply sum_subset inter_subset_left
    intro n h hnot
    exact nonunit hm (mem_filter.mp h).1 (mem_filter.mp h).2
      (fun hh => hnot (mem_inter.mpr ⟨h,hh⟩)) P
  rw [he,abs_of_nonneg (sum_nonneg (fun n _ => ordered_nonneg P i N n))]
  apply (sum_le_sum fun n h => hu n (mem_Ioc.mp (mem_filter.mp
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


open Complex in
theorem ordered_window {m : ℕ} (χ : DirichletCharacter ℂ m)
    (N i k : ℕ) (P : Profile) :
    (∑ p ∈ orderedPrimes N i k, χ (↑(∏ j, p j):ZMod m) * (contribution P N p:ℂ)) =
      (logn N:ℂ) * window χ N (polynomial (k:=k) P i) := by
  rw [ordered_filter,sum_filter,window,mul_sum]
  apply sum_congr rfl
  intro p _
  by_cases hw : inWindow N (∏ j, p j)
  · by_cases hs : ∀ j, power N (meshT i) ≤ (p j:ℝ)
    · rw [ite_eq_left (And.intro hs hw),ite_eq_left hw,entry,polynomial,
        ite_eq_left hs,capped,ite_eq_left hw.1,contribution,ofReal_mul]
      ring
    · rw [ite_eq_right (fun h => hs h.1),ite_eq_left hw,entry,polynomial,
        ite_eq_right hs,ofReal_zero,mul_zero,mul_zero]
  · rw [ite_eq_right (fun h => hw h.2),ite_eq_right hw,mul_zero]

open Complex in
theorem by_product {m : ℕ} (χ : DirichletCharacter ℂ m)
    (N i k : ℕ) (P : Profile) :
    ∑ n ∈ Ioc 0 N, χ n * ((↑(∑ p ∈ tupleAt N i k n, contribution P N p):ℂ)) =
      (logn N:ℂ) * window χ N (polynomial (k:=k) P i) := by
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

open Complex in
theorem transform {m : ℕ} (χ : DirichletCharacter ℂ m)
    (N i : ℕ) (P : Profile) :
    twistWeight χ N (ordered P i N) =
    ∑ k ∈ listLengths i, (logn N:ℂ) *
      window χ N (polynomial (k:=k) P i) / (k.factorial:ℂ) := by
  unfold twistWeight ordered
  simp only [ofReal_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← by_product,sum_div]
  apply sum_congr rfl
  intro n _
  rw [ofReal_div,ofReal_natCast,mul_div_assoc]

theorem nonprincipal (hGRH : Goldbach.GRH) {i : ℕ} (hi : i < 104) (P : Profile) :
    TwistedBound (ordered P i) := by
  intro δ hd
  have hs : ∀ᶠ N : ℕ in atTop, ∀ k ∈ listLengths i, ∀ (m : ℕ) [NeZero m], m ≤ N →
      ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
        ‖window χ N (polynomial (k:=k) P i)‖ ≤ power N (1/2+δ/2) :=
    (Filter.eventually_all_finset _).mpr fun k _ => (polynomial_bound (k:=k) hGRH P hi).window (half_pos hd)
  filter_upwards [hs,absorb_log 1 (listLengths i).card (half_pos hd),
    logn_pos,eventually_gt_atTop 0] with N ht hc hl hn
  intro m _ hm χ hχ
  have h (k : ℕ) (hk : k ∈ listLengths i) :
      ‖(logn N:ℂ)*window χ N (polynomial (k:=k) P i)/(k.factorial:ℂ)‖ ≤
        logn N*power N (1/2+δ/2) := by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl,Complex.norm_natCast]
    exact (div_le_self (mul_nonneg hl.le (norm_nonneg _))
      (by exact_mod_cast Nat.factorial_pos k)).trans
        (mul_le_mul_of_nonneg_left (ht k hk m hm χ hχ) hl.le)
  rw [transform]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  rw [pow_one] at hc
  apply (mul_le_mul_of_nonneg_right hc (power_nonneg _ _)).trans
  rw [power_mul hn,show δ/2+(1/2+δ/2)=1/2+δ by ring]

theorem progression (grh : Goldbach.GRH) {i : ℕ} (hi : i < 104) (P : Profile) :
    APBound (ordered P i) := by
  intro δ hδ
  filter_upwards [unit_loss hi P,nonprincipal grh hi P δ hδ] with N hp ht
  intro m hm hle a ha
  let : NeZero m := ⟨hm.ne'⟩
  exact (weighted_AP ha _ (power_nonneg _ _) (ht m hle)).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (hp m hm hle) (Nat.cast_nonneg _)))

end K3.SectionWeight
end
