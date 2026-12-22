import K3.SectionWeights.Profile

/-! # From ordered tuples to integers

Prime factors are listed with multiplicity. On the squarefree part the
fiber over an integer consists of exactly the k! distinct orderings. -/

noncomputable section
open Finset Filter K3.Slice
open scoped Classical
namespace K3.SectionWeight

variable {N i n k : ℕ} {p : Fin k → ℕ}

/-- The arithmetic function a_Φ of Lemma 7. -/
def weight (P : Profile) (i N n : ℕ) : ℝ :=
  if rough N (meshT i) n then contribution P N n.primeFactorsList.get else 0

theorem factor_product (hn : n ≠ 0) :
    ∏ j, n.primeFactorsList.get j = n := by
  rw [← List.prod_ofFn,List.ofFn_get,Nat.prod_primeFactorsList hn]

theorem length_bound (hi : i < 104) (hN : 0 < N) (hl : 0 < logn N)
    (hn : 1 < n) (hr : rough N (meshT i) n) :
    n.primeFactorsList.length ∈ listLengths i := by
  have h1 := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil n).mpr hn)
  let q := n.primeFactorsList.get
  have he : (n:ℝ) = ∏ j, (q j:ℝ) := by
    rw [← Nat.cast_prod,factor_product (Nat.ne_of_gt (one_pos.trans hn))]
  have hp (j) := Nat.mem_primeFactorsList'.mp (n.primeFactorsList.get_mem j)
  have hv (j) (_ : j ∈ univ) : meshT i ≤ factorLog N (q j) := by
    have h := Real.log_le_log (power_pos hN _) (hr.2 (q j) (hp j).1 (hp j).2.1)
    rw [power,Real.log_rpow (by positivity)] at h
    rw [factorLog,le_div_iff₀ hl]
    exact h
  have hh := sum_le_sum hv
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
  have h2 : (n.primeFactorsList.length:ℝ)*meshT i ≤ 1 := by
    apply hh.trans
    unfold factorLog logn
    rw [← sum_div,← Real.log_prod (fun j _ => Nat.cast_ne_zero.mpr (hp j).1.ne_zero),← he]
    exact (div_le_one hl).mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr hr.1.1))
  have h3 : (n.primeFactorsList.length:ℝ) < 14 := by
    nlinarith only [h2,(t_range hi).1,Nat.cast_nonneg (α:=ℝ) n.primeFactorsList.length]
  have ht : n.primeFactorsList.length < 14 := by exact_mod_cast h3
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,by omega⟩,h2⟩

theorem list_fiber (hp : p ∈ tupleAt N i k n) :
    (List.ofFn p).Perm n.primeFactorsList := by
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  apply Nat.primeFactorsList_unique ((List.prod_ofFn).trans he)
  intro q hq
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
  exact (member hm j).2.1

def listEquiv (hs : Squarefree n) : Fin n.primeFactorsList.length ≃ n.primeFactors :=
  Equiv.ofBijective (fun j => ⟨n.primeFactorsList.get j,
    Nat.mem_primeFactors.mpr (Nat.mem_primeFactorsList'.mp (n.primeFactorsList.get_mem j))⟩)
    (by
      constructor
      · exact fun _ _ h => hs.nodup_primeFactorsList.get_inj_iff.mp (congrArg Subtype.val h)
      · intro q
        obtain ⟨j,hj⟩ := List.mem_iff_get.mp (Nat.mem_primeFactorsList'.mpr
          (Nat.mem_primeFactors.mp q.prop))
        exact ⟨j,Subtype.ext hj⟩)

theorem square_fiber (hs : Squarefree n) (hr : rough N (meshT i) n) (k : ℕ) :
    tupleAt N i k n = (univ : Finset (Fin k ≃ n.primeFactors)).image
      (fun e => enumerate e) := by
  ext p
  constructor
  · intro hp
    have h := list_fiber hp
    have hi := List.nodup_ofFn.mp (h.nodup_iff.mpr hs.nodup_primeFactorsList)
    let f : Fin k → n.primeFactors := fun j => ⟨p j,Nat.mem_primeFactors.mpr
      (Nat.mem_primeFactorsList'.mp (h.mem_iff.mp (List.mem_ofFn.mpr ⟨j,rfl⟩)))⟩
    have hb : Function.Bijective f := by
      constructor
      · exact fun _ _ e => hi (congrArg Subtype.val e)
      · intro q
        obtain ⟨j,hj⟩ := List.mem_ofFn.mp (h.mem_iff.mpr
          (Nat.mem_primeFactorsList'.mpr (Nat.mem_primeFactors.mp q.prop)))
        exact ⟨j,Subtype.ext hj⟩
    exact mem_image.mpr ⟨Equiv.ofBijective f hb,mem_univ _,rfl⟩
  · intro hp
    obtain ⟨e,_,rfl⟩ := mem_image.mp hp
    exact enumerate_mem hr hs e

theorem enumerate_value (P : Profile) (hs : Squarefree n) (hr : rough N (meshT i) n)
    (e : Fin n.primeFactorsList.length ≃ n.primeFactors) :
    contribution P N (enumerate e) = weight P i N n := by
  have hx : logs N (enumerate e) =
      logs N n.primeFactorsList.get ∘ (e.trans (listEquiv hs).symm) := by
    funext j
    change factorLog N (e j).val =
      factorLog N (listEquiv hs ((listEquiv hs).symm (e j))).val
    rw [Equiv.apply_symm_apply]
  rw [weight,ite_eq_left hr,contribution,contribution,hx,P.symm]

theorem square_identity (P : Profile) (hs : Squarefree n) (hr : rough N (meshT i) n)
    (hk : n.primeFactorsList.length ∈ listLengths i) :
    ordered P i N n = weight P i N n := by
  rw [ordered,sum_eq_single_of_mem _ hk]
  · rw [square_fiber hs hr,sum_image enumerate_distinct.injOn]
    simp only [enumerate_value P hs hr,sum_const,card_univ,Fintype.card_equiv (listEquiv hs),
      Fintype.card_fin,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by positivity)
  · intro k _ h
    have he : tupleAt N i k n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun p hp => h (List.length_ofFn.symm.trans (list_fiber hp).length_eq)
    rw [he,sum_empty,zero_div]

end K3.SectionWeight
end
