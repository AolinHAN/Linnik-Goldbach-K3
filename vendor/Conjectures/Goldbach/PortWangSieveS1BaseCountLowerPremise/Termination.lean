import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Allocation
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Prefixes
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveLayers

section

noncomputable section
namespace WangS1.Split
open Finset WangSieve

def initial (r i : ℕ) := (univ : Finset (Fin r)).filter fun j => j.val < i

variable {r k : ℕ} {v : Fin r → ℝ} {x : Fin r → ℕ} {i : ℕ}

theorem mem_initial {j : Fin r} : j ∈ initial r i ↔ j.val < i := by simp [initial]

theorem initial_succ (hi : i < r) :
    initial r (i+1) = insert (⟨i,hi⟩ : Fin r) (initial r i) := by
  ext j
  simp only [mem_initial,mem_insert,Fin.ext_iff]
  omega

theorem initial_card (hi : i ≤ r) : (initial r i).card = i := by
  induction i with
  | zero => simp [initial]
  | succ i ih =>
    rw [initial_succ (by omega),card_insert_of_notMem (by simp [mem_initial]),ih (by omega)]

theorem term_fin (hi : i < r) : term v (List.finRange r) i = v ⟨i,hi⟩ := by
  rw [term_eq (by simpa),List.getElem_finRange]
  rfl

theorem term_out (hi : r ≤ i) : term v (List.finRange r) i = 0 :=
  term_nil (by simpa)

theorem acc_fin (hi : i ≤ r) : acc v (List.finRange r) i = ∑ j ∈ initial r i, v j := by
  induction i with
  | zero => simp [initial]
  | succ i ih =>
    rw [acc_succ,term_fin (by omega),initial_succ (by omega),
      sum_insert (by simp [mem_initial]),add_comm,ih (by omega)]

def topSet (x : Fin r → ℕ) (i : ℕ) : Finset ℕ := (initial r i).image x

theorem top_card (hx : StrictAnti x) (hi : i ≤ r) : (topSet x i).card = i := by
  rw [topSet,card_image_of_injective _ hx.injective,initial_card hi]

theorem mem_top {p : ℕ} : p ∈ topSet x i ↔ ∃ j : Fin r, j.val < i ∧ x j = p := by
  simp only [topSet,mem_image,mem_initial]

theorem forall_top (hi : i ≤ r) {P : ℝ → Prop} :
    (∀ p ∈ topSet x i, P (bin k p)) ↔
      ∀ j : ℕ, j < i → P (term (fun t => bin k (x t)) (List.finRange r) j) := by
  constructor
  · intro h j hj
    rw [term_fin (hj.trans_le hi)]
    exact h _ (mem_top.mpr ⟨⟨j,hj.trans_le hi⟩,hj,rfl⟩)
  · intro h p hp
    obtain ⟨j,hj,rfl⟩ := mem_top.mp hp
    simpa only [term_fin j.isLt] using h j.val hj

theorem top_sum (hx : StrictAnti x) (hi : i ≤ r) :
    (∑ p ∈ topSet x i, bin k p) =
      acc (fun j => bin k (x j)) (List.finRange r) i := by
  rw [topSet,sum_image hx.injective.injOn,acc_fin hi]

theorem top_erase (hx : StrictAnti x) (hi : i < r) :
    (topSet x (i+1)).erase (x ⟨i,hi⟩) = topSet x i := by
  have hn : x ⟨i,hi⟩ ∉ topSet x i := by
    intro h
    obtain ⟨j,hj,he⟩ := mem_top.mp h
    rw [hx.injective he] at hj
    exact lt_irrefl _ hj
  unfold topSet at *
  rw [initial_succ hi,image_insert,erase_insert hn]

theorem top_min (hx : StrictAnti x) (hi : i < r) :
    x ⟨i,hi⟩ ∈ topSet x (i+1) ∧ ∀ p ∈ topSet x (i+1), x ⟨i,hi⟩ ≤ p := by
  refine ⟨mem_top.mpr ⟨⟨i,hi⟩,Nat.lt_succ_self i,rfl⟩,?_⟩
  intro p hp
  obtain ⟨j,hj,rfl⟩ := mem_top.mp hp
  exact hx.antitone (show j.val ≤ i by omega)

theorem top_pair (hx : StrictAnti x) (hi : i+1 < r) :
    finalPair (topSet x (i+2)) (x ⟨i+1,hi⟩) (x ⟨i,by omega⟩) := by
  unfold finalPair
  rw [top_erase hx hi]
  exact ⟨(top_min hx hi).1,(top_min hx (by omega : i < r)).1,
    (top_min hx hi).2,(top_min hx (by omega : i < r)).2⟩

theorem top_eq_filter (hx : StrictAnti x) (hi : i < r) :
    topSet x (i+1) = (univ.image x).filter (fun p => x ⟨i,hi⟩ ≤ p) := by
  ext p
  rw [mem_top,mem_filter]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨mem_image.mpr ⟨j,mem_univ _,rfl⟩,hx.antitone (show j.val ≤ i by omega)⟩
  rintro ⟨hp,he⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  exact ⟨j,Nat.lt_succ_of_le (hx.le_iff_ge.mp he),rfl⟩

theorem top_evenCut (hx : StrictAnti x) (hi : i+1 < r) (ho : Odd i)
    (h : Profile (fun j => bin k (x j)) (List.finRange r)) :
    evenCut k (topSet x (i+2)) := by
  refine ⟨_,_,top_pair hx hi,?_⟩
  rw [top_erase hx hi,top_sum hx hi.le,acc_succ]
  have hi' : i < r := by omega
  rw [term_fin hi']
  have hh := h.cube i ho
  rw [term_fin hi'] at hh
  linarith

end WangS1.Split

end
end

section

/-! The upper endpoint in each dyadic prime bin is harmless once the
number of large prime factors has been bounded. -/

noncomputable section
namespace WangS1.Split
open Finset WangSieve Dyadic2k.RI

def tagWeight (k j : ℕ) : ℝ :=
  min (9 / 100) (((j+1 : ℕ) : ℝ) / (k : ℝ))

variable {r k D : ℕ} {x : Fin r → ℕ} {v : Fin r → ℝ}

theorem bin_nonneg (k p : ℕ) : 0 ≤ bin k p :=
  le_min (by norm_num) (by positivity)

theorem bin_le (k p : ℕ) : bin k p ≤ 9/100 := min_le_left _ _

theorem bin_mono (k : ℕ) : Monotone (bin k) := by
  intro p q hp
  unfold bin
  exact min_le_min le_rfl (div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hp)) (by positivity))

theorem bin_covers {p : ℕ} (hk : 0 < k)
    (hp : (p:ℝ) ≤ (2^k : ℝ) ^ (9/100 : ℝ)) :
    (p:ℝ) ≤ (2^k : ℝ) ^ bin k p := by
  unfold bin
  rcases min_choice (9/100 : ℝ) (((Nat.log 2 p + 1 : ℕ) : ℝ) / k) with h | h
  · rwa [h]
  rw [h,← Real.rpow_natCast_mul (by norm_num),mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),
    Real.rpow_natCast]
  exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < (2:ℕ)) p).le

theorem bin_log {p : ℕ} (hk : 0 < k) (hp : 0 < p) :
    bin k p * Real.log (2^k : ℝ) ≤ Real.log (p:ℝ) + Real.log 2 := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hs := Real.log_le_log (by positivity : (0:ℝ) < 2 ^ Nat.log 2 p)
    (by exact_mod_cast Nat.pow_log_le_self 2 hp.ne' : (2:ℝ)^Nat.log 2 p ≤ p)
  rw [Real.log_pow] at hs ⊢
  have h := mul_le_mul_of_nonneg_right
    (min_le_right (9/100 : ℝ) (((Nat.log 2 p + 1 : ℕ) : ℝ) / (k:ℝ)))
    (by positivity : (0:ℝ) ≤ k)
  rw [div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),Nat.cast_add,Nat.cast_one] at h
  rw [← mul_assoc,bin,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right h h2.le).trans ?_
  linarith

theorem prefix_log_bound {δ : ℝ} (hk : (r+2)*100000 ≤ k) (hp : ∀ j, 0 < x j)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^δ)
    (I : Finset (Fin r)) (j : Fin r) (he : (∏ i ∈ I, x i) * x j ^ 2 < D) :
    (∑ i ∈ I, bin k (x i)) + 2 * bin k (x j) ≤ δ + 1/100000 := by
  have hk0 : 0 < k := by omega
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL : 0 < Real.log (2^k : ℝ) := by rw [Real.log_pow]; positivity
  have hc : I.card ≤ r := (card_le_univ I).trans_eq (Fintype.card_fin r)
  have hδ : ((I.card:ℝ)+2) * Real.log 2 ≤ (1/100000:ℝ) * Real.log (2^k:ℝ) := by
    have h₀ := (Nat.mul_le_mul_right 100000 (Nat.add_le_add_right hc 2)).trans hk
    have h' : ((I.card:ℝ)+2)*100000 ≤ (k:ℝ) := by exact_mod_cast h₀
    rw [Real.log_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) h2.le
  have hprod : 0 < (∏ i∈I,x i)*x j^2 :=
    Nat.mul_pos (prod_pos (fun i _ => hp i)) (pow_pos (hp j) 2)
  have h := Real.log_le_log (by exact_mod_cast hprod :
      (0 : ℝ) < (((∏ i∈I,x i)*x j^2:ℕ):ℝ)) ((Nat.cast_le.mpr he.le).trans hD)
  rw [Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,
    Real.log_mul (by exact_mod_cast (prod_pos fun i (_ : i ∈ I) => hp i).ne')
      (by have := hp j; positivity),
    Real.log_prod (fun i _ => by exact_mod_cast (hp i).ne'),Real.log_pow,Real.log_rpow
      (by positivity)] at h
  have hh := sum_le_sum (fun i (_ : i ∈ I) => bin_log hk0 (hp i))
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ hL
  push_cast at h
  linarith only [h,hh,hδ,bin_log hk0 (hp j)]

theorem prefix_log (hk : (r+2)*100000 ≤ k) (hp : ∀ j, 0 < x j)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^(54632/100000:ℝ))
    (I : Finset (Fin r)) (j : Fin r) (he : (∏ i ∈ I, x i) * x j ^ 2 < D) :
    (∑ i ∈ I, bin k (x i)) + 2 * bin k (x j) ≤ 54633/100000 := by
  linarith [prefix_log_bound hk hp hD I j he]

theorem mk_profile (hpos : ∀ i : ℕ, 0 ≤ term v (List.finRange r) i)
    (hcap : ∀ i : ℕ, term v (List.finRange r) i ≤ 9/100)
    (hm : Antitone (term v (List.finRange r)))
    (hc : ∀ i : ℕ, i < r → Odd i →
      acc v (List.finRange r) i + 3 * term v (List.finRange r) i ≤ 54633/100000) :
    Profile v (List.finRange r) := by
  have hs (i : ℕ) :
      acc v (List.finRange r) i + 2 * term v (List.finRange r) i ≤ 54633/100000 := by
    induction i with
    | zero => rw [acc_zero]; linarith [hcap 0]
    | succ i ih =>
      by_cases h : i+1 < r
      · by_cases he : Odd (i+1)
        · linarith [hc _ h he,hpos (i+1)]
        have ho : Odd i := by rw [Nat.odd_add_one] at he; exact of_not_not he
        rw [acc_succ]
        linarith [hc i (by omega) ho,hm (Nat.le_succ i)]
      rw [term_out (le_of_not_gt h),acc_succ]
      linarith [hpos i]
  refine ⟨hpos,hcap,hm,hs,?_⟩
  intro i ho
  by_cases h : i < r
  · exact hc i h ho
  have hh := hs i
  rw [term_out (le_of_not_gt h)] at hh ⊢
  linarith

theorem bin_profile (hk : (r+2)*100000 ≤ k) (hp : ∀ j, 0 < x j)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^(54632/100000:ℝ)) (h : tupleRosserCut D false x) :
    Profile (fun j => bin k (x j)) (List.finRange r) := by
  have hpos (i : ℕ) : 0 ≤ term (fun j => bin k (x j)) (List.finRange r) i := by
    by_cases hi : i < r
    · rw [term_fin hi]; exact bin_nonneg _ _
    rw [term_out (le_of_not_gt hi)]
  apply mk_profile hpos
  · intro i
    by_cases hi : i < r
    · rw [term_fin hi]; exact bin_le _ _
    rw [term_out (le_of_not_gt hi)]; norm_num
  · intro i j hij
    by_cases hj : j < r
    · rw [term_fin hj,term_fin (hij.trans_lt hj)]
      exact bin_mono _ (h.1.antitone hij)
    rw [term_out (le_of_not_gt hj)]
    exact hpos i
  · intro i hi ho
    let j : Fin r := ⟨i,hi⟩
    have hj := h.2.2 j (by simpa [j,Nat.even_add_one])
    have he : Iic j = initial r (i+1) := by
      ext t
      rw [mem_Iic,mem_initial]
      exact (Nat.lt_succ_iff (m := t.val) (n := i)).symm
    rw [he] at hj
    have h₀ := prefix_log hk hp hD _ _ hj
    rw [← acc_fin (show i+1 ≤ r by omega),acc_succ,term_fin hi] at h₀
    rw [term_fin hi]
    change acc _ _ _ + 3 * bin k (x j) ≤ _
    linarith

end WangS1.Split

end
end

section

/-! Transfer between cutoffs on prime sets and the abstract inequalities in
a fixed ordered prime box. All the cutoffs are constant on such a box. -/

noncomputable section
namespace WangS1.Split

open Finset WangSieve
variable {r k : ℕ} {x : Fin r → ℕ}

theorem no_bad_top (hx : StrictAnti x) (hn : ¬Covered (bad k) (univ.image x))
    {i : ℕ} (hi : i < r) {a : Fin 4} (ha : bad k a (topSet x (i+1))) : False := by
  rw [top_eq_filter hx hi] at ha
  exact hn ⟨x ⟨i,hi⟩,mem_image.mpr ⟨_,mem_univ _,rfl⟩,a,ha⟩

theorem clear_of_uncovered (hx : StrictAnti x)
    (hp : ∀ j, (x j : ℝ) ≤ (2 ^ k : ℝ) ^ (9/100 : ℝ))
    (h : Profile (fun j => bin k (x j)) (List.finRange r)) (hn : ¬ Covered (bad k) (univ.image x)) : Clear (fun j => bin k (x j)) (List.finRange r) := by
  have all (i : ℕ) (p : ℕ) (hm : p ∈ topSet x i) :
      (p : ℝ) ≤ (2 ^ k : ℝ) ^ (9/100 : ℝ) := by
    obtain ⟨j,_,rfl⟩ := mem_top.mp hm
    exact hp _
  have enough (i : ℕ) (he : 0 < term (fun j => bin k (x j)) (List.finRange r) i) : i < r := by
    simpa using Profile.length_of_pos he
  constructor
  · intro h₁ h₂
    have h6 := enough 6 (by linarith)
    refine no_bad_top hx hn h6 (a := 0)
      ⟨top_card hx h6,all _,top_evenCut (i := 5) hx h6 (by decide) h,?_⟩
    change largeSeven k (topSet x 7)
    unfold largeSeven
    rw [top_sum hx h6]
    refine (forall_top (k := k) (x := x) (P := fun y =>
      5815/100000 ≤ y ∧ 9994/10000 ≤ 2 * acc (fun j => bin k (x j)) (List.finRange r) 7 + y) h6).mpr ?_
    intro i hi
    have hi' := h.mono (show i ≤ 6 by omega)
    exact ⟨by linarith,by linarith⟩
  · intro h₁
    have h6 : 6 < r := by
      apply enough
      rcases h₁ 6 (by decide) with ⟨e,_⟩ | ⟨e,_⟩ <;> linarith
    refine no_bad_top hx hn h6 (a := 1)
      ⟨top_card hx h6,all _,top_evenCut (i := 5) hx h6 (by decide) h,?_⟩
    change leftSeven k (topSet x 7)
    exact (forall_top h6).mpr h₁
  · intro h₁ h₂ h₃ h₄ h₅ h₆
    have h8 := enough 8 (by linarith)
    have h7 : 7 < r := by omega
    refine no_bad_top hx hn h8 (a := 2)
      ⟨top_card hx h8,all _,top_evenCut (i := 7) hx h8 (by decide) h,?_⟩
    change rightNine k (topSet x 9)
    refine ⟨_,_,top_pair (i := 7) hx h8,?_⟩
    rw [top_erase hx h8,top_erase hx h7,top_sum hx h8.le]
    rw [term_fin h7] at h₃ h₄
    rw [term_fin h8] at h₅ h₆
    rw [term_fin h7] at h₆
    exact ⟨h₁,(forall_top h7.le).mpr h₂,h₃,h₄,h₅,h₆⟩
  · intro h₁
    have h10 : 10 < r := by
      apply enough
      rcases h₁ 10 (by decide) with ⟨e,_⟩ | ⟨e,_⟩ <;> linarith
    refine no_bad_top hx hn h10 (a := 3)
      ⟨top_card hx h10,all _,top_evenCut (i := 9) hx h10 (by decide) h,?_⟩
    change rightEleven k (topSet x 11)
    exact (forall_top h10).mpr h₁

theorem uncovered_of_clear (hx : StrictAnti x) (h : Clear (fun j => bin k (x j)) (List.finRange r)) :
    ¬Covered (bad k) (univ.image x) := by
  rintro ⟨p,hp,a,ha⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  rw [← top_eq_filter hx j.isLt] at ha
  obtain ⟨hc,_,_,he⟩ := ha
  rw [top_card hx j.isLt] at hc
  have aux (n : ℕ) (h' : j.val+1 = n) : n ≤ r := h' ▸ j.isLt
  fin_cases a
  · change j.val+1 = 7 at hc
    have h7 := aux 7 hc
    rw [hc] at he
    change largeSeven k (topSet x 7) at he
    have hr := he _ (top_min hx (show 6 < r by omega)).1
    rw [top_sum hx h7] at hr
    apply h.big <;> rw [term_fin (show 6 < r by omega)]
    · exact hr.1
    · exact hr.2
  · change j.val+1 = 7 at hc
    rw [hc] at he
    change leftSeven k (topSet x 7) at he
    exact h.west ((forall_top (aux 7 hc)).mp he)
  · change j.val+1 = 9 at hc
    have h8 : 8 < r := aux 9 hc
    have h7 : 7 < r := by omega
    rw [hc] at he
    change rightNine k (topSet x 9) at he
    obtain ⟨p,q,hpq,hrest⟩ := he
    obtain ⟨rfl,rfl⟩ := finalPair_unique (top_pair (i := 7) hx h8) hpq
    rw [top_erase hx h8,top_erase hx h7,top_sum hx h8.le] at hrest
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hrest
    refine h.east h₁ ((forall_top h7.le).mp h₂) ?_ ?_ ?_ ?_
    · rwa [term_fin h7]
    · rwa [term_fin h7]
    · rwa [term_fin h8]
    · rwa [term_fin h8,term_fin h7]
  · change j.val+1 = 11 at hc
    rw [hc] at he
    change rightEleven k (topSet x 11) at he
    exact h.tail ((forall_top (aux 11 hc)).mp he)

end WangS1.Split

end
end

section

/-! Filter entire dyadic boxes before Fourier expansion. No Fourier
penalty is required to detect a deleted initial segment. -/

noncomputable section
namespace WangS1.Split
open Finset WangSieve Dyadic2k.RI
open scoped Classical

variable {r k D R : ℕ} {P : Finset ℕ} {x j : Fin r → ℕ} {ν η : ℝ}

structure Frame (k Pₗ : ℕ) (P : Finset ℕ) : Prop where
  level₂ : 2 ≤ Pₗ
  cost : (Pₗ : ℝ) ≤ (2^k:ℝ)^(54632/100000 : ℝ)
  level_cap : Pₗ ≤ 2^k
  prime : ∀ p ∈ P, p.Prime
  cap : ∀ p ∈ P, (p : ℝ) ≤ (2^k : ℝ)^(9/100 : ℝ)
  cap' : ∀ p ∈ P, p ≤ 2^k

def boxes (k D r : ℕ) (P : Finset ℕ) :=
  (boxProfiles P (2^k) r D false).filter fun j =>
    Clear (fun i => tagWeight k (j i)) (List.finRange r)

def selected (k D r : ℕ) (P : Finset ℕ) (d : ℕ) :=
  ∑ j ∈ boxes k D r P, rosserBoxCount P j D false d

theorem weight_eq (hx : x ∈ Fintype.piFinset (fun i => primeBin P (j i))) :
    (fun i => bin k (x i)) = (fun i => tagWeight k (j i)) := by
  funext i
  have hh := (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).2
  rw [bin,tagWeight,hh]

theorem frame_profile (f : Frame k D P) (hk : (r+2)*100000 ≤ k)
    (hx : x ∈ Fintype.piFinset (fun i => primeBin P (j i))) (ht : tupleRosserCut D false x) :
    Profile (fun i => tagWeight k (j i)) (List.finRange r) := by
  rw [← weight_eq hx]
  exact bin_profile hk (fun i =>
    (f.prime _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1).pos) f.cost ht

theorem pack_box (f : Frame k D P) (hk : (r+2)*100000 ≤ k)
    (hj : j ∈ boxes k D r P) (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) :
    Packed (fun i => tagWeight k (j i)) ν (List.finRange r) := by
  obtain ⟨hbox,hclear⟩ := mem_filter.mp hj
  obtain ⟨x,hx,ht⟩ := (mem_filter.mp hbox).2
  exact pack (frame_profile f hk hx ht) hclear hν hν'

theorem clear_iff (f : Frame k D P) (hk : (r+2)*100000 ≤ k)
    {d : ℕ} (hne : rosserBoxCount P j D false d ≠ 0) :
    Clear (fun i => tagWeight k (j i)) (List.finRange r) ↔
      ¬Covered (bad k) d.primeFactors := by
  unfold rosserBoxCount at hne
  obtain ⟨x,hx,hn⟩ := exists_ne_zero_of_sum_ne_zero hne
  have ht : tupleRosserCut D false x ∧ (∏ i,x i) = d := by
    by_contra h
    exact hn (ite_eq_right h)
  have hm (i : Fin r) : x i ∈ P := (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  have hs := (tuple_primes_facts ht.1.1 (fun i => f.prime _ (hm i))).1
  rw [ht.2] at hs
  rw [hs,tuplePrimes,← weight_eq hx]
  exact ⟨uncovered_of_clear ht.1.1,clear_of_uncovered ht.1.1 (fun i => f.cap _ (hm i))
    (bin_profile hk (fun i => (f.prime _ (hm i)).pos) f.cost ht.1)⟩

theorem selected_eq (f : Frame k D P) (hk : (r+2)*100000 ≤ k) (d : ℕ) :
    selected k D r P d = if Covered (bad k) d.primeFactors then 0
      else rosserDegreeCount P r D false d := by
  rw [selected,boxes,sum_filter,rosserDegreeCount,rosser_group_by_bins P (2^k) r D d false f.cap']
  by_cases hc : Covered (bad k) d.primeFactors
  · rw [ite_eq_left hc]
    apply sum_eq_zero
    intro j _
    by_cases he : rosserBoxCount P j D false d = 0
    · simp [he]
    exact ite_eq_right (fun h => (clear_iff f hk he).mp h hc)
  rw [ite_eq_right hc]
  apply sum_congr rfl
  intro j _
  by_cases he : rosserBoxCount P j D false d = 0
  · simp [he]
  exact ite_eq_left ((clear_iff f hk he).mpr hc)

theorem rank_expansion (f : Frame k D P) (hk : (R+2)*100000 ≤ k)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k : ℕ) : ℝ)^η ≤ p) (d : ℕ) :
    goodLower (bad k) P D d =
      ∑ r : Fin (R+1), (-1:ℝ) ^ r.val * (selected k D r.val P d).re := by
  have he (r : Fin (R+1)) : (r.val+2)*100000 ≤ k :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (show r.val ≤ R by omega) _)).trans hk
  rw [goodLower_apply]
  simp_rw [fun r => selected_eq f (he r) d]
  by_cases hc : Covered (bad k) d.primeFactors
  · simp [hc]
  simp only [ite_eq_right hc]
  simp_rw [← rosser_degree_eq_count P D _ d false f.prime]
  change mainRosser P D false d = _
  by_cases hd : rosserPermitted P D false d
  · obtain ⟨x,hx,ht,_⟩ := permitted_tuple_exists f.prime hd rfl
    have hr := (rosser_tuple_rank_le hη (f.level₂.trans f.level_cap)
      f.level_cap (fun i => hp _ (hx i)) ht).trans hR
    let i : Fin (R+1) := ⟨d.primeFactors.card,by omega⟩
    rw [sum_eq_single i]
    · exact (ite_eq_left (show d.primeFactors.card = i.val from rfl)).symm
    · intro j _ hj
      exact ite_eq_right (fun h => hj (Fin.ext h.symm))
    exact fun h => False.elim (h (mem_univ i))
  simp [rosser_signed_indicator,hd]

end WangS1.Split

end
end
