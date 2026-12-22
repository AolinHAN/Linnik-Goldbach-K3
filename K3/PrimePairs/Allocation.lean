import K3.PrimePairs.VectorSieve

/-! # An exact separation of the two Rosser factors -/

/-! Read two descending lists backwards through the allocation.
The next factor must occur on the side with the larger unused
capacity, with ties going to the first side. -/
noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors


abbrev Bag := Finset ℕ

def top (s : Bag) := s.sup id
def rest (s : Bag) := s.erase (top s)
def divide (x : ℝ) (s : Bag) := x / (max 1 (top s):ℕ)

def accepts : ℕ → Bool → ℝ → ℝ → ℝ → Bag → Bag → Prop
  | 0, _, _, _, _, s, t => s = ∅ ∧ t = ∅
  | k+1, i, D, A, B, s, t =>
    (s = ∅ ∧ t = ∅) ∨
    (B ≤ A ∧ top t < top s ∧ incoming i D (top s) ∧
      accepts k (!i) (divide D s) (divide A s) B (rest s) t) ∨
    (A < B ∧ top s < top t ∧ incoming i D (top t) ∧
      accepts k (!i) (divide D t) A (divide B t) s (rest t))

variable {s t d : Bag} {p k : ℕ} {A B D : ℝ} {i : Bool}

theorem at_top (h : top t < top s) : top s ∈ s := by
  have hne : s.Nonempty := by
    by_contra! he
    rw [he,show top ∅ = 0 from rfl] at h
    exact Nat.not_lt_zero _ h
  obtain ⟨p,hp,he⟩ := exists_mem_eq_sup s hne id
  rw [top,he];exact hp

theorem below_top {q : ℕ} (hq : q ∈ s) : q ≤ top s := le_sup (f:=id) hq

theorem next_lt (q : ℕ) (hq : q ∈ rest s) : q < top s :=
  lt_of_le_of_ne (below_top (mem_erase.mp hq).2) (mem_erase.mp hq).1

theorem top_lt (hp : 0 < p) (h : ∀ q ∈ s, q < p) : top s < p := by
  apply Nat.lt_of_le_of_lt _ (show p-1 < p by omega)
  exact Finset.sup_le (f:=id) fun q hq => Nat.le_sub_one_of_lt (h _ hq)

theorem pop (h : top t < top s) : insert (top s) (rest s) = s :=
  insert_erase (at_top h)

theorem pop_lt (h : top t < top s) : ∀ q ∈ rest s ∪ t, q < top s := by
  intro q hq
  rcases mem_union.mp hq with hs|ht
  · exact next_lt q hs
  · exact lt_of_le_of_lt (below_top ht) h

theorem div_eq (x : ℝ) (hp : 0 < top s) : divide x s = x / top s := by
  rw [divide,max_eq_right hp]

theorem insert_top (hp : 0 < p) (h : ∀ q ∈ s, q < p) :
    top (insert p s) = p ∧ rest (insert p s) = s := by
  have he : top (insert p s) = p := by
    rw [top,sup_insert]
    exact max_eq_left (top_lt hp h).le
  exact ⟨he,by rw [rest,he,erase_insert (above_not_mem h)]⟩

theorem bag_pos (h : top t < top s) : 0 < top s := Nat.zero_le _ |>.trans_lt h

end K3.Pair.Factors
end

/-! The rule is deterministic. It recovers precisely one copy of
the Rosser weight, even in the presence of equal capacities. -/
noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors

variable {s t u v d : Bag} {p k : ℕ} {A B D : ℝ} {i : Bool}


theorem largest (h : top t < top s) :
    top (s ∪ t) = top s ∧ rest (s ∪ t) = rest s ∪ t := by
  have he := insert_top (bag_pos h) (pop_lt h)
  rwa [← insert_union,pop h] at he

theorem accepts.valid (h : accepts k i D A B s t) :
    Disjoint s t ∧ allowedSet i D (s ∪ t) := by
  induction k generalizing i D A B s t with
  | zero =>
    rw [accepts] at h
    simp [h.1,h.2,allowedSet]
  | succ k ih =>
    rw [accepts] at h
    rcases h with ⟨rfl,rfl⟩|⟨_,hl,hs,h⟩|⟨_,hl,ht,h⟩
    · simp [allowedSet]
    · obtain ⟨hd,he⟩ := ih h
      rw [div_eq _ (bag_pos hl)] at he
      have hx := (allowed_insert _ _ (bag_pos hl) (pop_lt hl)).mpr ⟨hs,he⟩
      rw [← insert_union,pop hl] at hx
      have hy := disjoint_insert_left.mpr
        (And.intro (fun h => hl.not_ge (below_top h)) hd)
      rw [pop hl] at hy
      exact ⟨hy,hx⟩
    · obtain ⟨hd,he⟩ := ih h
      rw [div_eq _ (bag_pos hl),union_comm] at he
      have hx := (allowed_insert _ _ (bag_pos hl) (pop_lt hl)).mpr ⟨ht,he⟩
      rw [← insert_union,pop hl,union_comm] at hx
      have hy := disjoint_insert_left.mpr
        (And.intro (fun h => hl.not_ge (below_top h)) hd.symm)
      rw [pop hl] at hy
      exact ⟨hy.symm,hx⟩

theorem accepts.unique (h : accepts k i D A B s t) (g : accepts k i D A B u v)
    (he : s ∪ t = u ∪ v) : s=u ∧ t=v := by
  induction k generalizing i D A B s t u v with
  | zero =>
    rw [accepts] at h g
    exact ⟨h.1.trans g.1.symm,h.2.trans g.2.symm⟩
  | succ k ih =>
    rw [accepts] at h g
    rcases h with ⟨rfl,rfl⟩|h
    · symm at he
      simp at he
      exact ⟨he.1.symm,he.2.symm⟩
    rcases g with ⟨rfl,rfl⟩|g
    · simpa using he
    rcases h with h|h <;> rcases g with g|g
    · obtain ⟨_,hh,_,h⟩ := h
      obtain ⟨_,hg,_,g⟩ := g
      have eq := (largest hh).1.symm.trans ((congrArg top he).trans (largest hg).1)
      have eq' := (largest hh).2.symm.trans ((congrArg rest he).trans (largest hg).2)
      simp only [divide,eq] at h
      unfold divide at g
      obtain ⟨hx,hy⟩ := ih h g eq'
      exact ⟨(pop hh).symm.trans (by rw [hx,eq,pop hg]),hy⟩
    · exact False.elim (g.1.not_ge h.1)
    · exact False.elim (h.1.not_ge g.1)
    · obtain ⟨_,hh,_,h⟩ := h
      obtain ⟨_,hg,_,g⟩ := g
      rw [union_comm s,union_comm u] at he
      have eq := (largest hh).1.symm.trans ((congrArg top he).trans (largest hg).1)
      have eq' := (largest hh).2.symm.trans ((congrArg rest he).trans (largest hg).2)
      rw [union_comm (rest t),union_comm (rest v)] at eq'
      simp only [divide,eq] at h
      unfold divide at g
      obtain ⟨hx,hy⟩ := ih h g eq'
      exact ⟨hx,(pop hh).symm.trans (by rw [hy,eq,pop hg])⟩

end K3.Pair.Factors
end

/-! The prefix square bound guarantees room at every step. -/
noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors

variable {s t u v d : Bag} {p k : ℕ} {A B D : ℝ} {i : Bool}


theorem on_left (hA : B ≤ A) (hp : 0 < p) (h : ∀ q ∈ s ∪ t, q < p)
    (hi : incoming i D p) (ha : accepts k (!i) (D/p) (A/p) B s t) :
    accepts (k+1) i D A B (insert p s) t := by
  have he := insert_top hp (s:=s) (fun _ hq => h _ (mem_union_left _ hq))
  rw [accepts]
  refine Or.inr (Or.inl ⟨hA,?_,?_,?_⟩)
  · rw [he.1]
    exact top_lt hp (fun _ hq => h _ (mem_union_right _ hq))
  · rwa [he.1]
  · rwa [divide,divide,he.1,he.2,max_eq_right hp]

theorem on_right (hA : A < B) (hp : 0 < p) (h : ∀ q ∈ s ∪ t, q < p)
    (hi : incoming i D p) (ha : accepts k (!i) (D/p) A (B/p) s t) :
    accepts (k+1) i D A B s (insert p t) := by
  have he := insert_top hp (s:=t) (fun _ hq => h _ (mem_union_right _ hq))
  rw [accepts]
  refine Or.inr (Or.inr ⟨hA,?_,?_,?_⟩)
  · rw [he.1]
    exact top_lt hp (fun _ hq => h _ (mem_union_left _ hq))
  · rwa [he.1]
  · rwa [divide,divide,he.1,he.2,max_eq_right hp]

theorem route (hk : d.card ≤ k) (hd : ∀ p ∈ d, 0 < p)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hD : D ≤ A*B)
    (hm : fits d Nat.cast D) (hs : allowedSet i D d) :
    ∃ s t, s ∪ t = d ∧ (modulus s:ℝ) ≤ A ∧ (modulus t:ℝ) ≤ B ∧ accepts k i D A B s t := by
  induction d using Finset.induction_on_max generalizing k i A B D with
  | empty =>
    refine ⟨∅,∅,by simp,by simpa [modulus] using hA,by simpa [modulus] using hB,?_⟩
    cases k <;> simp [accepts]
  | insert p d ht ih =>
    rw [card_insert_of_notMem (above_not_mem ht)] at hk
    obtain _|k := k
    · omega
    have hp := hd p (mem_insert_self _ _)
    have hp' : 0 < (p:ℝ) := by positivity
    have hv := fits_tail ht hp' hm
    have hh := (allowed_insert i D hp ht).mp hs
    have hu : (p:ℝ)^2 ≤ A*B := by
      have he := hm p (mem_insert_self _ _)
      rw [higher_top ht,batch,prod_empty,one_mul] at he
      exact he.trans hD
    have h0 : ∀ q ∈ d, 0 < q := fun _ hq => hd _ (mem_insert_of_mem hq)
    rcases le_or_gt B A with hb|hb
    · have h1 : 1 ≤ A/p := (one_le_div hp').mpr
        ((large_slot (zero_le_one.trans hA) (zero_le_one.trans hB) hu).elim id (·.trans hb))
      have h2 : D/p ≤ A/p * B := by
        rw [div_mul_eq_mul_div];exact div_le_div_of_nonneg_right hD hp'.le
      obtain ⟨s,t,rfl,hs',ht',ha⟩ := ih (by omega : d.card ≤ k) h0 h1 hB h2 hv hh.2
      refine ⟨insert p s,t,by rw [insert_union],?_,ht',on_left hb hp ht hh.1 ha⟩
      rw [modulus,prod_insert (above_not_mem (fun _ hq => ht _ (mem_union_left _ hq))),Nat.cast_mul]
      exact (le_div_iff₀' hp').mp hs'
    · have h1 : 1 ≤ B/p := (one_le_div hp').mpr
        ((large_slot (zero_le_one.trans hA) (zero_le_one.trans hB) hu).elim (·.trans hb.le) id)
      have h2 : D/p ≤ A * (B/p) := by
        rw [← mul_div_assoc];exact div_le_div_of_nonneg_right hD hp'.le
      obtain ⟨s,t,rfl,hs',ht',ha⟩ := ih (by omega : d.card ≤ k) h0 hA h1 h2 hv hh.2
      refine ⟨s,insert p t,by rw [union_insert],hs',?_,on_right hb hp ht hh.1 ha⟩
      rw [modulus,prod_insert (above_not_mem (fun _ hq => ht _ (mem_union_right _ hq))),Nat.cast_mul]
      exact (le_div_iff₀' hp').mp ht'

end K3.Pair.Factors
end

/-! Rank real endpoints on the finite set of values of the
second factor. Strict and weak comparisons then use the same
binary decomposition. There is no rounding of logarithms. -/
noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors


def Mask (N : ℕ) (f : ℕ → ℕ → Prop) (C : ℝ) : Prop :=
  ∃ w, SeparableWeight w C ∧ ∀ a ≤ N, ∀ b ≤ N, w a b = if f a b then 1 else 0

def price (N : ℕ) : ℝ := depth N + 1
def count (N : ℕ) (g : ℕ → ℝ) (v : ℝ → Prop) :=
  ((range (N+1)).filter (fun j => v (g j))).card

variable {N : ℕ} {P Q : ℕ → ℕ → Prop} {C D : ℝ}

theorem count_lt (N : ℕ) (g : ℕ → ℝ) (v : ℝ → Prop) :
    count N g v < 2^depth N :=
  (card_filter_le _ _).trans_lt ((card_range _).trans_lt (depth_lt N))

theorem rank_criterion {b : ℕ} (hb : b ≤ N) (g : ℕ → ℝ) (v : ℝ → Prop)
    (hv : ∀ x y, x ≤ y → v y → v x) :
    count N g (· ≤ g b) ≤ count N g v ↔ v (g b) := by
  refine ⟨fun h => ?_,fun h => card_le_card (fun j hj => ?_)⟩
  · by_contra hn
    apply h.not_gt
    apply card_lt_card
    constructor
    · intro j hj
      obtain ⟨hj,hg⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj,le_of_not_ge (fun ht => hn (hv _ _ ht hg))⟩
    · intro ht
      have h1 := ht (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb),le_refl (g b)⟩)
      exact hn (mem_filter.mp h1).2
  · exact mem_filter.mpr ⟨(mem_filter.mp hj).1,hv _ _ (mem_filter.mp hj).2 h⟩

theorem ordered (N : ℕ) (v : ℕ → ℝ → Prop) (g : ℕ → ℝ)
    (hv : ∀ i x y, x ≤ y → v i y → v i x) :
    Mask N (fun i j => v i (g j)) (price N) := by
  refine ⟨_,sep_ge (a:=fun i => count N g (v i)) (b:=fun j => count N g (· ≤ g j))
    (depth N) (fun _ => count_lt _ _ _) (fun _ => count_lt _ _ _),?_⟩
  intro i _ j hj
  simp only [geWeight,rank_criterion hj g (v i) (hv i)]

theorem weak (N : ℕ) (f g : ℕ → ℝ) :
    Mask N (fun i j => g j ≤ f i) (price N) :=
  ordered N (fun i x => x ≤ f i) g (fun _ _ _ h => h.trans)

theorem strict (N : ℕ) (f g : ℕ → ℝ) :
    Mask N (fun i j => g j < f i) (price N) :=
  ordered N (fun i x => x < f i) g (fun _ _ _ h => h.trans_lt)

theorem reverse (N : ℕ) (f g : ℕ → ℝ) :
    Mask N (fun i j => f i < g j) (price N) := by
  simpa only [neg_lt_neg_iff] using strict N (fun i => -f i) (fun j => -g j)

theorem Mask.change (h : Mask N P C) (he : ∀ i j, P i j ↔ Q i j) : Mask N Q C :=
  (show P=Q from funext fun i => funext fun j => propext (he i j)) ▸ h

theorem Mask.and (h : Mask N P C) (h' : Mask N Q D) :
    Mask N (fun i j => P i j ∧ Q i j) (C*D) := by
  obtain ⟨w,hw,he⟩ := h
  obtain ⟨v,hv,hf⟩ := h'
  refine ⟨_,hw.mul hv,fun i hi j hj => ?_⟩
  rw [he i hi j hj,hf i hi j hj]
  split_ifs <;> simp_all

theorem Mask.union (h : Mask N P C) (h' : Mask N Q D) (hn : ∀ i j, P i j → ¬Q i j) :
    Mask N (fun i j => P i j ∨ Q i j) (C+D) := by
  obtain ⟨w,hw,he⟩ := h
  obtain ⟨v,hv,hf⟩ := h'
  refine ⟨_,hw.add hv,fun i hi j hj => ?_⟩
  rw [Pi.add_apply,Pi.add_apply,he i hi j hj,hf i hi j hj]
  specialize hn i j
  split_ifs <;> simp <;> tauto

end K3.Pair.Factors
end

/-! Each step costs three comparisons. A branch is read in
opposite directions on the two sides, so the bound is uniform
in the capacities and in the level. -/
noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors


def toll (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => 1+2*(price N*(price N*(price N*toll N k)))

theorem top_test (N : ℕ) (s t : ℕ → Bag) :
    Mask N (fun a b => top (t b) < top (s a)) (price N) :=
  (strict N (fun a => top (s a)) (fun b => top (t b))).change
    fun _ _ => Nat.cast_lt

theorem top_rev (N : ℕ) (s t : ℕ → Bag) :
    Mask N (fun a b => top (s a) < top (t b)) (price N) :=
  (reverse N (fun a => top (s a)) (fun b => top (t b))).change
    fun _ _ => Nat.cast_lt

theorem admissionL (N : ℕ) (s : ℕ → Bag) (i : Bool) (D E : ℕ → ℝ) (hd : ∀ a, 0 < D a) :
    Mask N (fun a b => incoming i (D a * E b) (top (s a))) (price N) := by
  cases i
  · exact (weak N (fun _ => 0) (fun _ => 0)).change (fun _ _ => by simp [incoming])
  · apply (reverse N (fun a => (top (s a):ℝ)^3/D a) E).change
    intro a b
    simp only [incoming,Bool.true_eq_false,false_or,div_lt_iff₀' (hd a)]

theorem admissionR (N : ℕ) (t : ℕ → Bag) (i : Bool) (D E : ℕ → ℝ) (he : ∀ b, 0 < E b) :
    Mask N (fun a b => incoming i (D a * E b) (top (t b))) (price N) := by
  cases i
  · exact (weak N (fun _ => 0) (fun _ => 0)).change (fun _ _ => by simp [incoming])
  · apply (strict N D (fun b => (top (t b):ℝ)^3/E b)).change
    intro a b
    simp only [incoming,Bool.true_eq_false,false_or,div_lt_iff₀ (he b)]

theorem empty_test (N : ℕ) (s t : ℕ → Bag) :
    Mask N (fun a b => s a = ∅ ∧ t b = ∅) 1 := by
  refine ⟨_,SeparableWeight.rank
    (fun a => if s a = ∅ then 1 else 0) (fun b => if t b = ∅ then 1 else 0)
    (fun _ => by split <;> simp) (fun _ => by split <;> simp),?_⟩
  intro a _ b _
  split_ifs <;> simp_all

theorem divide_pos {x : ℝ} (hx : 0 < x) (s : Bag) : 0 < divide x s := by
  unfold divide
  positivity

theorem separate_route (N k : ℕ) (i : Bool) (s t : ℕ → Bag) (A B D E : ℕ → ℝ)
    (hd : ∀ a, 0 < D a) (he : ∀ b, 0 < E b) :
    Mask N (fun a b => accepts k i (D a*E b) (A a) (B b) (s a) (t b)) (toll N k) := by
  induction k generalizing i s t A B D E with
  | zero => exact empty_test N s t
  | succ k ih =>
    have hl := (weak N A B).and ((top_test N s t).and ((admissionL N s i D E hd).and
      (ih (!i) (fun j => rest (s j)) t (fun j => divide (A j) (s j)) B
        (fun j => divide (D j) (s j)) E (fun j => divide_pos (hd j) _) he)))
    have hr := (reverse N A B).and ((top_rev N s t).and ((admissionR N t i D E he).and
      (ih (!i) s (fun j => rest (t j)) A (fun j => divide (B j) (t j)) D
        (fun j => divide (E j) (t j)) hd (fun j => divide_pos (he j) _))))
    have h := hl.union hr (fun _ _ h g => g.1.not_ge h.1)
    have hn := (empty_test N s t).union h (by
      rintro a b ⟨ha,hb⟩ (⟨_,hl,_⟩|⟨_,hr,_⟩)
      · rw [ha,hb] at hl;exact lt_irrefl _ hl
      · rw [ha,hb] at hr;exact lt_irrefl _ hr)
    rw [toll,two_mul]
    apply hn.change
    intro a b
    simp only [accepts,divide,div_mul_eq_mul_div,← mul_div_assoc]

end K3.Pair.Factors
end

/-! The separated expression, before and after the sum over
the original divisors. -/
noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors


def packs (s : Bag) (A : ℝ) := s.powerset.filter (fun d => (modulus d:ℝ) ≤ A)

variable {s d : Bag} {k N : ℕ} {A B D : ℝ} {i : Bool}

theorem pack_mem : d ∈ packs s A ↔ d ⊆ s ∧ (modulus d:ℝ) ≤ A := by
  rw [packs,mem_filter,mem_powerset]

structure RouteData (k : ℕ) (i : Bool) (D A B : ℝ) (s : Bag) : Prop where
  primes : ∀ p ∈ s, p.Prime
  left : 1 ≤ A
  right : 1 ≤ B
  room : D ≤ A*B
  level : ∀ d ∈ selected i D s, FitsLevel D d
  length : ∀ d ∈ selected i D s, d.card ≤ k

theorem RouteData.exists_pair (h : RouteData k i D A B s) (hd : d ∈ selected i D s) :
    ∃ u ∈ packs s A, ∃ v ∈ packs s B, accepts k i D A B u v ∧ u ∪ v = d := by
  have hm : fits d Nat.cast D := by
    intro p hp
    simpa only [batch,modulus,Nat.cast_prod] using ((h.level d hd).2 p hp).le
  have ht := Triples.selected_subset hd
  obtain ⟨u,v,he,hu,hv,hc⟩ :=
    route (h.length d hd) (fun _ hp => (h.primes _ (ht hp)).pos)
      h.left h.right h.room hm (mem_filter.mp hd).2
  rw [← he] at ht
  exact ⟨u,pack_mem.mpr ⟨subset_union_left.trans ht,hu⟩,
    v,pack_mem.mpr ⟨subset_union_right.trans ht,hv⟩,hc,he⟩

theorem RouteData.routed (h : RouteData k i D A B s) (f : ℕ → ℂ) :
    ∑ d ∈ selected i D s, (sign d:ℂ)*f (modulus d) =
      ∑ u ∈ packs s A, ∑ v ∈ packs s B,
        if accepts k i D A B u v then
          (sign u:ℂ)*(sign v:ℂ)*f (modulus u * modulus v) else 0 := by
  rw [← sum_product',← sum_filter]
  symm
  apply sum_bij (fun e _ => e.1 ∪ e.2)
  · rintro ⟨u,v⟩ he
    obtain ⟨ht,hc⟩ := mem_filter.mp he
    obtain ⟨hu,hv⟩ := mem_product.mp ht
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (pack_mem.mp hu).1 (pack_mem.mp hv).1),
      (accepts.valid hc).2⟩
  · intro a ha b hb he
    exact Prod.ext (accepts.unique (mem_filter.mp ha).2 (mem_filter.mp hb).2 he).1
      (accepts.unique (mem_filter.mp ha).2 (mem_filter.mp hb).2 he).2
  · intro d hd
    obtain ⟨u,hu,v,hv,ha,he⟩ := h.exists_pair hd
    exact ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,ha⟩,he⟩
  · rintro ⟨u,v⟩ he
    have hv := (accepts.valid (mem_filter.mp he).2).1
    simp only [sign,modulus,card_union_of_disjoint hv,pow_add,prod_union hv,Complex.ofReal_mul]

theorem toll_pos (N k : ℕ) : 1 ≤ toll N k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h : 0 ≤ toll N k := zero_le_one.trans ih
    rw [toll];apply le_add_of_nonneg_right
    unfold price;positivity

theorem toll_bound (hn : 0 < N) (hl : 7 ≤ logn N) (k : ℕ) :
    toll N k ≤ logn N^(7*k) := by
  have h1 : 1 ≤ price N := by unfold price;exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h2 : price N ≤ logn N^2 := by
    unfold price
    nlinarith only [hl,depth_bound hn (by linarith)]
  induction k with
  | zero => simp [toll]
  | succ k ih =>
    have h3 : 1 ≤ price N*(price N*(price N*toll N k)) :=
      one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le h1
        (one_le_mul_of_one_le_of_one_le h1 (toll_pos N k)))
    rw [toll]
    calc
      _ ≤ 3*(price N*(price N*(price N*toll N k))) := by linarith only [h3]
      _ ≤ logn N*(logn N^2*(logn N^2*(logn N^2*logn N^(7*k)))) := by
        have h4 : 0 ≤ toll N k := zero_le_one.trans (toll_pos _ _)
        have h5 : 0 ≤ price N := zero_le_one.trans h1
        have h6 : 3 ≤ logn N := by linarith
        gcongr
      _ = _ := by rw [Nat.mul_succ,pow_add];ring

end K3.Pair.Factors
end

noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors


variable {s : Bag} {k N : ℕ} {A B C D : ℝ} {i : Bool}

def bilinear (s : Bag) (A B : ℝ) (f : ℕ → ℂ) (w : MatrixWeight) :=
  ∑ u ∈ packs s A, ∑ v ∈ packs s B,
    w (modulus u) (modulus v) * ((sign u:ℂ)*(sign v:ℂ)*f (modulus u * modulus v))

def Bounded (s : Bag) (A B : ℝ) (f : ℕ → ℂ) (C : ℝ) :=
  ∀ a b : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
    ‖bilinear s A B f (fun u v => a u*b v)‖ ≤ C

theorem cost_estimate {f : ℕ → ℂ} (h : Bounded s A B f C)
    {w : MatrixWeight} (hw : SeparableWeight w D) :
    ‖bilinear s A B f w‖ ≤ D*C := by
  induction hw with
  | zero => simp [bilinear]
  | rank a b ha hb => rw [one_mul];exact h a b ha hb
  | add hf hg ih ih' =>
    rw [add_mul]
    simp only [bilinear,Pi.add_apply,add_mul,sum_add_distrib] at ih ih' ⊢
    exact (norm_add_le _ _).trans (add_le_add ih ih')
  | scale c _ ih =>
    rw [mul_assoc]
    simp only [bilinear,mul_assoc c,← mul_sum] at ih ⊢
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)

theorem decode (h : ∀ p ∈ s, p.Prime) {u : Bag} (hu : u ∈ packs s A) :
    (modulus u).primeFactors = u :=
  Nat.primeFactors_prod fun _ hp => h _ ((pack_mem.mp hu).1 hp)

theorem RouteData.estimate (h : RouteData k i D A B s) (hD : 0 < D)
    (ha : A ≤ N) (hb : B ≤ N) (f : ℕ → ℂ) (hf : Bounded s A B f C) :
    ‖∑ d ∈ selected i D s, (sign d:ℂ)*f (modulus d)‖ ≤ toll N k*C := by
  obtain ⟨w,hw,he⟩ := separate_route N k i Nat.primeFactors Nat.primeFactors
    (fun _ => A) (fun _ => B) (fun _ => D) (fun _ => 1) (fun _ => hD) (fun _ => zero_lt_one)
  have ht : ∑ d ∈ selected i D s, (sign d:ℂ)*f (modulus d) = bilinear s A B f w := by
    rw [h.routed,bilinear]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    rw [he _ (Nat.cast_le.mp ((pack_mem.mp hu).2.trans ha)) _
      (Nat.cast_le.mp ((pack_mem.mp hv).2.trans hb))]
    simp only [decode h.primes hu,decode h.primes hv,mul_one,ite_mul,one_mul,zero_mul]
  rw [ht]
  exact cost_estimate hf hw

end K3.Pair.Factors
end
