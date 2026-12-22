import Mathlib
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Prefixes
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Geometry

section

/-! Greedy partitions of a finite decreasing sequence, including partitions
with a prescribed initial segment in one of the two smaller factors. -/

noncomputable section
namespace WangS1.Split

def mass {α : Type*} (v : α → ℝ) (xs : List α) : ℝ := (xs.map v).sum

variable {α : Type*} {v : α → ℝ} {xs ys zs : List α} {x : α} {A B C : ℝ}

@[simp] theorem mass_nil : mass v [] = 0 := by simp [mass]
@[simp] theorem mass_cons : mass v (x :: xs) = v x + mass v xs := by simp [mass]
@[simp] theorem mass_append : mass v (xs ++ ys) = mass v xs + mass v ys := by simp [mass]

def Room (v : α → ℝ) : ℝ → List α → Prop
  | _, [] => True
  | q, x :: ts => 2 * v x ≤ q ∧ Room v (q - v x) ts

theorem Room.mono (h : Room v A xs) (hAB : A ≤ B) : Room v B xs := by
  induction xs generalizing A B with
  | nil => trivial
  | cons x xs ih =>
    rw [Room] at h ⊢
    exact ⟨h.1.trans hAB,ih h.2 (by linarith)⟩

theorem Room.tail (h : Room v A (xs ++ ys)) : Room v (A - mass v xs) ys := by
  induction xs generalizing A with
  | nil => simpa using h
  | cons x xs ih =>
    rw [List.cons_append, Room] at h
    exact (ih h.2).mono (by rw [mass_cons]; linarith)

theorem Room.pack (h : Room v (A+B) xs) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ∃ l r : List α, xs.Perm (l ++ r) ∧ mass v l ≤ A ∧ mass v r ≤ B := by
  induction xs generalizing A B with
  | nil => exact ⟨[],[],List.Perm.nil,by simpa,by simpa⟩
  | cons x xs ih =>
    rw [Room] at h
    by_cases hx : v x ≤ A
    · obtain ⟨l,r,hp,hl,hr⟩ := ih (A := A - v x) (B := B) (h.2.mono (by linarith))
        (by linarith) hb
      exact ⟨x::l,r,hp.cons _,by rw [mass_cons]; linarith,hr⟩
    obtain ⟨l,r,hp,hl,hr⟩ := ih (A := A) (B := B-v x) (h.2.mono (by linarith)) ha
      (by linarith [h.1])
    exact ⟨l,x::r,(hp.cons _).trans List.perm_middle.symm,hl,by rw [mass_cons]; linarith⟩

theorem small_prefix_aux (h : ∀ x ∈ xs, 0 ≤ v x ∧ v x ≤ A) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ l r : List α, xs = l ++ r ∧ mass v l ≤ B + A ∧
      (B ≤ mass v l ∨ r = []) := by
  induction xs generalizing B with
  | nil => exact ⟨[],[],rfl,by simp; linarith,Or.inr rfl⟩
  | cons x xs ih =>
    obtain ⟨hx,hx'⟩ := h x List.mem_cons_self
    by_cases ht : B ≤ v x
    · exact ⟨[x],xs,rfl,by simp; linarith,Or.inl (by simpa)⟩
    obtain ⟨l,r,he,hl,hr⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      (show 0 ≤ B-v x by linarith)
    exact ⟨x::l,r,by rw [List.cons_append,he],by rw [mass_cons]; linarith,
      hr.imp_left (fun p => by rw [mass_cons]; linarith)⟩

theorem small_prefix (hA : 0 ≤ A) (hB : 2 * A ≤ B)
    (h : ∀ x ∈ xs, 0 ≤ v x ∧ v x ≤ B)
    (hs : xs.Pairwise (fun x y => v y ≤ v x)) :
    ∃ l r : List α, xs = l ++ r ∧ mass v l ≤ B ∧
      (A ≤ mass v l ∨ r = []) := by
  cases xs with
  | nil => exact ⟨[],[],rfl,by simp; linarith,Or.inr rfl⟩
  | cons x xs =>
    obtain ⟨hx,hx'⟩ := h x List.mem_cons_self
    by_cases ht : A ≤ v x
    · exact ⟨[x],xs,rfl,by simpa using hx',Or.inl (by simpa)⟩
    have hh : ∀ y ∈ x::xs, 0 ≤ v y ∧ v y ≤ A := by
      intro y hy
      refine ⟨(h y hy).1,?_⟩
      rcases List.mem_cons.mp hy with rfl | hym
      · exact le_of_not_ge ht
      · exact ((List.pairwise_cons.mp hs).1 y hym).trans (le_of_not_ge ht)
    obtain ⟨l,r,he,hl,hr⟩ := small_prefix_aux hh hA hA
    exact ⟨l,r,he,by linarith,hr⟩

end WangS1.Split

end
end

section

noncomputable section
namespace WangS1.Split

variable {α : Type*} {v : α → ℝ} {xs : List α}

def term (v : α → ℝ) (xs : List α) (i : ℕ) :=
  if h : i < xs.length then v xs[i] else 0

def acc (v : α → ℝ) (xs : List α) (i : ℕ) := mass v (xs.take i)

theorem term_eq {i : ℕ} (hi : i < xs.length) : term v xs i = v xs[i] := by
  simp [term,hi]

theorem term_nil {i : ℕ} (hi : xs.length ≤ i) : term v xs i = 0 := by
  simp [term,not_lt.mpr hi]

theorem acc_succ (i : ℕ) :
    acc v xs (i+1) = acc v xs i + term v xs i := by
  unfold acc
  by_cases hi : i < xs.length
  · rw [List.take_succ_eq_append_getElem hi, mass_append, term_eq hi]
    simp
  simp [term,hi,List.take_of_length_le (le_of_not_gt hi),
    List.take_of_length_le (show xs.length ≤ i+1 by omega)]

@[simp] theorem acc_zero : acc v xs 0 = 0 := by simp [acc]

theorem room_of_prefix {A : ℝ}
    (h : ∀ i : ℕ, acc v xs i + 2 * term v xs i ≤ A) : Room v A xs := by
  induction xs generalizing A with
  | nil => trivial
  | cons x xs ih =>
    rw [Room]
    refine ⟨by simpa [term] using h 0,ih ?_⟩
    intro i
    have he : term v (x::xs) (i+1) = term v xs i := by simp [term]
    have hs := h (i+1)
    rw [he,acc,List.take_succ_cons,mass_cons] at hs
    unfold acc
    linarith

structure Profile (v : α → ℝ) (xs : List α) : Prop where
  pos : ∀ i : ℕ, 0 ≤ term v xs i
  cap : ∀ i : ℕ, term v xs i ≤ 9/100
  mono : Antitone (term v xs)
  square : ∀ i : ℕ, acc v xs i + 2 * term v xs i ≤ 54633/100000
  cube : ∀ i : ℕ, Odd i → acc v xs i + 3 * term v xs i ≤ 54633/100000

structure Clear (v : α → ℝ) (xs : List α) : Prop where
  big : 5815/100000 ≤ term v xs 6 →
    9994/10000 ≤ 2 * acc v xs 7 + term v xs 6 → False
  west : (∀ i : ℕ, i < 7 → leftBand (term v xs i)) → False
  east : 4842/10000 ≤ acc v xs 8 →
    (∀ i : ℕ, i < 7 → rightBand (29/1000) (term v xs i)) →
    2905/100000 ≤ term v xs 7 → term v xs 7 ≤ 3106/100000 →
    27/1000 ≤ term v xs 8 → 581/10000 ≤ term v xs 8 + term v xs 7 → False
  tail : (∀ i : ℕ, i < 11 → rightBand (27/1000) (term v xs i)) → False

namespace Profile
variable (p : Profile v xs)

include p
theorem ordered : xs.Pairwise (fun x y => v y ≤ v x) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa only [term_eq hi,term_eq hj] using p.mono hij.le

theorem after (i : ℕ) : ∀ x ∈ xs.drop i, 0 ≤ v x ∧ v x ≤ term v xs i := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  have h : i+j < xs.length := by rw [List.length_drop] at hj; omega
  rw [List.getElem_drop, ← term_eq (v := v) h]
  exact ⟨p.pos _,p.mono (by omega)⟩

theorem acc_mono : Monotone (acc v xs) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [acc_succ]
  exact le_add_of_nonneg_right (p.pos i)

theorem acc_cap (i : ℕ) : acc v xs i ≤ i * (9/100 : ℝ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [acc_succ,Nat.cast_succ]
    linarith [p.cap i]

theorem acc_min {i j : ℕ} (h : i ≤ j) : (i : ℝ) * term v xs j ≤ acc v xs i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [acc_succ,Nat.cast_succ]
    linarith [p.mono (show i ≤ j by omega),ih (by omega)]

omit p in
theorem length_of_pos {i : ℕ} (h : 0 < term v xs i) : i < xs.length := by
  by_contra! he
  rw [term_nil he] at h
  exact lt_irrefl _ h

end Profile
end WangS1.Split

end
end

section

/-!
Exponents used for the three pieces of a descending lower-sieve box.
The seed is reserved on the left. On the right we can use the first
factor as a divisor, or leave the divisor equal to one.
-/
noncomputable section

namespace WangS1.Split
open Goldbach.Dyadic2k.HighModulus
open WangS1

def left (ν : ℝ) : ℝ := hbSplit ν - 1/100000

theorem split_cost (ν : ℝ) :
    ν - 1/8000 ≤ hbSplit ν ∧ hbSplit ν ≤ ν := by
  unfold hbSplit
  split <;> constructor <;> linarith

theorem level_cost (ν : ℝ) : left ν + span ν = 54634 / 100000 := by
  unfold left span level
  ring

theorem long_values {ν : ℝ} (h : 453325/1000000 ≤ ν) :
    left ν = ν - 135/1000000 ∧ span ν = 546475/1000000 - ν ∧
    freq ν = 92825/1000000 := by
  have hs : hbSplit ν = ν - 1/8000 := ite_eq_right (by linarith)
  unfold left freq span level
  rw [hs]
  constructor
  · ring
  constructor <;> ring

def Direct (ν y : ℝ) : Prop :=
  ∃ p : Plan ν, (p.u = 0 ∨ p.u = p.w) ∧ (y = p.w ∨ y = p.t)

theorem Direct.flip {ν y : ℝ} (h : Direct ν y) : Direct ν (span ν - y) := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨p,hp,?_⟩
  rcases he with rfl | rfl
  · right; linarith [p.split]
  · left; linarith [p.split]

theorem wholeRight {ν u : ℝ} (_hν : 333/1000 ≤ ν)
    (hu : 0 ≤ u) (hu' : u ≤ 9/100)
    (hl : 4 * freq ν + 2 * (ν - hbSplit ν) + 2 * slack - ν ≤ u)
    (hh : u + span ν ≤ 1 - 2 * ν - slack)
    (he : u ≤ span ν) :
    ∃ p : Plan ν, p.u = u ∧ p.w = span ν ∧ p.t = 0 := by
  exact ⟨⟨u,span ν,0,hu,hu.trans he,le_rfl,add_zero _,hu',he,
    Or.inl ⟨hh,by linarith⟩⟩,rfl,rfl,rfl⟩

theorem shortPlan {ν u : ℝ} (hν : 333/1000 ≤ ν) (hν' : ν ≤ 372/1000)
    (h : (ν ≤ 363/1000 ∧ 39/1000 ≤ u ∧ u ≤ 9/100) ∨
         (363/1000 ≤ ν ∧ 1/100 ≤ u ∧ u ≤ 8/100)) :
    ∃ p : Plan ν, p.u = u ∧ p.w = span ν ∧ p.t = 0 := by
  have hs : hbSplit ν = ν - 1/100000 := ite_eq_left (by linarith)
  apply wholeRight hν
  all_goals
    try simp only [freq,span,level,slack,hs]
    rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> linarith

theorem mediumPlan {ν : ℝ} (hν : 372/1000 ≤ ν) (hν' : ν ≤ 453325/1000000) :
    Direct ν 0 := by
  have hb := (split_cost ν).1
  have hp : ∃ p : Plan ν, p.u = 0 ∧ p.w = span ν ∧ p.t = 0 := by
    apply wholeRight (by linarith : 333/1000 ≤ ν) le_rfl (by norm_num)
    all_goals
      try simp only [freq,span,level,slack]
      linarith [(split_cost ν).2]
  obtain ⟨p,hp,_,ht⟩ := hp
  exact ⟨p,Or.inl hp,Or.inr ht.symm⟩

theorem directW {ν y : ℝ} (hn : 453325/1000000 ≤ ν)
    (hy : 0 ≤ y) (hs : y ≤ span ν)
    (hl : 73245/100000 - 3*ν/2 ≤ y)
    (hh : y ≤ 9998/10000 - 2*ν) : Direct ν y := by
  obtain ⟨hl',hs',hf⟩ := long_values hn
  unfold left at hl'
  have hw : 0 + y ≤ 1 - 2*ν - slack := by unfold slack; linarith
  have hq : 2*freq ν + span ν - ν/2 + (ν - hbSplit ν) + slack ≤ 0/2 + y := by
    unfold slack
    linarith
  exact ⟨⟨0,y,span ν - y,le_rfl,hy,sub_nonneg.mpr hs,by ring,by norm_num,
    hy.trans hs,Or.inl ⟨hw,hq⟩⟩,Or.inl rfl,Or.inl rfl⟩

theorem directT {ν y : ℝ} (hn : 453325/1000000 ≤ ν)
    (hy : 0 ≤ y) (hs : y ≤ span ν)
    (hl : ν - 453325/1000000 ≤ y)
    (hh : y ≤ ν/2 - 185975/1000000) : Direct ν y := by
  have hv := (long_values hn).2.1
  have he := directW hn (sub_nonneg.mpr hs) (sub_le_self _ hy)
    (by linarith) (by linarith)
  simpa using he.flip

theorem symmetricW {ν y : ℝ} (hn : 453325/1000000 ≤ ν)
    (hy : 0 ≤ y) (hs : y ≤ span ν)
    (hl : 4883/10000 - ν ≤ y)
    (hh : y ≤ 4999/10000 - ν) : Direct ν y := by
  obtain ⟨hl',hs',hf⟩ := long_values hn
  unfold left at hl'
  have hw : y + y ≤ 1 - 2*ν - slack := by unfold slack; linarith
  have hq : 2*freq ν + span ν - ν/2 + (ν - hbSplit ν) + slack ≤ y/2 + y := by
    unfold slack
    linarith
  exact ⟨⟨y,y,span ν - y,hy,hy,sub_nonneg.mpr hs,by ring,by linarith,hs,
    Or.inl ⟨hw,hq⟩⟩,Or.inr rfl,Or.inl rfl⟩

theorem symmetricT {ν y : ℝ} (hn : 453325/1000000 ≤ ν)
    (hy : 0 ≤ y) (hs : y ≤ span ν)
    (hl : 46575/1000000 ≤ y)
    (hh : y ≤ 58175/1000000) : Direct ν y := by
  have hv := (long_values hn).2.1
  have he := symmetricW hn (sub_nonneg.mpr hs) (sub_le_self _ hy)
    (by linarith) (by linarith)
  simpa using he.flip

theorem endPlan {ν : ℝ} (hn : 4883/10000 ≤ ν) (hn' : ν ≤ 1/2) : Direct ν 0 := by
  by_cases h : 492/1000 ≤ ν
  · have hs := span_nonneg hn'
    exact ⟨⟨0,0,span ν,le_rfl,le_rfl,hs,zero_add _,by norm_num,hs,
      Or.inr ⟨h,rfl,rfl⟩⟩,Or.inl rfl,Or.inl rfl⟩
  · exact directW (by linarith) le_rfl (span_nonneg hn') (by linarith) (by linarith)

end WangS1.Split

end
end

section

noncomputable section
namespace WangS1.Split
open WangS1

structure Zone (ν a b : ℝ) : Prop where
  lo : 453325/1000000 ≤ ν
  hi : ν ≤ 4883/10000
  pos : 0 ≤ a
  gap : 2 * a ≤ b
  fit : b ≤ span ν
  wide : span ν ≤ 3 * b
  cap : 58175/1000000 ≤ span ν - a
  cap' : 9998/10000 - 2*ν ≤ span ν - a
  legal : ∀ y : ℝ, a ≤ y → y ≤ b → Direct ν y
  edge : 2 * b < span ν →
    (81/1000 ≤ span ν - a ∧ 425/10000 ≤ b ∧ span ν - b ≤ 466/10000) ∨
    (484375/1000000 ≤ ν ∧ 232/10000 ≤ b ∧ span ν - b ≤ 351/10000)

variable {ν a b : ℝ}

theorem Zone.cover (h : Zone ν a b) (y : ℝ) (hl : a ≤ y) (hh : y ≤ span ν - a)
    (hf : y ≤ b ∨ span ν - b ≤ y) : Direct ν y := by
  rcases hf with hf | hf
  · exact h.legal y hl hf
  · simpa using (h.legal (span ν - y) (by linarith) (by linarith)).flip

theorem zone_left (hn : 453325/1000000 ≤ ν) (hn' : ν ≤ 45925/100000) :
    ∃ a b, Zone ν a b := by
  let a : ℝ := ν - 453325/1000000
  let b : ℝ := max (4999/10000 - ν) (ν/2 - 185975/1000000)
  have hs := (long_values hn).2.1
  have h1 : 4999/10000 - ν ≤ b := le_max_left _ _
  have h2 : ν/2 - 185975/1000000 ≤ b := le_max_right _ _
  have h3 : b ≤ span ν := max_le (by linarith) (by linarith)
  have ha : 0 ≤ a := by unfold a; linarith
  refine ⟨a,b,hn,by linarith,ha,?_,h3,?_,?_,?_,?_,?_⟩
  · unfold a; linarith
  · linarith
  · unfold a; linarith
  · unfold a; linarith
  · intro y hy hy'
    by_cases hh : y ≤ ν/2 - 185975/1000000
    · exact directT hn (ha.trans hy) (hy'.trans h3) hy hh
    have he := le_of_not_ge hh
    apply symmetricW hn (ha.trans hy) (hy'.trans h3) (by linarith)
    exact (le_max_iff.mp hy').resolve_right hh
  · intro _
    left
    unfold a
    refine ⟨by linarith,by linarith,by linarith⟩

theorem zone_middle (hn : 45925/100000 ≤ ν) (hn' : ν ≤ 484375/1000000) :
    ∃ a b, Zone ν a b := by
  have hν : 453325/1000000 ≤ ν := by linarith
  have hs := (long_values hν).2.1
  let a : ℝ := min (ν - 453325/1000000) (4883/10000 - ν)
  have h1 : a ≤ ν - 453325/1000000 := min_le_left _ _
  have h2 : a ≤ 4883/10000 - ν := min_le_right _ _
  have h3 : 0 ≤ a := le_min (by linarith) (by linarith)
  refine ⟨a,span ν / 2,hν,by linarith,h3,by linarith,by linarith,by linarith,
    by linarith,by linarith,?_,fun h => False.elim (by linarith)⟩
  intro y hy hy'
  have hy0 := h3.trans hy
  have hy1 : y ≤ span ν := by linarith
  by_cases h : y < ν - 453325/1000000
  · have hw := (min_le_iff.mp hy).resolve_left (not_le.mpr h)
    by_cases hsmall : y ≤ 4999/10000 - ν
    · exact symmetricW hν hy0 hy1 hw hsmall
    exact directW hν hy0 hy1 (by linarith) (by linarith)
  by_cases h' : y ≤ ν/2 - 185975/1000000
  · exact directT hν hy0 hy1 (le_of_not_gt h) h'
  exact directW hν hy0 hy1 (by linarith) (by linarith)

theorem zone_right (hn : 484375/1000000 ≤ ν) (hn' : ν ≤ 4883/10000) :
    ∃ a b, Zone ν a b := by
  have hν : 453325/1000000 ≤ ν := by linarith
  have hs := (long_values hν).2.1
  refine ⟨4883/10000 - ν,9998/10000 - 2*ν,hν,hn',by linarith,by linarith,
    by linarith,by linarith,by linarith,by linarith,?_,
    fun _ => Or.inr ⟨hn,by linarith,by linarith⟩⟩
  intro y hy hy'
  by_cases h : y ≤ 4999/10000 - ν
  · exact symmetricW hν (by linarith) (by linarith) hy h
  exact directW hν (by linarith) (by linarith) (by linarith) hy'

theorem zone_exists (hn : 453325/1000000 ≤ ν) (hn' : ν ≤ 4883/10000) :
    ∃ a b, Zone ν a b := by
  rcases le_total ν (45925/100000) with h | h
  · exact zone_left hn h
  rcases le_total ν (484375/1000000) with h' | h'
  · exact zone_middle h h'
  exact zone_right h' hn'

end WangS1.Split

end
end

section

noncomputable section
namespace WangS1.Split
open WangS1

variable {α : Type*} {v : α → ℝ} {xs ys : List α} {ν y a b : ℝ}

/-- The second mode uses the entire right side as W, while retaining a
divisor of prescribed size inside it. -/
def Packed (v : α → ℝ) (ν : ℝ) (xs : List α) : Prop :=
  ∃ (p : Plan ν) (l s t : List α),
    xs.Perm (l ++ s ++ t) ∧ mass v l ≤ left ν ∧
      ((mass v s ≤ p.w ∧ mass v t ≤ p.t ∧ (p.u = 0 ∨ p.u = p.w)) ∨
       (mass v s ≤ p.u ∧ mass v t ≤ p.w - p.u ∧ p.t = 0))

def Put (v : α → ℝ) (ν y : ℝ) (xs : List α) : Prop :=
  ∃ l s t : List α, xs.Perm (l ++ s ++ t) ∧ mass v l ≤ left ν ∧
    mass v s ≤ y ∧ mass v t ≤ span ν - y

theorem Put.direct (h : Put v ν y xs) (hy : Direct ν y) : Packed v ν xs := by
  obtain ⟨l,s,t,hp,hl,hs,ht⟩ := h
  obtain ⟨p,hu,h⟩ := hy
  rcases h with rfl | rfl
  · exact ⟨p,l,s,t,hp,hl,Or.inl ⟨hs,by linarith [p.split],hu⟩⟩
  refine ⟨p,l,t,s,hp.trans ?_,hl,Or.inl ⟨by linarith [p.split],hs,hu⟩⟩
  simpa only [List.append_assoc] using List.perm_append_comm.append_left l

theorem Put.hidden (h : Put v ν y xs)
    (hy : ∃ p : Plan ν, p.u = y ∧ p.w = span ν ∧ p.t = 0) : Packed v ν xs := by
  obtain ⟨l,s,t,hp,hl,hs,ht⟩ := h
  obtain ⟨p,hu,hw,he⟩ := hy
  exact ⟨p,l,s,t,hp,hl,Or.inr ⟨hu ▸ hs,by rw [hw,hu]; exact ht,he⟩⟩

theorem reserve {l z s t : List α} (h : Room v (left ν + span ν) (l ++ z ++ s ++ t))
    (hl : mass v l ≤ left ν) (hz : mass v z ≤ span ν - y) (hs : mass v s ≤ y)
    (he : y ≤ mass v s ∨ t = []) : Put v ν y (l ++ z ++ s ++ t) := by
  have aux : ∃ l' z' : List α, t.Perm (l' ++ z') ∧
      mass v l' ≤ left ν - mass v l ∧ mass v z' ≤ span ν - y - mass v z := by
    rcases he with he | rfl
    · refine Room.pack (h.tail.mono ?_) (by linarith) (by linarith)
      rw [mass_append,mass_append]
      linarith
    exact ⟨[],[],List.Perm.nil,by rw [mass_nil]; linarith,by rw [mass_nil]; linarith⟩
  obtain ⟨l',z',hp,hl',hz'⟩ := aux
  refine ⟨l ++ l',s,z ++ z',?_,by rw [mass_append]; linarith,hs,by rw [mass_append]; linarith⟩
  simp only [List.append_assoc]
  apply List.Perm.append_left
  refine ((hp.append_left s).append_left z).trans ?_
  have h1 := (List.perm_append_comm_assoc (z ++ s) l' z')
  have h2 := (List.perm_append_comm_assoc z s z').append_left l'
  simp only [List.append_assoc] at h1
  exact h1.trans h2

theorem reserve_prefix {l z t : List α}
    (h : Room v (left ν + span ν) (l ++ z ++ t))
    (hl : mass v l ≤ left ν) (hz : mass v z ≤ span ν - b)
    (ha : 0 ≤ a) (hb : 2 * a ≤ b)
    (ht : ∀ x ∈ t, 0 ≤ v x ∧ v x ≤ b)
    (hd : t.Pairwise (fun x y => v y ≤ v x)) :
    ∃ y : ℝ, a ≤ y ∧ y ≤ b ∧ Put v ν y (l ++ z ++ t) := by
  obtain ⟨s,t',rfl,hs,he⟩ := small_prefix ha hb ht hd
  let y := max a (mass v s)
  have hy : y ≤ b := max_le (by linarith) hs
  refine ⟨y,le_max_left _ _,hy,?_⟩
  rw [← List.append_assoc] at h ⊢
  exact reserve h hl (by linarith) (le_max_right _ _)
    (he.imp_left (fun e => max_le e le_rfl))

theorem reserve_sub {l s t : List α} (h : Room v (left ν + span ν) (l ++ s ++ t))
    (hl : mass v l ≤ left ν) (hd : Direct ν (mass v s)) : Packed v ν (l ++ s ++ t) := by
  have hu : mass v s ≤ span ν := by
    obtain ⟨p,_,he⟩ := hd
    rcases he with he | he <;> linarith [p.split,p.w₀,p.t₀]
  have hh := reserve (ν := ν) (l := l) (z := []) (s := s) (t := t)
    (by simpa using h) hl (by rw [mass_nil]; linarith) le_rfl (Or.inl le_rfl)
  simpa using hh.direct hd

theorem reserve_zero (h : Room v (left ν + span ν) xs)
    (hl : 0 ≤ left ν) (hd : Direct ν 0) : Packed v ν xs := by
  have h' : Direct ν (mass v ([] : List α)) := by simpa
  simpa using reserve_sub (v := v) (l := []) (s := []) (t := xs)
    (by simpa) (by simpa) h'

end WangS1.Split

end
end

section

noncomputable section
namespace WangS1.Split
open WangS1

variable {α : Type*} {v : α → ℝ} {xs : List α} {ν a b : ℝ} {i : ℕ}

theorem cut_one (xs : List α) (i : ℕ) :
    xs.take i ++ (xs.drop i).take 1 ++ xs.drop (i+1) = xs := by
  rw [List.append_assoc,← List.drop_drop,List.take_append_drop,List.take_append_drop]

theorem weight_one (i : ℕ) : mass v ((xs.drop i).take 1) = term v xs i := by
  by_cases hi : i < xs.length
  · rw [List.drop_eq_getElem_cons hi,term_eq hi]
    simp only [List.take_succ_cons,List.take_zero,mass_cons,mass_nil,add_zero]
  rw [List.drop_eq_nil_of_le (le_of_not_gt hi),term_nil (le_of_not_gt hi)]
  simp

theorem room (p : Profile v xs) (ν : ℝ) : Room v (left ν + span ν) xs :=
  (room_of_prefix p.square).mono (by rw [level_cost]; norm_num)

theorem short_pack (p : Profile v xs) (hν : 333/1000 ≤ ν) (hν' : ν ≤ 372/1000) :
    Packed v ν xs := by
  have hl := (split_cost ν).1
  have hh := (split_cost ν).2
  have h := room p ν
  rcases le_total ν (363/1000) with he | he
  · have hm : mass v ([] : List α) ≤ left ν := by rw [mass_nil]; unfold left; linarith
    have hr : mass v ([] : List α) ≤ span ν - 9/100 := by
      rw [mass_nil]; unfold span level; linarith
    obtain ⟨u,hu,hu',hs⟩ := reserve_prefix (v := v) (t := xs)
      (by simpa using h) hm hr (by norm_num : (0:ℝ) ≤ 39/1000) (by norm_num)
      (fun x hx => let r := p.after 0 x (by simpa); ⟨r.1,r.2.trans (p.cap 0)⟩) p.ordered
    simpa using hs.hidden (shortPlan hν hν' (Or.inl ⟨he,hu,hu'⟩))
  have hm : mass v (xs.take 4) ≤ left ν := by
    change acc v xs 4 ≤ _
    unfold left
    linarith [p.acc_cap 4]
  have hr : mass v ((xs.drop 4).take 1) ≤ span ν - 8/100 := by
    rw [weight_one]; unfold span level; linarith [p.cap 4]
  have h5 : term v xs 5 ≤ 8/100 := by
    have h5 := p.acc_min (i := 5) (j := 5) le_rfl
    norm_num at h5
    linarith [p.cube 5 (by decide)]
  obtain ⟨u,hu,hu',hs⟩ := reserve_prefix (v := v) (t := xs.drop 5)
    (by simpa using (show Room v (left ν + span ν)
        (xs.take 4 ++ (xs.drop 4).take 1 ++ xs.drop (4+1)) by rw [cut_one]; exact h))
    hm hr (by norm_num : (0:ℝ) ≤ 1/100) (by norm_num)
    (fun x hx => ⟨(p.after 5 x hx).1,(p.after 5 x hx).2.trans h5⟩) p.ordered.drop
  have hf := hs.hidden (shortPlan hν hν' (Or.inr ⟨he,hu,hu'⟩))
  simpa only [show (5 : ℕ) = 4+1 from rfl,cut_one] using hf

theorem reserve_one (p : Profile v xs)
    (hi : acc v xs i ≤ left ν) (hd : Direct ν (term v xs i)) :
    Packed v ν xs := by
  have he := cut_one xs i
  have h := room p ν
  rw [← he] at h ⊢
  exact reserve_sub h hi (by rwa [weight_one])

theorem reserve_two (p : Profile v xs)
    (hi : acc v xs i ≤ left ν) (hd : Direct ν (term v xs i + term v xs (i+1))) :
    Packed v ν xs := by
  let a := xs.drop i
  have he : xs.take i ++ (a.take 1 ++ (a.drop 1).take 1) ++ a.drop (1+1) = xs := by
    rw [List.append_assoc,cut_one a 1,List.take_append_drop]
  have h := room p ν
  rw [← he] at h ⊢
  apply reserve_sub h hi
  unfold a
  rw [mass_append,weight_one,List.drop_drop,weight_one]
  exact hd

theorem reserve_after (p : Profile v xs) (z : Zone ν a b)
    (hi : acc v xs i ≤ left ν) (ht : term v xs i ≤ b) : Packed v ν xs := by
  have h : Room v (left ν + span ν) (xs.take i ++ [] ++ xs.drop i) := by
    simpa using room p ν
  obtain ⟨y,hy,hy',hs⟩ := reserve_prefix h hi (by rw [mass_nil]; linarith [z.fit])
    z.pos z.gap
    (fun x hx => ⟨(p.after i x hx).1,(p.after i x hx).2.trans ht⟩) p.ordered.drop
  simpa using hs.direct (z.legal _ hy hy')

theorem reserve_after_one (p : Profile v xs) (z : Zone ν a b)
    (hi : acc v xs i ≤ left ν) (ht : term v xs i ≤ span ν - b)
    (hu : term v xs (i+1) ≤ b) : Packed v ν xs := by
  have h := room p ν
  rw [← cut_one xs i] at h ⊢
  obtain ⟨y,hy,hy',hs⟩ := reserve_prefix h hi (by rwa [weight_one])
    z.pos z.gap
    (fun x hx => ⟨(p.after _ x hx).1,(p.after _ x hx).2.trans hu⟩) p.ordered.drop
  exact hs.direct (z.legal _ hy hy')

end WangS1.Split

end
end

section

/-! If the first factor overflows at an entry, any earlier entry may
be reserved separately. This exchange gives the four exceptional families. -/

noncomputable section
namespace WangS1.Split
open WangS1

variable {α : Type*} {v : α → ℝ} {xs : List α} {ν a b : ℝ} {i : ℕ}

structure First (v : α → ℝ) (xs : List α) (ν : ℝ) (i : ℕ) : Prop where
  before : acc v xs i ≤ left ν
  after : left ν < acc v xs (i+1)
  fails : ¬ Packed v ν xs

namespace First

variable (e : First v xs ν i) (p : Profile v xs) (z : Zone ν a b)
include e p z

theorem atLeast : 5 ≤ i := by
  by_contra! hi
  have hs := p.acc_mono (show i+1 ≤ 5 by omega)
  linarith [p.acc_cap 5,e.after,(long_values z.lo).1,z.lo]

theorem large (c : Clear v xs) : term v xs i ≤ span ν - a := by
  by_contra! h
  have h5 := e.atLeast p z
  have hs := (long_values z.lo).1
  have ht : 2*a ≤ span ν := z.gap.trans z.fit
  have hc := z.cap
  have hx : i ≤ 7 := by
    by_contra! hi
    have h₁ := p.acc_min (i := 8) (j := i) (by omega)
    norm_num at h₁
    have h₂ := p.acc_mono (show 8 ≤ i by omega)
    linarith [p.square i]
  have ho : ¬Odd i := by
    intro hi
    have h₀ := e.after
    rw [acc_succ] at h₀
    linarith [p.cube i hi,level_cost ν]
  have he : i = 6 := by
    rw [Nat.odd_iff] at ho
    omega
  subst i
  exact c.big (by linarith) (by linarith [e.after,z.cap'])

theorem middle (c : Clear v xs) :
    b < term v xs i ∧ term v xs i < span ν - b ∧ b < term v xs (i+1) := by
  have h₁ : b < term v xs i := lt_of_not_ge fun h => e.fails (reserve_after p z e.before h)
  have h₂ : term v xs i < span ν - b := by
    by_contra! h
    exact e.fails (reserve_one p e.before (z.cover _ (by linarith [z.pos,z.gap])
      (e.large p z c) (Or.inr h)))
  exact ⟨h₁,h₂,lt_of_not_ge fun h => e.fails (reserve_after_one p z e.before h₂.le h)⟩

theorem early (c : Clear v xs) {j : ℕ} (hj : j ≤ i+1) :
    (b < term v xs j ∧ term v xs j < span ν - b) ∨ span ν - a < term v xs j := by
  obtain ⟨_,h₂,h₃⟩ := e.middle p z c
  have hh := h₃.trans_le (p.mono hj)
  by_cases h : term v xs j < span ν - b
  · exact Or.inl ⟨hh,h⟩
  have hj' : j ≤ i := by
    by_contra! hj'
    linarith [p.mono (le_of_lt hj')]
  right
  by_contra! hs
  have hm := (p.acc_mono hj').trans e.before
  exact e.fails (reserve_one p hm
    (z.cover _ (by linarith [z.gap,z.pos]) hs (Or.inr (le_of_not_gt h))))

theorem pair_large (c : Clear v xs) :
    span ν - a < term v xs i + term v xs (i+1) := by
  obtain ⟨h₁,_,h₃⟩ := e.middle p z c
  by_contra! hh
  exact e.fails (reserve_two p e.before
    (z.cover _ (by linarith [z.gap,z.pos]) hh (Or.inr (by linarith [z.wide]))))

theorem right (c : Clear v xs) (hn : 484375/1000000 ≤ ν)
    (hb : 232/10000 ≤ b) (hb' : span ν - b ≤ 351/10000) : False := by
  obtain ⟨h₁,_,h₃⟩ := e.middle p z c
  have ha := e.after
  have hs := (long_values z.lo).1
  have hr := (long_values z.lo).2.1
  have hi : Odd i := by
    by_contra hh
    have hq : Odd (i+1) := Nat.odd_add_one.mpr hh
    linarith [p.cube (i+1) hq,z.wide,level_cost ν]
  have ht := p.cube i hi
  have heq := acc_succ (v := v) (xs := xs) i
  have hup : term v xs i ≤ 3106/100000 := by linarith
  have hpair := e.pair_large p z c
  have hlow : 2905/100000 ≤ term v xs i := by
    linarith [z.cap,p.mono (show i ≤ i+1 by omega)]
  have hlo : 27/1000 ≤ term v xs (i+1) := by linarith [z.cap]
  have h7 : 7 ≤ i := by
    have h5 := e.atLeast p z
    by_contra! h
    have he : i = 5 := by rw [Nat.odd_iff] at hi; omega
    subst i
    rw [acc_succ] at ha
    linarith [p.acc_cap 5]
  have band {j : ℕ} (hj : j ≤ i+1) {m : ℝ} (hm : m ≤ term v xs j) :
      rightBand m (term v xs j) := by
    rcases e.early p z c hj with h | h
    · exact Or.inl ⟨hm,by linarith [h.2]⟩
    exact Or.inr ⟨by linarith [z.cap], p.cap _⟩
  by_cases he : i = 7
  · subst i
    refine c.east (by linarith) ?_ hlow hup hlo (by linarith [z.cap])
    intro j hj
    exact band (by omega) (le_trans (by norm_num : (29/1000 : ℝ) ≤ 2905/100000)
      (hlow.trans (p.mono (by omega))))
  have h9 : 9 ≤ i := by rw [Nat.odd_iff] at hi; omega
  exact c.tail fun j hj => band (by omega) (hlo.trans (p.mono (by omega)))

theorem impossible (c : Clear v xs) : False := by
  obtain ⟨h₁,h₂,_⟩ := e.middle p z c
  rcases z.edge (by linarith) with ⟨hp,hb,hb'⟩ | ⟨hn,hb,hb'⟩
  · have h5 := e.atLeast p z
    apply c.west
    intro j hj
    rcases e.early p z c (show j ≤ i+1 by omega) with ⟨ha,hc⟩ | h
    · exact Or.inl ⟨by linarith,by linarith⟩
    exact Or.inr ⟨by linarith,p.cap j⟩
  exact e.right p z c hn hb hb'

end First

theorem long_pack (p : Profile v xs) (c : Clear v xs) (z : Zone ν a b) :
    Packed v ν xs := by
  by_contra h
  by_cases hm : mass v xs ≤ left ν
  · exact h ((show Put v ν a xs from
      ⟨xs,[],[],by simp,hm,by simpa using z.pos,by simp; linarith [z.gap,z.fit,z.pos]⟩).direct
        (z.legal a le_rfl (by linarith [z.gap,z.pos])))
  have hl : 0 ≤ left ν := by linarith [(long_values z.lo).1,z.lo]
  have he : ∃ i : ℕ, left ν < acc v xs (i+1) := by
    use xs.length
    simpa [acc,List.take_of_length_le (show xs.length ≤ xs.length+1 by omega)] using
      (lt_of_not_ge hm)
  let i := Nat.find he
  have hi : acc v xs i ≤ left ν := by
    by_cases h₀ : i = 0
    · simpa [h₀]
    exact le_of_not_gt fun hg => Nat.find_min he (show i-1 < i by omega)
      (by rwa [Nat.sub_add_cancel (show 1 ≤ i by omega)])
  exact (show First v xs ν i from ⟨hi,Nat.find_spec he,h⟩).impossible p z c

theorem pack (p : Profile v xs) (c : Clear v xs)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) : Packed v ν xs := by
  have hl : 0 ≤ left ν := by unfold left; linarith [(split_cost ν).1]
  rcases le_total ν (372/1000) with h | h
  · exact short_pack p hν h
  rcases le_total ν (453325/1000000) with h' | h'
  · exact reserve_zero (room p ν) hl (mediumPlan h h')
  rcases le_total ν (4883/10000) with h'' | h''
  · obtain ⟨a,b,z⟩ := zone_exists h' h''
    exact long_pack p c z
  exact reserve_zero (room p ν) hl (endPlan h'' hν')

end WangS1.Split

end
end
