import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Allocation
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Split

/-! Splitting the Rosser coefficients into short multiplicative intervals. -/

section
open WangS1.Split
open scoped Classical
noncomputable section
namespace JointTenth.Sort

/-!
Only one cubic constraint is needed in addition to the square constraints.
For lower weights it occurs at the fourth factor. For upper weights a
bound on the third factor suffices. Indices below start at zero.
-/

structure Range (L h K : ℝ) : Prop where
  pos : 0 ≤ h
  slack : 3*h ≤ 2*K
  large : 4*h ≤ L
  small : L ≤ 3*K

variable {α : Type*} {v : α → ℝ} {xs ys : List α} {h K L A B : ℝ}

structure Profile (v : α → ℝ) (xs : List α) (L K : ℝ) : Prop where
  pos : ∀ i : ℕ, 0 ≤ term v xs i
  cap : ∀ i : ℕ, term v xs i ≤ K
  order : Antitone (term v xs)
  square : ∀ i : ℕ, acc v xs i + 2 * term v xs i ≤ L
  third : 2 * term v xs 2 ≤ K ∨ acc v xs 3 + 3 * term v xs 3 ≤ L

lemma term_next {x : α} (i : ℕ) : term v (x::xs) (i+1) = term v xs i := by simp [term]

lemma Profile.room (p : Profile v xs L K) : Room v L xs := room_of_prefix p.square

lemma Profile.acc_min (p : Profile v xs L K) {i j : ℕ} (h : i ≤ j) :
    (i : ℝ) * term v xs j ≤ acc v xs i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [acc_succ,Nat.cast_succ]
    linarith [p.order (show i ≤ j by omega),ih (by omega)]

lemma Profile.acc_max (p : Profile v xs L K) (ht : term v xs 0 ≤ h) (i : ℕ) :
    acc v xs i ≤ i * h := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [acc_succ,Nat.cast_succ]
    linarith [(p.order (Nat.zero_le i)).trans ht]

lemma Profile.prior (p : Profile v xs L K) (r : Range L h K)
    (ht : term v xs 0 ≤ h) {i : ℕ} (hx : K < term v xs (i-1) + term v xs i) :
    acc v xs i + term v xs i + h ≤ L ∨
    acc v xs i + 3*term v xs i ≤ L := by
  have he := p.order (show i-1 ≤ i by omega)
  rcases lt_trichotomy i 3 with h₁|rfl|h₁
  · left
    have hm := p.acc_max ht (i+1)
    rw [acc_succ] at hm
    have hn : ((i+1:ℕ):ℝ) ≤ 3 := by exact_mod_cast h₁
    linarith only [hm,mul_le_mul_of_nonneg_right hn r.pos,r.large]
  · rcases p.third with hc|hc
    · change K < term v xs 2 + term v xs 3 at hx
      change term v xs 3 ≤ term v xs 2 at he
      linarith
    · exact Or.inr hc
  · have hm := p.acc_min (show i-1 ≤ i-1 from le_rfl)
    have hs := p.square i
    rw [show i = (i-1)+1 by omega,acc_succ,Nat.sub_add_cancel (by omega : 1 ≤ i)] at hs
    have hn : 3 ≤ ((i-1:ℕ):ℝ) := by exact_mod_cast (show 3 ≤ i-1 by omega)
    linarith only [hx,he,hm,hs,mul_le_mul_of_nonneg_right hn (p.pos (i-1)),r.small]

def Partition (v : α → ℝ) (xs : List α) (A B h K : ℝ) : Prop :=
  ∃ l r d : List α, xs.Perm (l ++ r ++ d) ∧ mass v l ≤ A ∧
    mass v r + mass v d ≤ B ∧ 2*mass v r + mass v d ≤ 2*B-h ∧ mass v d ≤ K

lemma trivial_partition (ht : Room v (A+B) xs) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hB : h ≤ B) (hbK : B ≤ K) : Partition v xs A B h K := by
  obtain ⟨l,r,hp,hl,hr⟩ := ht.pack ha hb
  exact ⟨l,[],r,by simpa using hp,hl,by simpa,by rw [mass_nil];linarith,hr.trans hbK⟩

end JointTenth.Sort

end
end

section
open WangS1.Split
open scoped Classical
noncomputable section
namespace JointTenth.Sort

variable {α : Type*} {v : α → ℝ} {xs ys zs l r d : List α} {h K L A B : ℝ}

lemma perm_blocks (l r d s t : List α) :
    (l ++ r ++ d ++ (s ++ t)).Perm (l ++ s ++ (r ++ t) ++ d) := by
  simp only [List.append_assoc]
  apply List.Perm.append_left
  have p := List.perm_append_comm_assoc (r ++ d) s t
  simp only [List.append_assoc] at p
  exact p.trans (((List.perm_append_comm (l₁:=d) (l₂:=t)).append_left r).append_left s)

lemma reserve (hp : xs.Perm (l ++ r ++ d ++ ys)) (hl : mass v l ≤ A)
    (hr : mass v r + mass v d ≤ B) (hd : mass v d ≤ K)
    (hs : Room v (A+B-mass v l-mass v r-mass v d) ys)
    (he : h ≤ mass v d ∨ (ys = [] ∧ mass v r + h ≤ B)) :
    Partition v xs A B h K := by
  rcases he with he | ⟨rfl,he⟩
  · obtain ⟨s,t,hp',hs,ht⟩ := Room.pack
      (hs.mono (show _ ≤ (A-mass v l)+(B-mass v r-mass v d) by linarith))
      (by linarith) (by linarith)
    exact ⟨l++s,r++t,d,hp.trans ((hp'.append_left _).trans (perm_blocks ..)),
      by rw [mass_append];linarith,by rw [mass_append];linarith,
      by rw [mass_append];linarith,hd⟩
  exact ⟨l,r,d,by simpa using hp,hl,hr,by linarith,hd⟩

lemma finish_small (hp : xs.Perm (l ++ r ++ d ++ ys)) (hl : mass v l ≤ A)
    (hr : mass v r + h ≤ B) (hd : mass v d ≤ h) (hk : h ≤ K)
    (hs : Room v (A+B-mass v l-mass v r-mass v d) ys)
    (hc : ∀ x ∈ ys, 0 ≤ v x ∧ v x ≤ K-h) : Partition v xs A B h K := by
  obtain ⟨s,t,hp',hs',ht⟩ := Room.pack
    (hs.mono (show _ ≤ (A-mass v l)+(B-mass v r-mass v d) by linarith))
    (by linarith) (by linarith)
  have hh : ∀ x ∈ t, 0 ≤ v x ∧ v x ≤ K-h :=
    fun x hx => hc x (hp'.mem_iff.mpr (List.mem_append_right s hx))
  obtain ⟨u,z,rfl,hcap,hend⟩ :=
    small_prefix_aux hh (by linarith) (show 0 ≤ h - mass v d by linarith)
  have pp : xs.Perm ((l++s) ++ (r++z) ++ (u++d)) := by
    refine hp.trans ((hp'.append_left _).trans ((perm_blocks l r d s (u++z)).trans ?_))
    exact (((List.perm_append_comm (l₁:=u) (l₂:=z)).append_left r).append_left
      (l++s) |>.append_right d).trans (by simp only [List.append_assoc]; exact List.Perm.refl _)
  rw [mass_append] at ht
  refine ⟨l++s,r++z,u++d,pp,by rw [mass_append];linarith,by simp only [mass_append];linarith,
    ?_,by rw [mass_append];linarith⟩
  simp only [mass_append]
  rcases hend with hu | rfl
  · linarith
  · rw [mass_nil] at ht ⊢; linarith

end JointTenth.Sort

end
end

section
open WangS1.Split
open scoped Classical
noncomputable section
namespace JointTenth.Sort

variable {α : Type*} {v : α → ℝ} {xs ys zs l r d : List α} {h K L A B : ℝ}

/-! Move the next large item into the first part when it fits.
The second part retains one item to start the final part, together
with enough unused room to reach the lower threshold. -/

structure Stage (v : α → ℝ) (xs : List α) (A B h K : ℝ) (i : ℕ) (l r ys : List α) : Prop where
  perm : xs.Perm (l ++ r ++ ys)
  left : mass v l ≤ A
  right : mass v r ≤ B
  used : acc v xs i = mass v l + mass v r
  rest : ∀ j, term v ys j = term v xs (i+j)
  credit : r = [] ∨ ∃ y s, r.Perm (y::s) ∧ K-h < v y ∧ v y ≤ h ∧
    mass v s + h ≤ B ∧ A - mass v l ≤ v y
  latest : r = [] ∨ A-mass v l ≤ K-h ∨
    ∃ z s, r.Perm (z::s) ∧ v z = term v xs (i-1) ∧ K-h < v z

variable {i : ℕ} {x : α}
lemma perm_mass (h : xs.Perm ys) (v : α → ℝ) : mass v xs = mass v ys :=
  (h.map v).sum_eq

namespace Stage
variable (s : Stage v xs A B h K i l r (x::ys))

lemma here (s : Stage v xs A B h K i l r (x::ys)) : v x = term v xs i := by
  simpa [term] using s.rest 0

lemma step (s : Stage v xs A B h K i l r (x::ys)) :
    ∀ j, term v ys j = term v xs (i+1+j) := by
  intro j
  rw [← term_next (x:=x),s.rest,show i+(j+1)=i+1+j by omega]

lemma take (s : Stage v xs A B h K i l r (x::ys)) (R : Range (A+B) h K)
    (hx : K-h < v x) (hl : mass v l + v x ≤ A) :
    Stage v xs A B h K (i+1) (x::l) r ys := by
  have hn : 0 ≤ v x := by linarith [R.slack,R.pos]
  refine ⟨s.perm.trans List.perm_middle,by rw [mass_cons];linarith,s.right,?_,s.step,?_,?_⟩
  · rw [acc_succ,s.used,← s.here,mass_cons];ring
  · rcases s.credit with hr|⟨y,z,hz,hy,hy',hc,hu⟩
    · exact Or.inl hr
    · exact Or.inr ⟨y,z,hz,hy,hy',hc,by rw [mass_cons];linarith⟩
  · rcases s.credit with hr|⟨y,z,hz,hy,hy',hc,hu⟩
    · exact Or.inl hr
    · exact Or.inr (Or.inl (by rw [mass_cons];linarith [R.slack]))

lemma leave (s : Stage v xs A B h K i l r (x::ys)) (hx : K-h < v x)
    (hr : mass v r + v x ≤ B)
    (hc : ∃ y z, (x::r).Perm (y::z) ∧ K-h < v y ∧ v y ≤ h ∧
      mass v z + h ≤ B ∧ A - mass v l ≤ v y) :
    Stage v xs A B h K (i+1) l (x::r) ys := by
  refine ⟨s.perm.trans ?_,s.left,by rw [mass_cons];linarith,?_,s.step,Or.inr hc,
    Or.inr (Or.inr ⟨x,r,List.Perm.refl _,by simpa using s.here,hx⟩)⟩
  · simp only [List.append_assoc,List.cons_append]
    exact List.Perm.append_left _ List.perm_middle
  · rw [acc_succ,s.used,← s.here,mass_cons];ring

lemma done (s : Stage v xs A B h K i l r ys) (p : Profile v xs (A+B) K)
    (R : Range (A+B) h K) (hB : K ≤ B) (hc : ∀ x ∈ ys, 0 ≤ v x ∧ v x ≤ K-h) :
    Partition v xs A B h K := by
  have ht : Room v (A+B-mass v l-mass v r) ys := by
    apply room_of_prefix
    have hq (j : ℕ) : acc v xs (i+j) = mass v l + mass v r + acc v ys j := by
      induction j with
      | zero => simp [s.used]
      | succ j ih => rw [← Nat.add_assoc,acc_succ,ih,acc_succ,s.rest];ring
    intro j
    have h := p.square (i+j)
    rw [hq,← s.rest] at h
    linarith
  have hk : h ≤ K := by linarith [R.slack,R.pos]
  rcases s.credit with hr|⟨y,z,hz,hy,hy',hu,_⟩
  · subst r
    exact finish_small (r:=[]) (d:=[]) (by simpa using s.perm) s.left
      (by simpa using hk.trans hB) (by simpa using R.pos) hk
      (by simpa using ht) hc
  have hm := perm_mass hz v
  rw [mass_cons] at hm
  have hp := s.perm.trans (((hz.trans (List.perm_append_comm (l₁:=[y]) (l₂:=z))).append_left l).append_right ys)
  refine finish_small (r:=z) (d:=[y]) (by simpa only [List.append_nil,List.append_assoc] using hp)
    s.left hu (by simpa using hy') hk (ht.mono ?_) hc
  simp only [mass_cons,mass_nil]
  linarith
end Stage

end JointTenth.Sort

end
end

section
open WangS1.Split
open scoped Classical
noncomputable section
namespace JointTenth.Sort

variable {α : Type*} {v : α → ℝ} {xs ys zs l r d : List α} {h K L A B : ℝ}

variable {i : ℕ} {x : α}

namespace Stage

lemma pair (s : Stage v xs A B h K i l r (x::ys)) (p : Profile v xs (A+B) K)
    (R : Range (A+B) h K) (hx : K-h < v x) (hr : mass v r + v x ≤ B)
    {z : α} (hz : r.Perm (z::zs)) (hb : K-h < v z) (ha : v z + v x ≤ K) :
    Partition v xs A B h K := by
  have hm := perm_mass hz v
  rw [mass_cons] at hm
  have hp := s.perm.trans (((hz.trans (List.perm_append_comm
    (l₁:=[z]) (l₂:=zs))).append_left l).append_right (x::ys))
  refine reserve (ys:=ys) (r:=zs) (d:=[z,x])
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hp) s.left
    (by simp only [mass_cons,mass_nil];linarith) (by simpa using ha)
    ?_ (Or.inl (by simp only [mass_cons,mass_nil];linarith [R.slack]))
  apply room_of_prefix
  intro j
  have he (j : ℕ) :
      acc v xs (i+1+j) = mass v l + mass v r + v x + acc v ys j := by
    induction j with
    | zero => rw [Nat.add_zero,acc_zero,acc_succ,s.used,s.here];ring
    | succ j ih => rw [← Nat.add_assoc,acc_succ,ih,acc_succ,s.step];ring
  have hh := p.square (i+1+j)
  rw [he,← s.step] at hh
  simp only [mass_cons,mass_nil]
  linarith

lemma next (s : Stage v xs A B h K i l r (x::ys)) (p : Profile v xs (A+B) K)
    (R : Range (A+B) h K) (hB : K ≤ B) (ht : term v xs 0 ≤ h)
    (hx : K-h < v x) (hl : A < mass v l + v x) (hn : ¬Partition v xs A B h K) :
    Stage v xs A B h K (i+1) l (x::r) ys := by
  have hp := p.square i
  rw [s.used,← s.here] at hp
  have hu : v x ≤ h := s.here.trans_le ((p.order (Nat.zero_le _)).trans ht)
  have hr : mass v r + v x ≤ B := by linarith
  have large {z : α} {zs : List α} (hz : r.Perm (z::zs)) (hb : K-h < v z) :
      K < v z + v x := lt_of_not_ge fun ha => hn (s.pair p R hx hr hz hb ha)
  apply s.leave hx hr
  rcases s.credit with h₀|⟨y,z,hz,hy,hy',hc,hu'⟩
  · subst r
    exact ⟨x,[],List.Perm.refl _,hx,hu,by rw [mass_nil];linarith [R.slack,R.pos],by linarith⟩
  have he : mass v r = v y + mass v z := by rw [perm_mass hz,mass_cons]
  refine ⟨y,x::z,(hz.cons x).trans (List.Perm.swap ..),hy,hy',?_,hu'⟩
  rw [mass_cons]
  have hxy := large hz hy
  rcases s.latest with h|h|⟨a,b,hab,ha,ha'⟩
  · rw [h] at hz
    have := hz.length_eq; simp at this
  · linarith
  have hax := large hab ha'
  rw [ha,s.here] at hax
  have ho := p.prior R ht hax
  rw [s.used,← s.here] at ho
  rcases ho with h|h <;> linarith [R.slack,R.pos]

lemma finish (p : Profile v xs (A+B) K) (R : Range (A+B) h K) (hB : K ≤ B)
    (ht : term v xs 0 ≤ h) (s : Stage v xs A B h K i l r ys) :
    Partition v xs A B h K := by
  induction ys generalizing i l r with
  | nil => exact s.done p R hB (by simp)
  | cons x ys ih =>
    by_cases hx : v x ≤ K-h
    · refine s.done p R hB ?_
      intro y hy
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hy
      rw [← term_eq (v:=v) hj,s.rest]
      exact ⟨p.pos _,(p.order (Nat.le_add_right _ _)).trans (s.here.ge.trans hx)⟩
    by_cases hu : mass v l + v x ≤ A
    · exact ih (s.take R (lt_of_not_ge hx) hu)
    by_contra hn
    exact hn (ih (s.next p R hB ht (lt_of_not_ge hx) (lt_of_not_ge hu) hn))
end Stage

end JointTenth.Sort

end
end

section
open WangS1.Split
open scoped Classical
noncomputable section
namespace JointTenth.Sort

variable {α : Type*} {v : α → ℝ} {xs ys zs l r d : List α} {h K L A B : ℝ}

theorem Profile.pack (p : Profile v xs (A+B) K) (R : Range (A+B) h K)
    (ha : 0 ≤ A) (hb : h ≤ B) : Partition v xs A B h K := by
  by_cases he : B ≤ K
  · exact trivial_partition p.room ha (R.pos.trans hb) hb he
  have hB := (lt_of_not_ge he).le
  by_cases ht : term v xs 0 ≤ h
  · refine Stage.finish (i:=0) (l:=[]) (r:=[]) (ys:=xs) p R hB ht ?_
    exact ⟨by simp,by simpa,by simpa using R.pos.trans hb,by simp,
      fun j => by simp,Or.inl rfl,Or.inl rfl⟩
  cases xs with
  | nil => exact (ht (by simpa [term] using R.pos)).elim
  | cons x xs =>
    have hh : h ≤ v x := by simpa [term] using (lt_of_not_ge ht).le
    have hv : v x ≤ K := by simpa [term] using p.cap 0
    have hs := p.room
    rw [Room] at hs
    exact reserve (l:=[]) (r:=[]) (d:=[x]) (ys:=xs) (by simp) (by simpa)
      (by simpa using hv.trans hB) (by simpa using hv)
      (by simpa using hs.2) (Or.inl (by simpa using hh))

/-! The larger last-factor budget for the upper weight permits a
different cubic constraint for its fourth stage. -/

def level (upper : Bool) : ℝ := if upper then 5676/10000 else 571/1000
def top (upper : Bool) : ℝ := level upper + 5/100000
def last (upper : Bool) : ℝ := if upper then 22725/100000 else 2135/10000
def need (upper : Bool) : ℝ := 2*top upper - 1 + 1/10000
def left (ν : ℝ) : ℝ := ν - 3/100000
def right (upper : Bool) (ν : ℝ) : ℝ := top upper - ν
def capacity (upper : Bool) : ℝ := level upper + 2/100000

lemma total (u : Bool) (ν : ℝ) : left ν + right u ν = capacity u := by
  unfold left right top capacity
  ring

lemma parameters (u : Bool) : Range (capacity u) (need u) (last u) := by
  cases u <;> constructor <;> norm_num [capacity,need,last,top,level]

theorem partition (u : Bool) {ν : ℝ} (hl : 8/100 ≤ ν) (hu : ν ≤ 4286/10000)
    (hp : Profile v xs (capacity u) (last u)) :
    ∃ l r d : List α, xs.Perm (l ++ r ++ d) ∧ mass v l ≤ left ν ∧
      mass v r + mass v d ≤ right u ν ∧
      mass v r + mass v d/2 ≤ 49995/100000-ν ∧ mass v d ≤ last u := by
  have hB : need u ≤ right u ν := by
    cases u <;> norm_num [need,right,top,level] <;> linarith
  have hp' := parameters u
  rw [← total u ν] at hp hp'
  obtain ⟨l,r,d,hp,ha,hb,hc,hd⟩ := hp.pack hp' (by unfold left;linarith) hB
  exact ⟨l,r,d,hp,ha,hb,by unfold right need at hc;linarith,hd⟩

lemma third_upper (p : Antitone (term v xs))
    (h : acc v xs 2 + 3*term v xs 2 ≤ capacity true) :
    2 * term v xs 2 ≤ last true := by
  rw [acc_succ 1,acc_succ 0,acc_zero] at h
  norm_num [capacity,level,last] at h ⊢
  linarith [p (by decide : 0 ≤ 2),p (by decide : 1 ≤ 2)]

end JointTenth.Sort

end
end

section
/-!
Adapted from WangS1.Split and WangS1.Split565 in Goldbach-Proofs,
PortWangSieveS1BaseCountLowerPremise and WeakChenLi2026S1SieveLower,
commit d4e785c37e7733e64e175f86b07156eb324f7f0f, Apache-2.0.
-/

open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (term acc term_eq term_nil acc_zero acc_succ acc_fin term_out term_fin
  initial mem_initial mass)
open scoped Classical
noncomputable section
namespace JointTenth.Sort

def bin (k p : ℕ) : ℝ :=
  min (201/1000) (((Nat.log 2 p + 1 : ℕ) : ℝ) / (k : ℝ))

def tagWeight (k j : ℕ) : ℝ :=
  min (201/1000) (((j+1 : ℕ) : ℝ) / (k : ℝ))

variable {r k D : ℕ} {x : Fin r → ℕ} {v : Fin r → ℝ}

theorem bin_nonneg (k p : ℕ) : 0 ≤ bin k p :=
  le_min (by norm_num) (by positivity)

theorem bin_le (k p : ℕ) : bin k p ≤ 201/1000 := min_le_left _ _

theorem bin_mono (k : ℕ) : Monotone (bin k) := by
  intro p q hp
  unfold bin
  exact min_le_min le_rfl (div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hp)) (by positivity))

theorem bin_covers {p : ℕ} (hk : 0 < k)
    (hp : (p:ℝ) ≤ (2^k : ℝ) ^ (201/1000 : ℝ)) :
    (p:ℝ) ≤ (2^k : ℝ) ^ bin k p := by
  unfold bin
  rcases min_choice (201/1000 : ℝ) (((Nat.log 2 p + 1 : ℕ) : ℝ) / k) with h | h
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
    (min_le_right (201/1000 : ℝ) (((Nat.log 2 p + 1 : ℕ) : ℝ) / (k:ℝ)))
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

variable {P : Finset ℕ} {j : Fin r → ℕ}
theorem weight_eq (hx : x ∈ Fintype.piFinset (fun i => primeBin P (j i))) :
    (fun i => bin k (x i)) = (fun i => tagWeight k (j i)) := by
  funext i
  have hh := (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).2
  rw [bin,tagWeight,hh]

end JointTenth.Sort

end
end

section
open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (term acc term_eq term_nil acc_zero acc_succ acc_fin term_out term_fin
  initial mem_initial mass)
open scoped Classical
noncomputable section
namespace JointTenth.Sort

/-! Both signs of the Rosser constraint. The bin rounding is paid for
once per factor. -/

def marked (u : Bool) (i : ℕ) : Prop := if u then ¬Even (i+1) else Even (i+1)

lemma prior_marked {u : Bool} {i : ℕ} (h : ¬marked u (i+1)) : marked u i := by
  cases u <;> simp only [marked,Bool.false_eq_true,ite_false,ite_true,← Nat.not_odd_iff_even,
    Nat.odd_add_one] at h ⊢ <;> aesop

variable {r k D : ℕ} {x : Fin r → ℕ} {v : Fin r → ℝ} {u : Bool}

lemma make_profile (hpos : ∀ i : ℕ, 0 ≤ term v (List.finRange r) i)
    (hcap : ∀ i : ℕ, term v (List.finRange r) i ≤ 201/1000)
    (hm : Antitone (term v (List.finRange r)))
    (hc : ∀ i : ℕ, i < r → marked u i →
      acc v (List.finRange r) i + 3 * term v (List.finRange r) i ≤ capacity u) :
    Profile v (List.finRange r) (capacity u) (last u) := by
  have hs (i : ℕ) :
      acc v (List.finRange r) i + 2 * term v (List.finRange r) i ≤ capacity u := by
    induction i with
    | zero =>
      rw [acc_zero]
      cases u <;> norm_num [capacity,level] <;> linarith [hcap 0]
    | succ i ih =>
      by_cases h : i+1 < r
      · by_cases he : marked u (i+1)
        · linarith [hc _ h he,hpos (i+1)]
        rw [acc_succ]
        linarith [hc i (by omega) (prior_marked he),hm (Nat.le_succ i)]
      rw [term_out (le_of_not_gt h),acc_succ]
      linarith [hpos i]
  have ht (i : ℕ) (hi : marked u i) :
      acc v (List.finRange r) i + 3 * term v (List.finRange r) i ≤ capacity u := by
    by_cases h : i < r
    · exact hc i h hi
    have hh := hs i
    rw [term_out (le_of_not_gt h)] at hh ⊢
    linarith
  refine ⟨hpos,fun i => (hcap i).trans (by cases u <;> norm_num [last]),hm,hs,?_⟩
  cases u
  · exact Or.inr (ht 3 (by norm_num [marked]))
  · exact Or.inl (third_upper hm (ht 2 (by norm_num [marked])))

lemma bin_profile (hk : (r+2)*100000 ≤ k) (hp : ∀ j, 0 < x j)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^(level u+1/100000)) (h : tupleRosserCut D u x) :
    Profile (fun j => bin k (x j)) (List.finRange r) (capacity u) (last u) := by
  have hpos (i : ℕ) : 0 ≤ term (fun j => bin k (x j)) (List.finRange r) i := by
    by_cases hi : i < r
    · rw [term_fin hi]; exact bin_nonneg _ _
    rw [term_out (le_of_not_gt hi)]
  apply make_profile hpos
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
  intro i hi ho
  let j : Fin r := ⟨i,hi⟩
  have hj := h.2.2 j ho
  have he : Iic j = initial r (i+1) := by
    ext t
    rw [mem_Iic,mem_initial]
    exact (Nat.lt_succ_iff (m := t.val) (n := i)).symm
  rw [he] at hj
  have h₀ := prefix_log_bound hk hp hD _ _ hj
  rw [← acc_fin (show i+1 ≤ r by omega),acc_succ,term_fin hi] at h₀
  rw [term_fin hi]
  change acc _ _ _ + 3 * bin k (x j) ≤ _
  unfold capacity
  linarith

end JointTenth.Sort

end
end

section
/-!
Adapted from WangS1.Split and WangS1.Split565 in Goldbach-Proofs,
PortWangSieveS1BaseCountLowerPremise and WeakChenLi2026S1SieveLower,
commit d4e785c37e7733e64e175f86b07156eb324f7f0f, Apache-2.0.
-/

open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (term acc term_eq term_nil acc_zero acc_succ acc_fin term_out term_fin
  initial mem_initial mass)
open scoped Classical
noncomputable section
namespace JointTenth.Sort

open WangS1.Split (Choice signed signed_le Bounded Length Rough size_mul divide_right
  Rows support_iff Grid fourier_tuple coord output conv_apply_real
  coord_zero coord_le expand_coord rough_one length_one one_value split_mul cost liftSeed)
variable {u : Bool}
variable {r k D R : ℕ} {P : Finset ℕ} {x j : Fin r → ℕ} {ν η : ℝ}

structure Frame (u : Bool) (k Pₗ : ℕ) (P : Finset ℕ) : Prop where
  level₂ : 2 ≤ Pₗ
  cost : (Pₗ : ℝ) ≤ (2^k:ℝ)^(level u+1/100000)
  level_cap : Pₗ ≤ 2^k
  prime : ∀ p ∈ P, p.Prime
  cap : ∀ p ∈ P, (p : ℝ) ≤ (2^k : ℝ)^(201/1000 : ℝ)
  cap' : ∀ p ∈ P, p ≤ 2^k

def boxes (u : Bool) (k D r : ℕ) (P : Finset ℕ) :=
  boxProfiles P (2^k) r D u

def selected (u : Bool) (k D r : ℕ) (P : Finset ℕ) (d : ℕ) :=
  ∑ j ∈ boxes u k D r P, rosserBoxCount P j D u d

theorem frame_profile (f : Frame u k D P) (hk : (r+2)*100000 ≤ k)
    (hx : x ∈ Fintype.piFinset (fun i => primeBin P (j i))) (ht : tupleRosserCut D u x) :
    Profile (fun i => tagWeight k (j i)) (List.finRange r) (capacity u) (last u) := by
  rw [← weight_eq hx]
  exact bin_profile hk (fun i =>
    (f.prime _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1).pos) f.cost ht

theorem selected_eq (f : Frame u k D P) (r d : ℕ) :
    selected u k D r P d = rosserDegreeCount P r D u d := by
  rw [selected,boxes,rosserDegreeCount,rosser_group_by_bins P (2^k) r D d u f.cap']

theorem rank_expansion (f : Frame u k D P)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k : ℕ) : ℝ)^η ≤ p) (d : ℕ) :
    rosserArithmeticWeight P D u d =
      ∑ r : Fin (R+1), (-1:ℝ) ^ r.val * (selected u k D r.val P d).re := by
  simp_rw [fun r => selected_eq f r d]
  simp_rw [← rosser_degree_eq_count P D _ d u f.prime]
  change mainRosser P D u d = _
  by_cases hd : rosserPermitted P D u d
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

theorem rows_of_bin (f : Frame u k D P) (hk : 0 < k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k)) {g : Fin r → ArithmeticFunction ℂ}
    (hg : ∀ i n, ‖g i n‖ ≤ 1 ∧ (g i n ≠ 0 → n ∈ primeBin P (j i))) :
    Rows k (fun i => tagWeight k (j i)) g := by
  refine ⟨fun i n => (hg i n).1,?_,?_⟩
  · intro i n hn
    obtain ⟨hp,he⟩ := mem_filter.mp ((hg i n).2 hn)
    have hh := bin_covers hk (f.cap n hp)
    rw [bin,he] at hh
    exact hh
  intro i n hn
  have hm := (mem_filter.mp ((hg i n).2 hn)).1
  have hp := f.prime _ hm
  refine support_iff.mpr ⟨hp.pos,?_⟩
  intro a ha h
  rw [(Nat.prime_dvd_prime_iff_eq ha hp).mp h]
  exact hrough _ hm

theorem fourier (f : Frame u k D P) (j : Fin r → ℕ) :
    ∃ (w : Grid k r → ℂ) (g : Grid k r → Fin r → ArithmeticFunction ℂ),
      (∑ a, ‖w a‖) ≤ (3 + 2 * Real.log (rosserGridModulus (2^k) r)) ^ Fintype.card (RosserRow r) ∧
      (∀ a i n, ‖g a i n‖ ≤ 1 ∧ (g a i n ≠ 0 → n ∈ primeBin P (j i))) ∧
      ∀ d, rosserBoxCount P j D u d = ∑ a, w a * (∏ i, g a i) d :=
  fourier_tuple f.level₂ f.level_cap f.prime f.cap' u j

end JointTenth.Sort

end
end
