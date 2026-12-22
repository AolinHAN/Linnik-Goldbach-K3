import K3.Quadrature.Cubature

/-! # From packed convolutions to sums over the section -/

section
/-! Support and size of the vectors entering a convolution. A
drop of p fields corresponds to subtracting the lower endpoint
from each grid index. -/
open Finset
namespace K3.Gram.Grid

structure Rep (x : ℕ) (f : Vector) (b : ℕ) : Prop where
  code : x = pack 800 f
  bound : ∀ i < 800, f i < 2^b

def after (f : Vector) (p i : ℕ) := if p+i < 800 then f (p+i) else 0

variable {x y z b c d i : ℕ} {f g h : Vector}

theorem Rep.weak (hx : Rep x f b) : Bounded f b := fun i hi => (hx.bound i hi).le

theorem Rep.small (hx : Rep x f b) (hb : b ≤ 160) (i : ℕ) (hi : i < 800) :
    f i < radix := (hx.bound i hi).trans_le (Nat.pow_le_pow_right (by decide) hb)

theorem Rep.entry (hx : Rep x f b) (hb : b ≤ 160) (hi : i < 800) :
    field x i = f i := by
  rw [hx.code,field_pack (hx.small hb) hi]

theorem Rep.truncated (hx : Rep x f b) (hb : b ≤ 160) : x < radix^800 :=
  hx.code.trans_lt (pack_lt (hx.small hb))

theorem field_drop (x p i : ℕ) : field (drop x p) i = field x (p+i) := by
  rw [drop,field_eq,field_eq,Nat.shiftRight_eq_div_pow,pow_mul,radix,
    Nat.div_div_eq_div_mul,pow_add]

set_option exponentiation.threshold 1024 in
theorem Rep.drop (hx : Rep x f b) (hb : b ≤ 160) (p : ℕ) :
    Rep (Grid.drop x p) (after f p) b := by
  constructor
  · apply eq_pack (v:=Grid.drop x p) ((Nat.shiftRight_le _ _).trans_lt (hx.truncated hb))
    intro i _
    rw [field_drop,after]
    split
    · next hi => exact hx.entry hb hi
    · next hi =>
      have h := (hx.truncated hb).trans_le (Nat.pow_le_pow_right radix_pos (le_of_not_gt hi))
      rw [field_eq,Nat.div_eq_of_lt h,Nat.zero_mod]
  · intro i _
    rw [after]
    split
    · next hi => exact hx.bound _ hi
    · positivity

theorem Rep.blend (hx : Rep x f b) (hb : b ≤ 80) (hy : Rep y g 22) :
    Rep (Grid.blend x y) (fun i => f i*g i) (b+22) := by
  have hb' : b ≤ 160 := by omega
  have h (i : ℕ) (hi : i < 800) : field x i < 2^80 := by
    rw [hx.entry hb' hi]
    exact (hx.bound _ hi).trans_le (Nat.pow_le_pow_right (by decide) hb)
  have h' (i : ℕ) (hi : i < 800) : field y i < 2^22 := by
    rw [hy.entry (by decide) hi];exact hy.bound _ hi
  constructor
  · rw [blend_eq h h']
    refine sum_congr rfl fun i hi => ?_
    dsimp only
    rw [hx.entry hb' (mem_range.mp hi),hy.entry (by decide) (mem_range.mp hi)]
  · intro i hi
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (hx.bound _ hi) (hy.bound _ hi)

theorem Rep.triple (hx : Rep x f b) (hy : Rep y g c) (hz : Rep z h d)
    (hs : b+c+d ≤ 135) (hi : i < 800) :
    field (x*y*z) i = Grid.triple f g h i := by
  rw [hx.code,hy.code,hz.code]
  exact convolution hx.weak hy.weak hz.weak hs hi

theorem close_product (x y i : ℕ) :
    field (x * take y (i+1)) i = field (x*y) i := by
  rw [take,Nat.and_two_pow_sub_one_eq_mod,pow_mul,field_eq,field_eq,radix,
    ← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,pow_succ,Nat.mul_mod_mod]

theorem Rep.pair (hx : Rep x f b) (hy : Rep y g c) (hs : b+c ≤ 135) (hi : i < 800) :
    field (x*y) i = ∑ j ∈ range 800, if j ≤ i then f j*g (i-j) else 0 := by
  let h := fun k : ℕ => if k=0 then 1 else 0
  have h0 : Bounded h 0 := by intro k _;unfold h;split <;> decide
  have he : pack 800 h = 1 := by simp [pack,h,ite_mul]
  rw [hx.code,hy.code,← mul_one (pack 800 f * pack 800 g),← he,
    convolution hx.weak hy.weak h0 (by omega) hi]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ≤ i
  · rw [ite_eq_left hj,sum_eq_single_of_mem (i-j) (mem_range.mpr (by omega))]
    · simp [h,Nat.add_sub_of_le hj]
    · intro k _ hk
      unfold h
      split_ifs <;> omega
  · rw [ite_eq_right hj]
    exact sum_eq_zero fun k _ => ite_eq_right (by omega)

end K3.Gram.Grid
end

section
/-! Connect the two compressed score vectors to the coefficients
used in the divisor sum. -/
open Finset
namespace K3.Gram.Grid

theorem compress_eq (n : ℕ) (f : Vector) : Mask.Exact.compress n 160 f = pack n f := by
  have ht (k x : ℕ) :
      (List.range k).foldr (fun i a => (a <<< 160) + f i) x = pack k f + x*radix^k := by
    induction k generalizing x with
    | zero => simp [pack]
    | succ k ih =>
      rw [List.range_succ,List.foldr_append]
      simp only [List.foldr_cons,List.foldr_nil]
      rw [ih,Nat.shiftLeft_eq,pack,pack,sum_range_succ,radix]
      ring
  simpa only [Mask.Exact.compress,zero_mul,add_zero] using (ht n 0)

def prepared (i : ℕ) : Prop :=
  scoreData i = (firstRow i,reverseRow i)

noncomputable def good (i : ℕ) := scoreData i == (firstRow i,reverseRow i)

theorem prepared_eq {i : ℕ} (h : good i = true) : prepared i := eq_of_beq h

theorem c_bound (i j : ℕ) : cNum i j < 2^22 := by
  rw [cNum]
  split
  · exact Nat.mod_lt _ (by decide)
  · decide

theorem c_end {i j : ℕ} (h : hNum i ≤ j) : cNum i j = 0 := ite_eq_right h.not_gt

theorem h_range {i : ℕ} (hi : i < 104) : hNum i < 800 := by
  unfold hNum tNum
  omega

theorem first_rep {i : ℕ} (h : prepared i) : Rep (scoreData i).1 (cNum i) 22 := by
  unfold prepared at h
  rw [congrArg Prod.fst h]
  constructor
  · dsimp only [firstRow,reverseRow]
    exact compress_eq 800 (cNum i)
  · exact fun k _ => c_bound i k

theorem reverse_rep {i : ℕ} (h : prepared i) :
    Rep (scoreData i).2 (fun j => cNum i (799-j)) 22 := by
  unfold prepared at h
  rw [congrArg Prod.snd h]
  constructor
  · dsimp only [firstRow,reverseRow]
    exact compress_eq 800 (fun j => cNum i (799-j))
  · exact fun k _ => c_bound i (799-k)

theorem score_shift {i : ℕ} (hi : i < 104) (h : prepared i) (p : ℕ) :
    Rep (drop (scoreData i).1 p) (fun k => cNum i (p+k)) 22 := by
  have he : after (cNum i) p = fun k => cNum i (p+k) := by
    funext k
    unfold after
    split
    · rfl
    · exact (c_end (by have := h_range hi;omega)).symm
  rw [← he]
  exact (first_rep h).drop (by decide) _

theorem unit_rep (p : ℕ) :
    Rep (unitRow p) (fun i => if p+i < 800 then 1 else 0) 30 := by
  constructor
  · rw [unitRow,← one_mul (ones _),← pack_const]
    unfold pack
    refine (sum_congr rfl (g:=fun i => (if p+i < 800 then 1 else 0) * radix^i)
      (fun k hk => ?_)).trans (sum_subset (range_mono (Nat.sub_le 800 p)) ?_)
    · rw [ite_eq_left (by have := mem_range.mp hk;omega)]
    · intro k hk hv
      rw [mem_range] at hv
      rw [ite_eq_right (by omega),zero_mul]
  · intros
    split <;> decide

end K3.Gram.Grid
end

section
/-! A coefficient of a product is a sum over ordered compositions.
The same compositions index the cells meeting the section. -/
open Finset
namespace K3.Gram.Grid

abbrev Tuple (k : ℕ) := Fin k → ℕ
def box (k : ℕ) := Fintype.piFinset (fun _ : Fin k => range 800)
def entries (k N : ℕ) := (box k).filter (fun b => ∑ j, b j = N)

variable {k N : ℕ}

theorem in_box {b : Tuple k} : b ∈ box k ↔ ∀ j, b j < 800 := by
  simp [box,Fintype.mem_piFinset]

theorem in_entries {b : Tuple k} : b ∈ entries k N ↔ (∀ j, b j < 800) ∧ ∑ j, b j = N := by
  rw [entries,mem_filter,in_box]

section
variable {R : Type*} [AddCommMonoid R]

set_option maxRecDepth 4096 in
theorem sum_box (f : Tuple (k+1) → R) :
    ∑ b ∈ box (k+1), f b = ∑ j ∈ range 800, ∑ b ∈ box k, f (Fin.cons j b) := by
  rw [← sum_product']
  refine sum_bij' (fun b _ => (b 0,Fin.tail b)) (fun b _ => Fin.cons b.1 b.2)
    (fun b hb => ?_) (fun b hb => ?_) (fun b _ => ?_) (fun b _ => ?_) (fun b _ => ?_)
  · rw [mem_product,mem_range,in_box]
    rw [in_box] at hb
    exact ⟨hb _,fun j => hb j.succ⟩
  · rw [mem_product,mem_range,in_box] at hb
    rw [in_box]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using hb.1
    · simpa only [Fin.cons_succ] using hb.2 j
  · exact Fin.cons_self_tail b
  · simp
  · rw [Fin.cons_self_tail]

theorem sum_entries (f : Tuple (k+1) → R) :
    ∑ b ∈ entries (k+1) N, f b =
      ∑ j ∈ range 800, if j ≤ N then ∑ b ∈ entries k (N-j), f (Fin.cons j b) else 0 := by
  rw [entries,sum_filter,sum_box]
  refine sum_congr rfl fun j hj => ?_
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  by_cases h : j ≤ N
  · rw [ite_eq_left h,entries,sum_filter]
    exact sum_congr rfl fun b _ => by
      simp only [show (j + ∑ x, b x = N) ↔ ∑ x, b x = N-j by omega]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun b _ => ite_eq_right (by omega)

theorem sum_one_entry (h : N < 800) (f : Tuple 1 → R) :
    ∑ b ∈ entries 1 N, f b = f ![N] := by
  have he : entries 1 N = {![N]} := by
    ext b
    rw [in_entries,mem_singleton]
    simp [Fin.forall_fin_one,funext_iff];omega
  rw [he,sum_singleton]

end
end K3.Gram.Grid
end

section
open Finset
namespace K3.Gram.Grid

variable {N x y z : ℕ} {f g h : Vector}

theorem pair_section {b c : ℕ} (hx : Rep x f b) (hy : Rep y g c)
    (hs : b+c ≤ 135) (hn : N < 800) :
    field (x*y) N = ∑ j ∈ entries 2 N, f (j 0)*g (j 1) := by
  rw [hx.pair hy hs hn,sum_entries]
  refine sum_congr rfl fun j _ => ?_
  split
  · rw [sum_one_entry (by omega)]
    rfl
  · rfl

theorem triple_section {b c d : ℕ} (hx : Rep x f b) (hy : Rep y g c) (hz : Rep z h d)
    (hs : b+c+d ≤ 135) (hn : N < 800) :
    field (x*y*z) N = ∑ j ∈ entries 3 N, f (j 0)*g (j 1)*h (j 2) := by
  rw [hx.triple hy hz hs hn,triple,sum_entries]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ≤ N
  · rw [ite_eq_left hj,sum_entries]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k ≤ N-j
    · rw [ite_eq_left (by omega),ite_eq_left hk,sum_one_entry (by omega),
        show N-j-k=N-(j+k) by omega]
      rfl
    · rw [ite_eq_right (by omega),ite_eq_right hk]
  · rw [ite_eq_right hj]
    exact sum_eq_zero fun k _ => ite_eq_right (by omega)

theorem sum_index (f : ℕ → ℕ) (n : ℕ) : indexSum f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [indexSum]
  | succ n ih => rw [indexSum,sum_range_succ,ih]

theorem valid_lt {p n a : ℕ} (hp : 0 < p) : lastN p n a < 800 := by
  have he : 0 < (n+1)*p := by positivity
  unfold lastN
  omega

end K3.Gram.Grid
end

section
/-! The support cut in the last convolution is exact. Once one
of the two translated scores vanishes, every term is zero. -/
open Finset
namespace K3.Gram.Grid

variable {i p a A X Y Z : ℕ} {f g h w : Vector}

def termFour (i p a : ℕ) (f g h w : Vector) (j : Tuple 4) :=
  f (j 0) * ((g (j 1)*cNum i (2*p+j 0+axisX a+j 1))*
    (h (j 2)*cNum i (2*p+j 0+axisY a+j 2))*w (j 3))

theorem term_zero {b : ℕ} (h₁ : span i p a ≤ b) (h₂ : b ≤ lastN p 3 a) (j : Tuple 3) :
    termFour i p a f g h w (Fin.cons b j) = 0 := by
  unfold span at h₁
  have he : hNum i ≤ 2*p+b+axisX a+j 0 ∨ hNum i ≤ 2*p+b+axisY a+j 1 := by omega
  change f b * (g (j 0)*cNum i (2*p+b+axisX a+j 0)*
    (h (j 1)*cNum i (2*p+b+axisY a+j 1))*w (j 2)) = _
  rcases he with hx|hy
  · simp only [c_end hx,mul_zero,zero_mul]
  · simp only [c_end hy,mul_zero,zero_mul]

theorem four_section (hi : i < 104) (hs : prepared i) (hp : 0 < p) (hv : validN p 3 a)
    (hA : Rep A f 30) (hX : Rep X g 30) (hY : Rep Y h 30) (hZ : Rep Z w 30) :
    fourSum i p a (scoreData i).1 A X Y Z =
      ∑ j ∈ entries 4 (lastN p 3 a), termFour i p a f g h w j := by
  have hn : lastN p 3 a < 800 := valid_lt hp
  rw [fourSum,ite_eq_left hv,sum_index,sum_entries]
  refine (sum_congr rfl (g:=fun b =>
      if b ≤ lastN p 3 a then
        ∑ j ∈ entries 3 (lastN p 3 a-b), termFour i p a f g h w (Fin.cons b j) else 0)
    (fun b hb => ?_)).trans (sum_subset (range_mono (by unfold span;omega)) ?_)
  · rw [mem_range] at hb
    have ht : b ≤ lastN p 3 a := by unfold span at hb;omega
    rw [ite_eq_left ht,innerTerm]
    rw [close_product,hA.entry (by decide) (by omega),triple_section
      (hX.blend (by decide) (score_shift hi hs _))
      (hY.blend (by decide) (score_shift hi hs _)) hZ (by decide) (by omega),mul_sum]
    rfl
  · intro b hb h'
    rw [mem_range] at h'
    split
    · next ht => exact sum_eq_zero fun j _ => term_zero (le_of_not_gt h') ht j
    · rfl

end K3.Gram.Grid
end

section
/-! Six types of positive-dimensional sections. The two
subsets are interchangeable. Type 1 in dimensions 1 and 2
occurs twice, with an odd number of minus factors. -/
open Finset
namespace K3.Gram.Grid

def plus (n q j : ℕ) : Bool :=
  match n with
  | 1 => q == 2 || (q == 1 && j == 1)
  | 2 => j == 2 || (q == 1 && j == 0)
  | _ => j == 0 || j == n

def mult (mass : Bool) (q : ℕ) : ℤ := if q=1 then signed mass else 1

def cost (i p n a q : ℕ) (b : Tuple (n+1)) : ℕ :=
  let x := p+b 0
  let y := p+b (Fin.ofNat _ 1)
  let z := p+b (Fin.ofNat _ 2)
  match n with
  | 1 => cNum i x * cNum i (if q=0 then y else if q=1 then 0 else x)
  | 2 => cNum i x * cNum i (if q=0 then y else 799-z)
  | _ => cNum i (x+y+axisX a) * cNum i (x+z+axisY a)

abbrev ArrayN := Bool → ℕ → Vector

def atomic (i p n a q : ℕ) (U : ArrayN) (b : Tuple (n+1)) :=
  cost i p n a q b * ∏ j : Fin (n+1), U (plus n q j) j (b j)

def faces (p n a : ℕ) :=
  if validN p n a then entries (n+1) (lastN p n a) else ∅

def discrete (i p n a : ℕ) (mass : Bool) (U : ArrayN) : ℤ :=
  ∑ q ∈ range (4-n), mult mass q *
    ∑ b ∈ faces p n a, (atomic i p n a q U b:ℤ)

def vector (P M : Values) (s : Bool) := if s then P else M
def Fits (P M : Values) (r : ℕ → Node) (U : ArrayN) (n : ℕ) :=
  ∀ s, ∀ j ≤ n, Rep (vector P M s (r j)) (U s j) 30

theorem mem_faces {p n a : ℕ} {b : Tuple (n+1)} :
    b ∈ faces p n a ↔ (n+1)*p + carry n a + ∑ j, b j = 800 := by
  unfold faces
  split
  · next hv =>
    rw [in_entries]
    unfold validN at hv
    unfold lastN
    refine ⟨fun h => by omega,fun h => ⟨fun j => ?_,by omega⟩⟩
    have he := single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have hc : 0 < carry n a := by unfold carry;split_ifs <;> omega
    omega
  · next hv => unfold validN at hv;simp only [notMem_empty, false_iff];omega

theorem faces_lt {p n a : ℕ} {b : Tuple (n+1)} (hb : b ∈ faces p n a) (j : Fin (n+1)) :
    p + b j < 800 := by
  have he := single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hc : 0 < carry n a := by unfold carry;split_ifs <;> omega
  rw [mem_faces,add_mul,one_mul] at hb
  omega

end K3.Gram.Grid
end

section
open Finset
namespace K3.Gram.Grid

variable {i p a : ℕ} {P M : Values} {r : ℕ → Node} {U : ArrayN} {mass : Bool}


theorem Fits.pos {n : ℕ} (h : Fits P M r U n) (j : ℕ) (hj : j ≤ n) :
    Rep (P (r j)) (U true j) 30 := h true j hj

theorem Fits.neg {n : ℕ} (h : Fits P M r U n) (j : ℕ) (hj : j ≤ n) :
    Rep (M (r j)) (U false j) 30 := h false j hj

theorem cell_line (hi : i < 104) (hs : prepared i) (hp : 0 < p)
    (h : Fits P M r U 1) :
    cellScore i p 1 a (scoreData i) mass P M (r 0) (r 1) (r 2) (r 3) =
      discrete i p 1 a mass U := by
  have hc := score_shift hi hs p
  have hn : lastN p 1 a < 800 := valid_lt hp
  rw [cellScore,discrete]
  by_cases hv : validN p 1 a
  · rw [ite_eq_left hv,pair_section ((h.neg 0 (by decide)).blend (by decide) hc)
      ((h.neg 1 (by decide)).blend (by decide) hc) (by decide) hn,
      pair_section ((h.neg 0 (by decide)).blend (by decide) hc)
        (h.pos 1 (by decide)) (by decide) hn,
      pair_section (((h.pos 0 (by decide)).blend (by decide) hc).blend (by decide) hc)
        (h.pos 1 (by decide)) (by decide) hn]
    simp only [faces,hv,ite_true,show 4-1=3 by rfl,sum_range_succ,sum_range_zero,zero_add,
      mult,show ¬0=1 by decide,show ¬2=1 by decide,ite_false,one_mul,mul_sum,
      Nat.cast_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine sum_congr rfl fun b _ => ?_
      rw [atomic,Fin.prod_univ_two]
      change ((U false 0 (b 0)*_*(U false 1 (b 1)*_):ℕ):ℤ) =
        ((cNum i (p+b 0)*cNum i (p+b 1)*(U false 0 (b 0)*U false 1 (b 1)):ℕ):ℤ)
      rw [Nat.cast_inj]
      ring
    · refine sum_congr rfl fun b _ => ?_
      rw [atomic,Fin.prod_univ_two]
      change signed mass * _ = signed mass *
        ((cNum i (p+b 0)*cNum i 0*(U false 0 (b 0)*U true 1 (b 1)):ℕ):ℤ)
      apply congrArg (signed mass * ·)
      rw [Nat.cast_inj]
      ring
    · refine sum_congr rfl fun b _ => ?_
      rw [atomic,Fin.prod_univ_two]
      change _ =
        ((cNum i (p+b 0)*cNum i (p+b 0)*(U true 0 (b 0)*U true 1 (b 1)):ℕ):ℤ)
      rw [Nat.cast_inj]
      ring
  · simp only [faces,hv,ite_false,sum_empty,mul_zero,sum_const_zero]

end K3.Gram.Grid
end

section
open Finset
namespace K3.Gram.Grid

variable {i p a : ℕ} {P M : Values} {r : ℕ → Node} {U : ArrayN} {mass : Bool}


set_option maxRecDepth 12000 in
theorem cell_plane (hi : i < 104) (hs : prepared i) (hp : 0 < p)
    (h : Fits P M r U 2) :
    cellScore i p 2 a (scoreData i) mass P M (r 0) (r 1) (r 2) (r 3) =
      discrete i p 2 a mass U := by
  have hc := score_shift hi hs p
  have hr := (reverse_rep hs).drop (by decide) p
  have hn : lastN p 2 a < 800 := valid_lt hp
  rw [cellScore,discrete]
  by_cases hv : validN p 2 a
  · rw [ite_eq_left hv,triple_section ((h.neg 0 (by decide)).blend (by decide) hc)
      ((h.neg 1 (by decide)).blend (by decide) hc) (h.pos 2 (by decide)) (by decide) hn,
      triple_section ((h.pos 0 (by decide)).blend (by decide) hc) (h.neg 1 (by decide))
      ((h.pos 2 (by decide)).blend (by decide) hr) (by decide) hn]
    simp only [faces,hv,ite_true,show 4-2=2 by rfl,sum_range_succ,sum_range_zero,zero_add,
      mult,show ¬0=1 by decide,ite_false,one_mul,Nat.cast_sum]
    refine congrArg₂ (· + ·) ?_ (congrArg (signed mass * ·) ?_)
    · refine sum_congr rfl fun b _ => ?_
      rw [atomic,Fin.prod_univ_three,Nat.cast_inj]
      change _ = cNum i (p+b 0)*cNum i (p+b 1)*
        (U false 0 (b 0)*U false 1 (b 1)*U true 2 (b 2))
      ring
    · refine sum_congr rfl fun b hb => ?_
      have hb' : b ∈ faces p 2 a := by rwa [faces,ite_eq_left hv]
      rw [atomic,Fin.prod_univ_three,Nat.cast_inj,after,ite_eq_left (faces_lt hb' 2)]
      change _ = cNum i (p+b 0)*cNum i (799-(p+b 2))*
        (U true 0 (b 0)*U false 1 (b 1)*U true 2 (b 2))
      ring
  · simp only [faces,hv,ite_false,sum_empty,mul_zero,sum_const_zero]

theorem cell_three (hi : i < 104) (hs : prepared i) (hp : 0 < p)
    (h : Fits P M r U 3) :
    cellScore i p 3 a (scoreData i) mass P M (r 0) (r 1) (r 2) (r 3) =
      discrete i p 3 a mass U := by
  rw [cellScore,discrete]
  by_cases hv : validN p 3 a
  · rw [ite_eq_left hv,four_section hi hs hp hv (h.pos 0 (by decide)) (h.neg 1 (by decide))
      (h.neg 2 (by decide)) (h.pos 3 (by decide))]
    simp only [faces,hv,ite_true,show 4-3=1 by rfl,sum_range_succ,sum_range_zero,zero_add,
      mult,show ¬0=1 by decide,ite_false,one_mul,Nat.cast_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [atomic,Fin.prod_univ_four,Nat.cast_inj,termFour]
    change _ = cNum i (p+b 0+(p+b 1)+axisX a)*cNum i (p+b 0+(p+b 2)+axisY a)*
      (U true 0 (b 0)*U false 1 (b 1)*U false 2 (b 2)*U true 3 (b 3))
    rw [show 2*p+b 0+axisX a+b 1=p+b 0+(p+b 1)+axisX a by omega,
      show 2*p+b 0+axisY a+b 2=p+b 0+(p+b 2)+axisY a by omega]
    ring
  · simp only [faces,hv,ite_false,sum_empty,mul_zero,sum_const_zero]

theorem as_sum {n : ℕ} (hi : i < 104) (hs : prepared i) (hp : 0 < p)
    (hn : 1 ≤ n) (hn' : n ≤ 3) (h : Fits P M r U n) :
    cellScore i p n a (scoreData i) mass P M (r 0) (r 1) (r 2) (r 3) =
      discrete i p n a mass U := by
  interval_cases n
  · exact cell_line hi hs hp h
  · exact cell_plane hi hs hp h
  · exact cell_three hi hs hp h

end K3.Gram.Grid
end

section
/-! Recover each node sum, with the factors in the order of
the active coordinates. All factors here are magnitudes. -/
open Finset
namespace K3.Gram.Grid

def polarity (s : Bool) : ℤ := if s then 1 else -1
def pick (v w : Chart) (s : Bool) := if s then v else w
def mag (v w : Chart) (s : Bool) (x : ℕ) (r : Node) :=
  sample (polarity s) (coeff (pick v w s) x) r

def Evaluated (p : ℕ) (v w : Chart) :=
  Verified p 1 v ∧ Verified p (-1) w

variable {v w : Chart} {p i n a k : ℕ} {s : ℤ} {r : Node}

theorem Evaluated.verified (h : Evaluated p v w) (b : Bool) :
    Verified p (polarity b) (pick v w b) := by
  cases b
  · exact h.2
  · exact h.1

theorem Evaluated.pos (h : Evaluated p v w) : 0 < p :=
  lt_of_lt_of_le (by decide) h.1.min

theorem Verified.numbers (h : Verified p s v) (hr : Valid r) :
    Rep (Grid.numbers v p s r) (after (fun j => sample s (coeff v j) r) p) 30 :=
  Rep.drop ⟨h.packed_samples hr,fun _ hi => h.sample_lt hi hr⟩ (by decide) p

def nodeArray (v w : Chart) (p : ℕ) (r : ℕ → Node) : ArrayN :=
  fun b j => after (fun x => mag v w b x (r j)) p

theorem fits_node (h : Evaluated p v w) {r : ℕ → Node} (hr : ∀ j ≤ n, Valid (r j)) :
    Fits (numbers v p 1) (numbers w p (-1)) r (nodeArray v w p r) n := by
  intro b j hj
  cases b
  · exact h.2.numbers (hr j hj)
  · exact h.1.numbers (hr j hj)

def samplesAt (v w : Chart) (p n a k q : ℕ) (b : Tuple (n+1)) :=
  ∏ j : Fin (n+1), mag v w (plus n q j) (p+b j) (place n a k j)

theorem per_node (hi : i < 104) (hs : prepared i) (h : Evaluated p v w)
    (hn : 1 ≤ n) (hn' : n ≤ 3) (hr : ∀ j ≤ n, Valid (place n a k j)) :
    contribution i p n a k (scoreData i) (numbers v p 1) (numbers w p (-1)) =
      ∑ q ∈ range (4-n), mult false q *
        ∑ b ∈ faces p n a, ((cost i p n a q b * samplesAt v w p n a k q b:ℕ):ℤ) := by
  rw [contribution,as_sum hi hs h.pos hn hn' (fits_node h hr)]
  refine sum_congr rfl fun q _ => congrArg (mult false q * ·) (sum_congr rfl (fun b hb => ?_))
  rw [atomic]
  apply congrArg Nat.cast
  apply congrArg (cost i p n a q b * ·)
  exact prod_congr rfl fun j _ => ite_eq_left (faces_lt hb j)

theorem per_mass (hi : i < 104) (hs : prepared i) (hp : 0 < p)
    (hn : 1 ≤ n) (hn' : n ≤ 3) :
    cellScore i p n a (scoreData i) true (fun _ => unitRow p) (fun _ => unitRow p)
      (0,1) (0,1) (0,1) (0,1) =
      ∑ q ∈ range (4-n), mult true q * ∑ b ∈ faces p n a, (cost i p n a q b:ℤ) := by
  let U : ArrayN := fun _ _ j => if p+j < 800 then 1 else 0
  have hf : Fits (fun _ => unitRow p) (fun _ => unitRow p) (fun _ => (0,1)) U n := by
    intro b _ _
    cases b <;> exact unit_rep p
  rw [as_sum hi hs hp hn hn' hf]
  refine sum_congr rfl fun q _ => congrArg (mult true q * ·) (sum_congr rfl (fun b hb => ?_))
  rw [atomic,prod_eq_one (fun j _ => ite_eq_left (faces_lt hb j)),mul_one]

end K3.Gram.Grid
end

section
namespace K3.Gram.Grid

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem data : Mask.Exact.allBelow good 104 = true := by decide +kernel

theorem all_prepared {i : ℕ} (hi : i < 104) : prepared i :=
  prepared_eq (Mask.Exact.all_ok data hi)

end K3.Gram.Grid
end
