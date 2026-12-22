import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.WeightedDistribution
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MomentIndex
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MoveSigned

/- PackDefs -/
section

/-!
Three groups and a squarefree condition on the last group.
Adapted from WeakChenLi2026S2SieveLower.WeightedDistribution and
RoughSemiprimeJointTenth.WeightedDistribution (goldbach-proofs,
af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0).
-/

open Finset Wang2.Pack

noncomputable section
namespace BB.Pack

structure Limits (ν q w d : ℝ) : Prop where
  small : q ≤ ν - 0.00002
  span : w + d ≤ 0.59497 - ν
  near : 2*w + d ≤ 0.99984 - 2*ν
  dual : d + (ν - q)/2 ≤ 0.24692

def FloorBound (H : ℕ) (q : ℝ) (f : Weight) : Prop :=
  ∀ n, f n ≠ 0 → (H:ℝ)^q ≤ n

def Sq (d : Weight) : Prop := ∀ n, d n ≠ 0 → Squarefree n

def Simple (k J : ℕ) (ν : ℝ) (z : Weight) : Prop :=
  ∃ (f b c : Weight) (q w d : ℝ), Limits ν q w d ∧
    Small J f ∧ Small J b ∧ Small J c ∧
    Capped (2^k) (q + 1/100000) f ∧ FloorBound (2^k) (q - 1/100000) f ∧
    Capped (2^k) w b ∧ Capped (2^k) d c ∧
    Rough (2^k) b ∧ Rough (2^k) c ∧ Sq c ∧ z = f*(b*c)

structure Packet (H L J : ℕ) (ν : ℝ) (f b c : Weight) : Prop where
  sizes : ∃ q w d : ℝ, Limits ν q w d ∧
    Small J f ∧ Unit L f ∧ Capped H (q + 1/100000) f ∧ FloorBound H (q - 1/100000) f ∧
    Atom H L J w b ∧ Atom H L J d c ∧ Sq c

def Expansion (k J : ℕ) (ν : ℝ) (c : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ (N : ℕ) (b : Fin N → ℝ) (α : Fin N → Weight),
    (∑ i, |b i|) ≤ C ∧
    (∀ i, Simple k J ν (α i)) ∧
    ∀ r, c r = ∑ i, b i * α i r

variable {k J : ℕ} {ν C C' : ℝ} {c c' : ℕ → ℝ}

theorem Expansion.mk {ι : Type*} [Fintype ι] (b : ι → ℝ) (α : ι → Weight)
    (h : (∑ i, |b i|) ≤ C)
    (hf : ∀ i, Simple k J ν (α i))
    (he : ∀ r, c r = ∑ i, b i * α i r) :
    Expansion k J ν c C := by
  classical
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,b ∘ e,α ∘ e,?_,fun i => hf (e i),?_⟩
  · change (∑ i, |b (e i)|) ≤ _
    rwa [e.sum_comp (fun i => |b i|)]
  intro r
  exact (he r).trans (e.sum_comp (fun i => b i * α i r)).symm

theorem Expansion.sum {ι : Type*} [Fintype ι] (a : ι → ℕ → ℝ) (d : ι → ℝ)
    (h : ∀ i, Expansion k J ν (a i) (d i)) :
    Expansion k J ν (fun n => ∑ i, a i n) (∑ i, d i) := by
  classical
  choose N b A hb hf he using h
  apply Expansion.mk (fun i : Σ j, Fin (N j) => b i.1 i.2)
    (fun i => A i.1 i.2)
  · rw [Fintype.sum_sigma]
    exact sum_le_sum fun i _ => hb i
  · exact fun i => hf i.1 i.2
  intro r
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => he i r

theorem Expansion.transfer (h : Expansion k J ν c C) (hle : C ≤ C')
    (he : ∀ n, c' n = c n) : Expansion k J ν c' C' := by
  obtain ⟨N,b,A,hb,hf,heq⟩ := h
  exact ⟨N,b,A,hb.trans hle,hf,fun n => (he n).trans (heq n)⟩

theorem Expansion.scale (h : Expansion k J ν c C) (s : ℝ) (hs : |s| = 1) :
    Expansion k J ν (fun n => s * c n) C := by
  obtain ⟨N,b,A,hb,hf,heq⟩ := h
  refine ⟨N,fun i => s*b i,A,?_,hf,?_⟩
  · simpa only [abs_mul,hs,one_mul]
  intro r
  simp only [heq,mul_sum,mul_assoc]

end BB.Pack
end

end

/- PackReady -/
section

/-! The high-modulus component, adapting the interface of
WeakChenLi2026S2SieveLower.WeightedDistribution (goldbach-proofs
af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0). -/

open Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight Small Capped Unit)
namespace BB.Pack

def middle (H N : ℕ) : Prop := 0.024 ≤ r6Log H N ∧ r6Log H N ≤ 0.4045

structure Ready (k L J : ℕ) (w : Weight) : Prop where
  unit : Unit L w
  small : Small 1 w
  level : Capped (2^k) 0.595 w
  expands : ∀ ν : ℝ, 0.024 ≤ ν → ν ≤ 0.4045 →
    Expansion k J ν w ((1+(k:ℝ))^J)

end BB.Pack

end

/- PackMask -/
section

/-!
Put a squarefree condition on a chosen subproduct before taking real
coordinates. The cancellation of tuples with repetitions only holds
after summing the frequencies. We use the point masses from
PortWangSieveS1BaseCountLowerPremise.Expansion (goldbach-proofs,
af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0).
-/

noncomputable section
open Finset
open scoped Classical
namespace BB.Pack

open private point point_mul point_prod sum_eval row row_apply from
  Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Expansion

def mask (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ where
  toFun n := if Squarefree n then f n else 0
  map_zero' := by simp

lemma mask_ne {f : ArithmeticFunction ℂ} {n : ℕ} (h : mask f n ≠ 0) :
    Squarefree n ∧ f n ≠ 0 := by
  change (if Squarefree n then f n else 0) ≠ 0 at h
  split at h <;> simp_all

private theorem mask_sum {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℂ) :
    mask (∑ i ∈ s, f i) = ∑ i ∈ s, mask (f i) := by
  ext n
  rw [sum_eval]
  by_cases hn : Squarefree n <;> simp [mask,hn]

private theorem mask_point (n : ℕ) (z : ℂ) :
    mask (point n z) = if Squarefree n then point n z else 0 := by
  ext m
  by_cases he : m = n
  · subst m
    split <;> simp [mask, *]
  split <;> simp [point,mask,he]

private theorem split_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℕ) (g : ι → ArithmeticFunction ℂ)
    (hg : ∀ i n, g i n ≠ 0 → n ∈ S i) :
    (∏ i, g i) = ∑ x ∈ Fintype.piFinset S, ∏ i, point (x i) (g i (x i)) := by
  have h (i : ι) : g i = row (S i) (g i) := by
    ext n
    rw [row_apply]
    split
    · rfl
    rename_i h
    exact not_not.mp fun h' => h ⟨hg i n h',fun he => h' (by simp [he])⟩
  calc
    _ = ∏ i, row (S i) (g i) := prod_congr rfl fun i _ => h i
    _ = _ := prod_univ_sum S (fun i n => point n (g i n))

private theorem split_boxes {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ι → Finset ℕ)
    (P : ι → Prop) [DecidablePred P]
    (G : (Subtype P → ℕ) → ({i // ¬ P i} → ℕ) → ℂ) :
    (∑ x ∈ Fintype.piFinset S, G (fun i => x i) (fun i => x i)) =
      ∑ x ∈ Fintype.piFinset (fun i : Subtype P => S i),
      ∑ y ∈ Fintype.piFinset (fun i : {i // ¬P i} => S i), G x y := by
  let e := Equiv.piEquivPiSubtypeProd P (fun _ => ℕ)
  rw [← sum_product']
  refine sum_bij (fun x _ => e x) ?_ (fun _ _ _ _ he => e.injective he) ?_ (fun _ _ => rfl)
  · intro x hx
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hx i,
      Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hx i⟩
  intro y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  refine ⟨x,Fintype.mem_piFinset.mpr fun i => ?_,rfl⟩
  by_cases hi : P i
  · exact Fintype.mem_piFinset.mp (mem_product.mp hy).1 ⟨i,hi⟩
  · exact Fintype.mem_piFinset.mp (mem_product.mp hy).2 ⟨i,hi⟩

private theorem masked_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Finset ι) (S : ι → Finset ℕ) (g : ι → ArithmeticFunction ℂ)
    (hS : ∀ i p, p ∈ S i → 0 < p)
    (hg : ∀ i n, g i n ≠ 0 → n ∈ S i) (n : ℕ) :
    (mask (∏ i ∈ D, g i) * ∏ i ∈ Dᶜ, g i) n =
      ∑ x ∈ Fintype.piFinset S, (∏ i, g i (x i)) *
        (if Squarefree (∏ i ∈ D, x i) ∧ n = ∏ i, x i then 1 else 0) := by
  let P (i : ι) := i ∈ D
  let hdec : DecidablePred P := fun i => inferInstanceAs (Decidable (i ∈ D))
  let hfin : Fintype (Subtype P) := Subtype.fintype P
  rw [prod_subtype (p := P) (F := hfin) D (fun _ => Iff.rfl),
    prod_subtype (p := fun i => ¬ P i) Dᶜ (fun _ => mem_compl),
    split_prod (fun i : Subtype P => S i) _ (fun i => hg i),
    split_prod (fun i : {i // ¬ P i} => S i) _ (fun i => hg i),
    mask_sum,sum_mul]
  simp_rw [mul_sum,sum_eval]
  let G (x : Subtype P → ℕ) (y : {i // ¬ P i} → ℕ) :=
    (mask (∏ i, point (x i) (g i (x i))) * ∏ i, point (y i) (g i (y i))) n
  refine (split_boxes S P G).symm.trans ?_
  refine sum_congr rfl fun x hx => ?_
  have hp (i : ι) : 0 < x i := hS i _ (Fintype.mem_piFinset.mp hx i)
  have h₁ (i : Subtype P) (_ : i ∈ univ) : 0 < x i := hp i
  have h₂ (i : {i // ¬ P i}) (_ : i ∈ univ) : 0 < x i := hp i
  unfold G
  rw [point_prod _ _ _ h₁,point_prod _ _ _ h₂,mask_point,
    prod_subtype (p := P) (F := hfin) D (fun _ => Iff.rfl)]
  split
  · rename_i h
    rw [point_mul (prod_pos h₁) (prod_pos h₂),
      Fintype.prod_subtype_mul_prod_subtype P x,
      Fintype.prod_subtype_mul_prod_subtype P (fun i => g i (x i))]
    by_cases he : n = ∏ i, x i
    · simp [point,h,he,(prod_pos (fun i _ => hp i)).ne']
    · simp [point,h,he]
  · rename_i h
    simp [h]

private theorem left_compl {r : ℕ} {u d : List (Fin r)}
    (he : (List.finRange r).Perm (u ++ d)) :
    d.toFinsetᶜ = u.toFinset := by
  have hd := (List.nodup_append.mp (he.nodup_iff.mp (List.nodup_finRange r))).2.2
  ext i
  simp only [mem_compl,List.mem_toFinset]
  have hm := he.mem_iff.mp (List.mem_finRange i)
  exact ⟨fun h => (List.mem_append.mp hm).resolve_right h,fun h h' => hd i h i h' rfl⟩

theorem mask_identity {r : ℕ} {l b d : List (Fin r)}
    {S : Fin r → Finset ℕ} {ξ : Type*} [Fintype ξ]
    (w : ξ → ℂ) (g : ξ → Fin r → ArithmeticFunction ℂ)
    (he : (List.finRange r).Perm (l ++ b ++ d))
    (hS : ∀ i p, p ∈ S i → Nat.Prime p)
    (hg : ∀ a i n, g a i n ≠ 0 → n ∈ S i)
    (hsq : ∀ x ∈ Fintype.piFinset S, (∑ a, w a * ∏ i, g a i (x i)) ≠ 0 → Function.Injective x)
    (n : ℕ) :
    (∑ a, w a * ((l.map (g a)).prod *
      ((b.map (g a)).prod * mask (d.map (g a)).prod)) n) =
    ∑ x ∈ Fintype.piFinset S,
      (∑ a, w a * ∏ i, g a i (x i)) * (if n = ∏ i, x i then 1 else 0) := by
  have hd := List.nodup_append.mp (he.nodup_iff.mp (List.nodup_finRange r))
  have h (a : ξ) := masked_prod d.toFinset S (g a)
    (fun i p hp => (hS i p hp).pos) (hg a) n
  have heq (a : ξ) :
      (l.map (g a)).prod * ((b.map (g a)).prod * mask (d.map (g a)).prod) =
      mask (∏ i ∈ d.toFinset, g a i) * ∏ i ∈ d.toFinsetᶜ, g a i := by
    rw [left_compl he,List.prod_toFinset _ hd.2.1,List.prod_toFinset _ hd.1,
      List.map_append,List.prod_append]
    ac_rfl
  simp_rw [heq,h,mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_mul]
  by_cases hz : (∑ a, w a * ∏ i, g a i (x i)) = 0
  · rw [hz,zero_mul,zero_mul]
  have hpr : ∀ p ∈ d.toFinset.image x, Nat.Prime p := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact hS i _ (Fintype.mem_piFinset.mp hx i)
  have hfree := Nat.squarefree_prod_primeFactors (∏ p ∈ d.toFinset.image x, p)
  rw [Nat.primeFactors_prod hpr,prod_image (hsq x hx hz).injOn] at hfree
  simp [hfree]

end BB.Pack
end

end

/- PackExpansion -/
section

/-!
A three-factor real expansion with the last factor restricted to
squarefree numbers. Adapted from RoughSemiprimeJointTenth.WeightedDistribution
and WeakChenLi2026S2SieveLower.WeightedDistribution (goldbach-proofs,
af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0).
The original coordinate expansion is WangS1.Split in
PortWangSieveS1BaseCountLowerPremise.Expansion.
-/

noncomputable section
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (Choice signed signed_le Bounded Length Rough mass Rows coord
  output conv_apply_real coord_zero coord_le expand_coord split_mul one_value support_iff)
namespace BB.Pack

variable {k J : ℕ} {ν q u t : ℝ} {f g h : ArithmeticFunction ℂ}

private theorem log_list {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ}
    (h : ∀ i n, g i n ≠ 0 → v i * Real.log (2^k:ℝ) ≤ Real.log (n:ℝ) + Real.log 2)
    (l : List ι) {n : ℕ} (hn : (l.map g).prod n ≠ 0) :
    mass v l * Real.log (2^k:ℝ) ≤ Real.log (n:ℝ) + l.length * Real.log 2 := by
  induction l generalizing n with
  | nil =>
    have he : n = 1 := one_value hn
    simp [mass,he]
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons] at hn
    obtain ⟨a,b,rfl,ha,hb⟩ := split_mul hn
    have h₁ : a ≠ 0 := fun he => ha (by simp [he])
    have h₂ : b ≠ 0 := fun he => hb (by simp [he])
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have hv := ih hb
    unfold mass at hv
    linarith only [hv,h i a ha]

private theorem lower_prod {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ}
    (h : ∀ i n, g i n ≠ 0 → v i * Real.log (2^k:ℝ) ≤ Real.log (n:ℝ) + Real.log 2)
    (l : List ι) (hk : l.length*100000 ≤ k)
    {seed : ArithmeticFunction ℂ} {n : ℕ} (hn : (seed * (l.map g).prod) n ≠ 0) :
    (2^k:ℝ)^(mass v l - 1/100000) ≤ n := by
  obtain ⟨a,b,rfl,ha,hb⟩ := split_mul hn
  have ha' : 0 < a := Nat.pos_of_ne_zero fun he => ha (by simp [he])
  have hb' : 0 < b := Nat.pos_of_ne_zero fun he => hb (by simp [he])
  refine le_trans ?_ (Nat.cast_le.mpr (Nat.le_mul_of_pos_left b ha'))
  rw [Real.rpow_def_of_pos (by positivity),← Real.le_log_iff_exp_le (by positivity)]
  have hlen : (l.length:ℝ)*100000 ≤ k := by exact_mod_cast hk
  have hlog := mul_le_mul_of_nonneg_right hlen (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have ht := log_list h l hb
  rw [Real.log_pow] at ht ⊢
  linarith only [hlog,ht]

private theorem bounded_mask (h : Bounded J f) : Bounded J (mask f) := by
  intro n
  by_cases hn : Squarefree n
  · simpa [mask,hn] using h n
  simp [mask,hn]

private theorem packet (z : ℂ) (hz : Limits ν q u t)
    (hf : Bounded J f) (hg : Bounded J g) (hh : Bounded J h)
    (hu : Length k (q+1/100000) f)
    (hfl : ∀ n, f n ≠ 0 → (2^k:ℝ)^(q-1/100000) ≤ n)
    (hb : Length k u g) (hd : Length k t h) (hr : Rough k g) (hs : Rough k h) :
    Expansion k J ν (fun n => (z * (f*(g*mask h)) n).re) (8 * ‖z‖) := by
  refine Expansion.mk (fun v : Choice => signed v z)
    (fun v => coord v.1 f * (coord v.2.1 g * coord v.2.2 (mask h))) ?_ ?_ ?_
  · refine (sum_le_sum (fun i _ => signed_le i z)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,card_univ]
    norm_num [Choice,Fintype.card_prod]
  · intro v
    exact ⟨_,_,_,_,_,_,hz,coord_le v.1 hf,coord_le v.2.1 hg,coord_le v.2.2 (bounded_mask hh),
      fun n hn => ⟨by positivity,by simpa using hu n (coord_zero v.1 hn)⟩,
      fun n hn => by simpa using hfl n (coord_zero v.1 hn),
      fun n hn => ⟨by positivity,by simpa using hb n (coord_zero v.2.1 hn)⟩,
      fun n hn => ⟨by positivity,by simpa using hd n (mask_ne (coord_zero v.2.2 hn)).2⟩,
      fun n hn => hr n (coord_zero v.2.1 hn),
      fun n hn => hs n (mask_ne (coord_zero v.2.2 hn)).2,
      fun _ hn => (mask_ne (coord_zero v.2.2 hn)).1,rfl⟩
  intro n
  rw [expand_coord]
  apply sum_congr rfl
  intro v _
  rw [output, show divisorConvolution (coord v.2.1 g) (coord v.2.2 (mask h)) =
    (↑(coord v.2.1 g * coord v.2.2 (mask h)) : ℕ → ℝ) from funext (conv_apply_real _ _),conv_apply_real]

theorem box_expansion {r k J : ℕ} {ν : ℝ} {v : Fin r → ℝ}
    {l b d : List (Fin r)} {S : Fin r → Finset ℕ} {seed : ArithmeticFunction ℂ}
    {ξ : Type*} [Fintype ξ] (w : ξ → ℂ) (g : ξ → Fin r → ArithmeticFunction ℂ)
    {c : ℕ → ℂ} (hk : (r+2)*100000 ≤ k) (hJ : r+1 ≤ J)
    (he : (List.finRange r).Perm (l ++ b ++ d))
    (hz : Limits ν (mass v l) (mass v b) (mass v d))
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed)
    (hS : ∀ i p, p ∈ S i → Nat.Prime p ∧ p ∉ r3Primes (2^k) ∧
      (p:ℝ) ≤ (2^k:ℝ)^(v i) ∧ v i * Real.log (2^k:ℝ) ≤ Real.log (p:ℝ) + Real.log 2)
    (hg : ∀ a i n, ‖g a i n‖ ≤ 1 ∧ (g a i n ≠ 0 → n ∈ S i))
    (hsq : ∀ x ∈ Fintype.piFinset S, (∑ a, w a * ∏ i, g a i (x i)) ≠ 0 → Function.Injective x)
    (hc : ∀ n, c n = ∑ x ∈ Fintype.piFinset S,
      (∑ a, w a * ∏ i, g a i (x i)) * (if n = ∏ i, x i then 1 else 0)) :
    Expansion k J ν (fun n => (∑ e ∈ n.divisors, seed e * c (n/e)).re) (8 * ∑ a, ‖w a‖) := by
  have hlen : l.length + b.length + d.length = r := by
    simpa only [List.length_append,List.length_finRange] using he.length_eq.symm
  let U (a : ξ) := (l.map (g a)).prod
  let B (a : ξ) := (b.map (g a)).prod
  let D (a : ξ) := mask (d.map (g a)).prod
  let component (a : ξ) (n : ℕ) := (w a * (seed * U a * (B a * D a)) n).re
  have hpiece (a : ξ) : Expansion k J ν (component a) (8 * ‖w a‖) := by
    have hrows : Rows k v (g a) := by
      refine ⟨fun i n => (hg a i n).1,fun i n hn => (hS i n ((hg a i n).2 hn)).2.2.1,?_⟩
      intro i n hn
      obtain ⟨hp,hs',_⟩ := hS i n ((hg a i n).2 hn)
      refine support_iff.mpr ⟨hp.pos,fun p hp' hd => ?_⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hp' hp).mp hd]
    have hf : Bounded (0 + l.length + 1) (seed * U a) :=
      convolution_norm_le_divisors_pow hs (hrows.bound_list l)
    refine packet (w a) hz (hf.mono (by omega))
      ((hrows.bound_list b).mono (by omega)) ((hrows.bound_list d).mono (by omega))
      ((hl.mul (hrows.length_list l)).mono (by linarith)) ?_
      (hrows.length_list b) (hrows.length_list d) (hrows.rough_list b) (hrows.rough_list d)
    exact fun _ hn => lower_prod (seed := seed) (k := k) (v := v) (g := g a)
      (fun i n h' => (hS i n ((hg a i n).2 h')).2.2.2) l ((Nat.mul_le_mul_right _ (by omega)).trans hk) hn
  have hsum (n : ℕ) : c n = ∑ a, w a * (U a * (B a * D a)) n :=
    (hc n).trans (mask_identity w g he (fun i p hp => (hS i p hp).1)
      (fun a i n => (hg a i n).2) hsq n).symm
  apply (Expansion.sum component (fun a => 8 * ‖w a‖) hpiece).transfer
  · rw [← mul_sum]
  intro n
  simp_rw [hsum,mul_sum]
  rw [sum_comm,Complex.re_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold component
  rw [mul_assoc seed,convolution_apply,mul_sum]
  exact congrArg Complex.re (sum_congr rfl fun e _ => by ring)

theorem low_box_cap {r k : ℕ} {v : Fin r → ℝ} {S : Fin r → Finset ℕ}
    (htotal : mass v (List.finRange r) ≤ 0.495)
    (hcap : ∀ i p, p ∈ S i → (p:ℝ) ≤ (2^k:ℝ)^(v i))
    {x : Fin r → ℕ} (hx : x ∈ Fintype.piFinset S) :
    ((∏ i, x i : ℕ):ℝ) ≤ (2^k:ℝ)^(0.495:ℝ) := by
  rw [Nat.cast_prod]
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    (fun i _ => hcap i _ (Fintype.mem_piFinset.mp hx i))).trans ?_
  rw [← Real.rpow_sum_of_pos (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    (by simpa [mass,Fin.sum_univ_def] using htotal)

theorem low_seed_cap {k : ℕ} {seed c : Wang2.Pack.Weight}
    (hs : Wang2.Pack.Capped (2^k) (1/100000) seed)
    (hc : Wang2.Pack.Capped (2^k) 0.495 c) :
    Wang2.Pack.Capped (2^k) 0.49501 (seed*c) := by
  intro n hn
  obtain ⟨a,b,rfl,ha,hb⟩ := Wang2.Pack.mul_item hn
  refine ⟨by positivity,?_⟩
  rw [Nat.cast_mul,show (0.49501:ℝ) = 1/100000 + 0.495 by norm_num,
    Real.rpow_add (by positivity)]
  exact mul_le_mul (hs a ha).le (hc b hb).le (by positivity) (by positivity)

end BB.Pack
end

end
