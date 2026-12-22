import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.HBMedium
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CentralCount

/- HBPrime -/
section

/-!
Adapted from the Goldbach-Proofs contributors' module
Conjectures.Goldbach.WeakChenLi2026S2SieveLower.PrimeDistribution
(local alias Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.PrimeDistribution),
goldbach-proofs 64cc7901a8629e7d3865e45143b165b6924d9e6c (Apache-2.0).
Adapted from logtrusoul's Conjectures.Goldbach.RoughSemiprimeJointTenth.PrimeDistribution
in goldbach-proofs, commit 535756d182695a46dcc52db63def774131db933d (Apache-2.0).
Use the four remaining leaves in the double-wide case and the longer prime interval.
-/

/-! The cubic Heath-Brown identity on the whole dyadic interval. -/

section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace BB.Blocks
open Wang2.Pack (Weight assess save keep keep_ne clean clean_apply)
open BB.Pack (Ready)

variable {ι : Type*} {s : Finset ι} {H L k J a : ℕ} {X : ι → Weight} {F w : Weight}

lemma tame_empty (H : ℕ) : Tame H 0 0 1 := by
  intro n _
  rw [ArithmeticFunction.one_apply]
  split <;> simp

lemma tame_prod (h : ∀ i ∈ s, Tame H 1 0 (X i)) :
    Tame H s.card (s.card-1) (∏ i ∈ s, X i) := by
  induction s using Finset.induction_on with
  | empty => simpa using tame_empty H
  | @insert i s hi ih =>
    have h₁ := h i (mem_insert_self ..)
    have h₂ := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [prod_insert hi,card_insert_of_notMem hi]
    rcases s.eq_empty_or_nonempty with h'|h'
    · simpa [h'] using h₁
    have := card_pos.mpr h'
    rw [show s.card+1-1 = 0+(s.card-1)+1 by omega,add_comm s.card 1]
    exact h₁.mul h₂

lemma tame_five (hl : 1 ≤ Real.log H) (hs : s.card ≤ 5) (h : ∀ i ∈ s, Tame H 1 0 (X i)) :
    Tame H 5 4 (∏ i ∈ s, X i) := (tame_prod h).increase hl hs (by omega)

lemma unit_prod (h : ∀ i ∈ s, Wang2.Pack.Unit L (X i)) : Wang2.Pack.Unit L (∏ i ∈ s, X i) := by
  refine prod_induction X _ (fun _ _ h₁ h₂ => Wang2.Pack.Unit.times h₁ h₂) ?_ h
  intro n hn
  by_cases he : n = 1
  · simp [he]
  exact False.elim (hn (ArithmeticFunction.one_apply_ne he))

lemma tiny_prod [R6Large H] (h : ∀ i ∈ s, Wang2.Pack.Capped H bottom (X i)) :
    Wang2.Pack.Capped H (bottom*s.card) (∏ i ∈ s, X i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [card_empty,Nat.cast_zero,mul_zero,prod_empty]
    intro n hn
    by_cases he : n = 1
    · rw [he,Nat.cast_one];exact r6_unit _
    exact False.elim (hn (ArithmeticFunction.one_apply_ne he))
  | @insert i s hi ih =>
    have h₁ := h i (mem_insert_self ..)
    have h₂ := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm]
    exact h₁.times h₂

lemma tiny_five [R6Large H] (hs : s.card ≤ 5) (h : ∀ i ∈ s, Wang2.Pack.Capped H bottom (X i)) :
    Wang2.Pack.Capped H (125/1000) (∏ i ∈ s, X i) := by
  intro n hn
  have hu : (s.card:ℝ) ≤ 5 := by exact_mod_cast hs
  exact (tiny_prod h n hn).raise (by unfold bottom;linarith)

lemma tiny_empty [R6Large (2^k)] (h : Site k L) (w : Weight)
    (hs : s.card ≤ 6) (ht : ∀ i ∈ s, Wang2.Pack.Capped (2^k) bottom (X i)) :
    probe (2^k) L w (∏ i ∈ s, X i) = 0 := by
  have he : core L (∏ i ∈ s, X i) = 0 := by
    ext n
    change _ = (0:ℝ)
    by_contra hn
    have hm := (core_mem.mp (cut_mem hn).1).1
    have hu : (s.card:ℝ) ≤ 6 := by exact_mod_cast hs
    have h₁ := ((r6_cst (H:=2^k) (by norm_num : (0:ℝ) ≤ 64) (by norm_num)).power 3).times
      (tiny_prod ht n (cut_mem hn).2)
    have h₂ : 64^3*n ≤ 2^k := by
      exact_mod_cast (h₁.raise (b:=1) (by unfold bottom r6ι;linarith)).le.trans_eq (Real.rpow_one _)
    have := h.low
    omega
  simp [probe,he,action,assess,hbCentered]

end BB.Blocks

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace BB.Blocks
open Wang2.Pack (Weight assess save keep keep_ne clean clean_apply)
open BB.Pack (Ready)

def Wide (H L : ℕ) (F : Weight) : Prop := ∃ A : Weight,
  R3Increasing A ∧ Tame H 1 0 A ∧ F = big H L A

def Mid (H L : ℕ) (F : Weight) : Prop := ∃ i, F = centralLeaf H L i

structure Leaf (H L : ℕ) (F : Weight) : Prop where
  tame : Tame H 1 0 F
  unit : Wang2.Pack.Unit L F
  range : Mid H L F ∨ Wide H L F ∨ Wang2.Pack.Capped H bottom F

def leaves (H L : ℕ) (i : Kind) : Fin 3 → Weight
  | 0 => smooth L 0 (low H) (basic i)
  | 1 => centralLeaf H L i
  | 2 => if i = .mob then 0 else big H L (basic i)

variable {H L : ℕ}

lemma leafwise (hl : 1 ≤ Real.log H) (L : ℕ) (i : Kind) (j : Fin 3) :
    Leaf H L (leaves H L i j) := by
  have ht := basic_tame hl i
  fin_cases j
  · change Leaf H L (smooth L 0 (low H) (basic i))
    refine ⟨(ht.kept _).kept _,smooth_unit _ _ _ _,Or.inr (Or.inr ?_)⟩
    intro n hn
    exact ⟨by positivity,(Nat.cast_le.mpr (mem_Ioc.mp (cut_mem hn).1).2).trans
      (Nat.floor_le (by positivity : 0 ≤ (H:ℝ)^bottom))⟩
  · exact ⟨central_tame hl L i,smooth_unit _ _ _ _,Or.inl ⟨i,rfl⟩⟩
  · change Leaf H L (if i = .mob then 0 else big H L (basic i))
    split
    · have := zero_le_one.trans hl
      refine ⟨fun n hn => by simp only [zero_apply,abs_zero];positivity,?_,Or.inr (Or.inr ?_)⟩
      · intro n hn;simp at hn
      · intro n hn;simp at hn
    · rename_i h
      have hi : R3Increasing (basic i) := by
        cases i
        · exact r3_zeta_increasing
        · contradiction
        exact r3_log_increasing
      exact ⟨(ht.kept _).kept _,smooth_unit _ _ _ _,Or.inr (Or.inl ⟨_,hi,ht,rfl⟩)⟩

def fullLeaf (H : ℕ) (i : Kind) := if i = .mob then truncatedMoebius (high H) else basic i

lemma consecutive {u v r : ℕ} (h₀ : u ≤ v) (h₁ : v ≤ r) (L : ℕ) (A : Weight) :
    smooth L u v A + smooth L v r A = smooth L u r A := by
  ext n
  simp only [add_apply,smooth,cut_apply,mem_Ioc]
  split_ifs <;> first | omega | simp

lemma combine_leaves [R6Large H] (L : ℕ) (i : Kind) (n : ℕ) (hn : n ∈ Ioc 0 H) :
    (∑ j, leaves H L i j) n = clean L (fullLeaf H i) n := by
  have h₁ : low H ≤ high H := Nat.floor_mono (r6_mono (by norm_num [bottom,top] : bottom ≤ top))
  have h₂ : high H ≤ H := by
    have he := (Nat.floor_le (by positivity : 0 ≤ (H:ℝ)^top)).trans
      ((r6_mono (by norm_num [top] : top ≤ 1)).trans_eq (Real.rpow_one _))
    exact_mod_cast he
  rw [Fin.sum_univ_three]
  change (smooth L 0 (low H) (basic i) + centralLeaf H L i +
    (if i = .mob then 0 else big H L (basic i))) n = _
  rw [centralLeaf,consecutive (Nat.zero_le _) h₁]
  by_cases hi : i = .mob
  · subst i
    rw [ite_eq_left rfl,add_zero,fullLeaf,ite_eq_left rfl,smooth,cut_apply,clean_apply,clean_apply]
    change _ = if L.Coprime n then (if n ≤ high H then basic .mob n else 0) else 0
    simp only [mem_Ioc,(mem_Ioc.mp hn).1,true_and]
    split_ifs <;> rfl
  rw [ite_eq_right hi,big,consecutive (Nat.zero_le _) h₂,fullLeaf,ite_eq_right hi,smooth,cut_apply,ite_eq_left hn]

end BB.Blocks

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace BB.Blocks
open Wang2.Pack (Weight assess save keep keep_ne clean clean_apply)
open BB.Pack (Ready)

variable {H L J k a : ℕ} {w : Weight}

structure Cases (H L a : ℕ) (w : Weight) : Prop where
  middle : ∀ (i : Kind) (V : Weight), Tame H 5 4 V →
      |probe H L w (centralLeaf H L i * V)| ≤ save H a
  paired : ∀ A B V : Weight, R3Increasing A → R3Increasing B →
      Tame H 1 0 A → Tame H 1 0 B → Tame H 5 4 V → Wang2.Pack.Unit L V →
      ShortRest H V → |probe H L w (big H L A * big H L B * V)| ≤ save H a
  single : ∀ A V : Weight, R3Increasing A → Tame H 5 4 V → Wang2.Pack.Unit L V →
      Wang2.Pack.Capped H (125/1000) V → ∀ b c : ℕ, |probe H L w (smooth L b c A * V)| ≤ save H a

lemma cases_eventually (hgrh : DirichletGRH) (hGood : BB.Move.GoodPay BB.Rates.Contract) (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, Site k L → ∀ w : Weight, Ready k L J w →
      Cases (2^k) L a w := by
  filter_upwards [medium_leaf_saving hgrh hGood J a,wide_saving a,single_saving a]
    with k hm hp hs L h w hw
  exact ⟨hm L h w hw,hp L J h w hw,hs L J h w hw⟩

variable {ι : Type*} {s : Finset ι} {X : ι → Weight}

lemma short_rest_of_leaves [R6Large H] (hs : s.card ≤ 4)
    (h : ∀ i ∈ s, Leaf H L (X i)) (hm : ∀ i ∈ s, ¬ Mid H L (X i)) :
    ShortRest H (∏ i ∈ s, X i) := by
  intro n hn hn'
  have ht (i) (hi : i ∈ s) : Wang2.Pack.Capped H bottom (X i) := by
    refine ((h i hi).range.resolve_left (hm i hi)).resolve_left ?_
    rintro ⟨A, _, _, hA⟩
    rw [← mul_prod_erase s X hi, hA] at hn
    obtain ⟨x,y,rfl,hx,hy⟩ := Wang2.Pack.mul_item hn
    exact not_lt_of_ge ((Nat.le_mul_of_pos_right x (Wang2.Pack.pos hy)).trans hn')
      (mem_Ioc.mp (cut_mem hx).1).1
  have hu : (s.card:ℝ) ≤ 4 := by exact_mod_cast hs
  exact (tiny_prod ht n hn).raise (by unfold bottom; linarith)

lemma Cases.placed [R6Large H] (hc : Cases H L a w) (hl : 1 ≤ Real.log H)
    {F : Weight} (hf : Wide H L F) (hs : s.card ≤ 5)
    (h : ∀ i ∈ s, Leaf H L (X i)) (hm : ∀ i ∈ s, ¬ Mid H L (X i)) :
    |probe H L w (F * ∏ i ∈ s, X i)| ≤ save H a := by
  obtain ⟨A,ha,ht,rfl⟩ := hf
  by_cases hw : ∃ i ∈ s, Wide H L (X i)
  · obtain ⟨i,hi,B,hb,hb',he⟩ := hw
    rw [← mul_prod_erase s X hi,he,← mul_assoc]
    have hh (j) (hj : j ∈ s.erase i) := h j (mem_of_mem_erase hj)
    exact hc.paired _ _ _ ha hb ht hb'
      (tame_five hl ((card_le_card (erase_subset i s)).trans hs) (fun j hj => (hh j hj).tame))
      (unit_prod (fun j hj => (hh j hj).unit))
      (short_rest_of_leaves (by rw [card_erase_of_mem hi]; omega) hh
        (fun j hj => hm j (mem_of_mem_erase hj)))
  have he (i) (hi : i ∈ s) : Wang2.Pack.Capped H bottom (X i) :=
    ((h i hi).range.resolve_left (hm i hi)).resolve_left (fun ht => hw ⟨i,hi,ht⟩)
  exact hc.single _ _ ha (tame_five hl hs (fun j hj => (h j hj).tame))
    (unit_prod (fun j hj => (h j hj).unit)) (tiny_five hs he) _ _

lemma Cases.enough [R6Large (2^k)] (hc : Cases (2^k) L a w) (h : Site k L)
    (hl : 1 ≤ Real.log ((2^k:ℕ):ℝ)) (hs : s.card ≤ 6)
    (he : ∀ i ∈ s, Leaf (2^k) L (X i)) :
    |probe (2^k) L w (∏ i ∈ s, X i)| ≤ save (2^k) a := by
  have hv (i) (hi : i ∈ s) : (s.erase i).card ≤ 5 := by rw [card_erase_of_mem hi];omega
  by_cases hm : ∃ i ∈ s, Mid (2^k) L (X i)
  · obtain ⟨i,hi,j,hj⟩ := hm
    rw [← mul_prod_erase s X hi,hj]
    exact hc.middle _ _ (tame_five hl (hv i hi) (fun x hx => (he x (mem_of_mem_erase hx)).tame))
  push Not at hm
  by_cases hw : ∃ i ∈ s, Wide (2^k) L (X i)
  · obtain ⟨i,hi,hf⟩ := hw
    rw [← mul_prod_erase s X hi]
    exact hc.placed hl hf (hv i hi) (fun _ hj => he _ (mem_of_mem_erase hj))
      (fun _ hj => hm _ (mem_of_mem_erase hj))
  rw [tiny_empty h w hs (fun i hi =>
    ((he i hi).range.resolve_left (hm i hi)).resolve_left (fun hx => hw ⟨i,hi,hx⟩)),abs_zero]
  exact save_nonneg _ _

end BB.Blocks

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace BB.Blocks
open Wang2.Pack (Weight assess save keep keep_ne clean clean_apply)
open BB.Pack (Ready)

variable {ι : Type*} {s : Finset ι} {X Y : ι → Weight} {F G : Weight}
  {H L k J a n : ℕ}

lemma clean_one (L : ℕ) : clean L 1 = 1 := by
  ext n
  by_cases hn : n = 1 <;> simp [hn,clean_apply]

lemma clean_prod (L : ℕ) (s : Finset ι) (X : ι → Weight) :
    clean L (∏ i ∈ s, X i) = ∏ i ∈ s, clean L (X i) := by
  induction s using Finset.induction_on with
  | empty => simp [clean_one]
  | @insert i s hi ih => rw [prod_insert hi,prod_insert hi,Wang2.Pack.clean_mul,ih]

lemma prod_on (h : ∀ i ∈ s, ∀ d ∈ Ioc 0 H, X i d = Y i d)
    (hn : n ∈ Ioc 0 H) : (∏ i ∈ s, X i) n = (∏ i ∈ s, Y i) n := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp
  | @insert i s hi ih =>
    have hh (d) (hd : d ∈ n.divisors) : d ∈ Ioc 0 H :=
      mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd (mem_Ioc.mp hn).1
        (Nat.dvd_of_mem_divisors hd)).trans (mem_Ioc.mp hn).2⟩
    rw [prod_insert hi,prod_insert hi,
      mul_congr (n:=n) (fun d hd => h i (mem_insert_self ..) _ (hh d hd)),mul_comm (Y i),
      mul_comm (Y i)]
    exact mul_congr (fun d hd => ih (fun j hj => h j (mem_insert_of_mem hj)) (hh d hd))

lemma probe_on (hl : L ≤ H) (w : Weight)
    (h : ∀ d ∈ Ioc 0 H, F d = G d) : probe H L w F = probe H L w G := by
  apply action_congr
  intro n hn
  simp only [core,cut_apply,h n (mem_Ioc.mpr
    ⟨(mem_Ico.mp hn).1,(mem_Ico.mp hn).2.le.trans hl⟩)]

lemma assemble [Fintype ι] [R6Large H] (hl : L ≤ H) (w : Weight) (t : ι → Kind) :
    probe H L w (clean L (∏ i, fullLeaf H (t i))) =
      ∑ x : ι → Fin 3, probe H L w (∏ i, leaves H L (t i) (x i)) := by
  rw [clean_prod]
  have he : probe H L w (∏ i, clean L (fullLeaf H (t i))) =
      probe H L w (∏ i, ∑ j, leaves H L (t i) j) := by
    apply probe_on hl
    intro n hn
    exact prod_on (fun i _ d hd => (combine_leaves L (t i) d hd).symm) hn
  rw [he,Fintype.prod_sum (fun i j => leaves H L (t i) j)]
  simp only [probe,core,cut_sum,action_sum]

theorem full_saving [Fintype ι] (hgrh : DirichletGRH) (hGood : BB.Move.GoodPay BB.Rates.Contract) (J : ℕ) (t : ι → Kind)
    (ht : Fintype.card ι ≤ 6) :
    Good J (fun H L => clean L (∏ i, fullLeaf H (t i))) := by
  intro a
  filter_upwards [cases_eventually hgrh hGood J (a+1),logs.eventually_ge_atTop 1,
    logs.eventually_ge_atTop ((univ : Finset (ι → Fin 3)).card:ℝ),dyadic.eventually r6_large]
    with k hc hl hu hh H L h w hw
  have : R6Large H := hh
  rw [assemble h.high]
  refine sum_save _ _ (zero_lt_one.trans_le hl) (b:=1) (by rw [pow_one];exact hu) ?_
  intro x _
  exact (hc L h w hw).enough h hl (by simpa using ht)
    (fun i _ => leafwise hl L (t i) (x i))

end BB.Blocks

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace BB.Blocks
open Wang2.Pack (Weight assess save keep keep_ne clean clean_apply)
open BB.Pack (Ready)

open ArithmeticFunction (log vonMangoldt vonMangoldt_mul_zeta)
open scoped ArithmeticFunction.zeta
open private Goldbach.Dyadic2k.HighModulus.convolution_pow_vanishes_below
  Goldbach.Dyadic2k.HighModulus.moebiusCutoff_remainder_vanishes
  Goldbach.Dyadic2k.HighModulus.convolution_vanishes_below from
  Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part005

def rowTwo (Z : ℕ) := log * truncatedMoebius Z

def rowFour (Z : ℕ) :=
  let M := truncatedMoebius Z
  log * ((ζ : Weight) * (M*M))

def rowSix (Z : ℕ) :=
  let M := truncatedMoebius Z
  log * ((ζ : Weight) * ((ζ : Weight) * (M*(M*M))))

def triple (F : Weight) := F+F+F
def cubic (Z : ℕ) := triple (rowTwo Z) - triple (rowFour Z) + rowSix Z

lemma cubic_identity {n Z : ℕ} (hn : n < (Z+1)^3) : vonMangoldt n = cubic Z n := by
  let R := 1 - (ζ : Weight)*truncatedMoebius Z
  have he : vonMangoldt = cubic Z + vonMangoldt * R^3 := by
    unfold cubic triple rowTwo rowFour rowSix R
    rw [← vonMangoldt_mul_zeta]
    ring
  have h₁ (d : ℕ) (hd : d < 1) : vonMangoldt d = 0 := by simp [Nat.lt_one_iff.mp hd]
  have h₂ (d : ℕ) (hd : d < (Z+1)^3) : (R^3) d = 0 :=
    Goldbach.Dyadic2k.HighModulus.convolution_pow_vanishes_below
      (Goldbach.Dyadic2k.HighModulus.moebiusCutoff_remainder_vanishes Z) 3 d hd
  have h₃ : (vonMangoldt * R^3) n = 0 :=
    Goldbach.Dyadic2k.HighModulus.convolution_vanishes_below h₁ h₂ n (by rwa [one_mul])
  exact (congrArg (fun F : Weight => F n) he).trans
    (by simp only [add_apply,h₃,add_zero])

lemma cubic_here {H n : ℕ} [hh : R6Large H] (hn : n ≤ H) :
    vonMangoldt n = cubic (high H) n := by
  have he : (H:ℝ) < ((H:ℝ)^top)^3 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact (Real.rpow_one _).symm.trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt hh.large (by norm_num [top]))
  have hu : (H:ℝ) < (((high H + 1 : ℕ):ℝ))^3 := by
    rw [Nat.cast_add,Nat.cast_one]
    exact he.trans_le (pow_le_pow_left₀ (by positivity) (Nat.lt_floor_add_one _).le _)
  exact cubic_identity (hn.trans_lt (by exact_mod_cast hu))

def shapeTwo : Fin 2 → Kind := ![.loga,.mob]
def shapeFour : Fin 4 → Kind := ![.loga,.plain,.mob,.mob]
def shapeSix : Fin 6 → Kind := ![.loga,.plain,.plain,.mob,.mob,.mob]

lemma productTwo (H : ℕ) : (∏ i, fullLeaf H (shapeTwo i)) = rowTwo (high H) := by
  rw [Fin.prod_univ_two];rfl

lemma productFour (H : ℕ) : (∏ i, fullLeaf H (shapeFour i)) = rowFour (high H) := by
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_two];rfl

lemma productSix (H : ℕ) : (∏ i, fullLeaf H (shapeSix i)) = rowSix (high H) := by
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,
    Fin.prod_univ_two];rfl

end BB.Blocks

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace BB.Blocks
open Wang2.Pack (Weight assess save keep keep_ne clean clean_apply)
open BB.Pack (Ready)

open ArithmeticFunction (vonMangoldt)
variable {J : ℕ} {F G : ℕ → ℕ → Weight}

lemma Good.add (h : Good J F) (h' : Good J G) : Good J (fun H L => F H L + G H L) := by
  unfold Good
  simp only [probe_add]
  exact Saving.add h h'

lemma Good.sub (h : Good J F) (h' : Good J G) : Good J (fun H L => F H L - G H L) := by
  unfold Good
  simp only [probe_sub]
  exact Saving.sub h h'

lemma good_triples {X Y Z : ℕ → Weight}
    (h₂ : Good J (fun H L => clean L (X H)))
    (h₄ : Good J (fun H L => clean L (Y H)))
    (h₆ : Good J (fun H L => clean L (Z H))) :
    Good J (fun H L => clean L (triple (X H) - triple (Y H) + Z H)) := by
  unfold clean at h₂ h₄ h₆ ⊢
  simp only [triple,keep_add,keep_sub]
  exact Good.add (Good.sub (Good.add (Good.add h₂ h₂) h₂) (Good.add (Good.add h₄ h₄) h₄)) h₆

lemma cubic_saving (hgrh : DirichletGRH) (hGood : BB.Move.GoodPay BB.Rates.Contract) (J : ℕ) :
    Good J (fun H L => clean L (cubic (high H))) := by
  have h₂ := full_saving hgrh hGood J shapeTwo (by simp)
  have h₄ := full_saving hgrh hGood J shapeFour (by simp)
  have h₆ := full_saving hgrh hGood J shapeSix (by simp)
  simp only [productTwo] at h₂
  simp only [productFour] at h₄
  simp only [productSix] at h₆
  exact good_triples h₂ h₄ h₆

/-- Arbitrary logarithmic savings for the central, unit-restricted prime-power sum,
uniform in the target, the packet weights and the dyadic scale. -/
theorem mangoldt_saving (hgrh : DirichletGRH) (hGood : BB.Move.GoodPay BB.Rates.Contract) (J : ℕ) :
    Good J (fun _ L => clean L vonMangoldt) := by
  intro a
  filter_upwards [cubic_saving hgrh hGood J a,dyadic.eventually r6_large] with k hc hh H L h w hw
  have : R6Large H := hh
  have he : probe H L w (clean L vonMangoldt) = probe H L w (clean L (cubic (high H))) := by
    refine probe_on h.high w fun n hn => ?_
    rw [clean_apply,clean_apply,cubic_here (mem_Ioc.mp hn).2]
  rw [he]
  exact hc L h w hw

end BB.Blocks

end
end

end

/- HBTheta -/
section

/-!
Adapted from WeakChenLi2026S2SieveLower.CentralCount
(local alias PortWangSieveS2SecondCutoffBaseLower.CentralCount),
Goldbach-Proofs 64cc7901a8629e7d3865e45143b165b6924d9e6c, Apache-2.0.
The prime-power removal argument follows logtrusoul's RoughSemiprimeJointTenth.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace BB.Count
open Wang2.Pack (Weight save keep clean clean_apply)
open BB.Pack (Ready)
open BB.Blocks
open Dyadic2k.P3star (mem_properPowerCover)
open ArithmeticFunction (vonMangoldt vonMangoldt_eq_zero_iff)

abbrev thetaWeight := Wang2.Count.thetaWeight
lemma theta_apply (n : ℕ) :
    thetaWeight n = if n.Prime then Real.log n else 0 :=
  Wang2.Count.theta_apply n

lemma proper_remove (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ w : Weight, Ready k L J w →
      |probe H L w (clean L thetaWeight) - probe H L w (clean L vonMangoldt)| ≤ save H a := by
  filter_upwards [Wang2.Count.proper_card (thinPower a),logs.eventually_ge_atTop 16,dyadic.eventually r6_large]
    with k hc hl hh H L h w hw
  have : R6Large H := hh
  have hm := (show Tame H 1 0 vonMangoldt from Wang2.Count.tame_mangoldt H).increase (by linarith : 1 ≤ Real.log H)
    (by decide : 1 ≤ 7) (by decide : 0 ≤ 6)
  refine sparse h hw hl (((hm.kept _).kept _).kept _) ((hm.kept _).kept _) _ hc fun n hn he => ?_
  have hp : thetaWeight n = vonMangoldt n := by
    by_cases hnp : n.Prime
    · simp [thetaWeight,Wang2.Count.thetaWeight,keep,hnp]
    have hh' : vonMangoldt n = 0 := vonMangoldt_eq_zero_iff.mpr
      (fun hv => he (mem_properPowerCover ((mem_Ico.mp hn).2.le.trans h.high) hv hnp))
    simp [thetaWeight,Wang2.Count.thetaWeight,keep,hnp,hh']
  simp only [core,cut_apply,clean_apply,hp]

theorem theta_saving (hgrh : Goldbach.Dyadic2k.HighModulus.DirichletGRH)
    (hGood : BB.Move.GoodPay BB.Rates.Contract) (J : ℕ) :
    Good J (fun _ L => clean L thetaWeight) := by
  intro a
  filter_upwards [proper_remove J (a+1),mangoldt_saving hgrh hGood J (a+1),
    logs.eventually_ge_atTop 2] with k hu hv hl H L h w hw
  simpa only [sub_add_cancel] using (abs_add_le ..).trans
    ((add_le_add (hu L h w hw) (hv L h w hw)).trans (save_join hl a))

end BB.Count
end

end
