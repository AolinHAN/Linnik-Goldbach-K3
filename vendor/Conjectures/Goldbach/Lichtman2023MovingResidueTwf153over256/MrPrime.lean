import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrAction

/- Local change for Appendix A. Carry an arbitrary shell predicate P through the cubic identity. -/

/-!
Cubic Heath-Brown splitting for moving residues. Adapted from the HBPrime
section of Goldbach-Proofs, PortWangSieveSbbSameBandPairLowerPremise.HBTheta
(Apache-2.0), with the following original credits.
Adapted from the Goldbach-Proofs contributors' module
Conjectures.Goldbach.WeakChenLi2026S2SieveLower.PrimeDistribution
(local alias Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.PrimeDistribution),
goldbach-proofs 64cc7901a8629e7d3865e45143b165b6924d9e6c (Apache-2.0).
Adapted from logtrusoul's Conjectures.Goldbach.RoughSemiprimeJointTenth.PrimeDistribution
in goldbach-proofs, commit 535756d182695a46dcc52db63def774131db933d (Apache-2.0).
-/

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (Weight save clean clean_apply)
open ArithmeticFunction (vonMangoldt)
open BB.Blocks (cut cut_mem cut_apply cut_sum smooth smooth_unit bottom low Tame Kind basic
  basic_tame tiny_prod tiny_five tame_five unit_prod save_nonneg consecutive clean_prod
  prod_on sum_save save_join logs dyadic keep_add keep_sub cubic cubic_identity triple
  rowTwo rowFour rowSix shapeTwo shapeFour shapeSix)
open scoped Classical

namespace MR
variable {P : ℕ → Shell → Prop}
namespace HB

variable {ι : Type*} {s : Finset ι} {H W a : ℕ} {X : ι → Weight} {x : Shell} {ε : ℝ}

/-- A product of at most six small factors vanishes on every live shell. -/
lemma tiny_empty [R6Large H] (h : Site ε H x)
    (hs : s.card ≤ 6) (ht : ∀ i ∈ s, Wang2.Pack.Capped H bottom (X i)) :
    probe H x (∏ i ∈ s, X i) = 0 := by
  have he : cut x.lo x.hi (∏ i ∈ s, X i) = 0 := by
    ext n
    change _ = (0:ℝ)
    by_contra hn
    have hm := (mem_Ioc.mp (cut_mem hn).1).1
    have hu : (s.card:ℝ) ≤ 6 := by exact_mod_cast hs
    have h₁ := ((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 64) (by norm_num)).power 3).times
      (tiny_prod ht n (cut_mem hn).2)
    have h₂ : 64^3*n ≤ H := by
      exact_mod_cast (h₁.raise (b:=1) (by unfold bottom r6ι; linarith)).le.trans_eq (Real.rpow_one _)
    have := h.low
    omega
  simp [probe, he]

def Wide (H W : ℕ) (F : Weight) : Prop := ∃ A : Weight,
  R3Increasing A ∧ Tame H 1 0 A ∧ F = big H W A

def Mid (H W : ℕ) (F : Weight) : Prop := ∃ i, F = centralLeaf H W i

structure Leaf (H W : ℕ) (F : Weight) : Prop where
  tame : Tame H 1 0 F
  unit : Wang2.Pack.Unit W F
  range : Mid H W F ∨ Wide H W F ∨ Wang2.Pack.Capped H bottom F

/-- Split at the two cutoffs. The truncated Möbius factor has no upper piece. -/
def leaves (H W : ℕ) (i : Kind) : Fin 3 → Weight
  | 0 => smooth W 0 (low H) (basic i)
  | 1 => centralLeaf H W i
  | 2 => if i = .mob then 0 else big H W (basic i)

lemma leafwise (hl : 1 ≤ Real.log H) (W : ℕ) (i : Kind) (j : Fin 3) :
    Leaf H W (leaves H W i j) := by
  have ht := basic_tame hl i
  fin_cases j
  · change Leaf H W (smooth W 0 (low H) (basic i))
    refine ⟨(ht.kept _).kept _, smooth_unit _ _ _ _, Or.inr (Or.inr ?_)⟩
    intro n hn
    exact ⟨by positivity, (Nat.cast_le.mpr (mem_Ioc.mp (cut_mem hn).1).2).trans
      (Nat.floor_le (by positivity : 0 ≤ (H:ℝ)^bottom))⟩
  · exact ⟨(ht.kept _).kept _, smooth_unit _ _ _ _, Or.inl ⟨i, rfl⟩⟩
  · change Leaf H W (if i = .mob then 0 else big H W (basic i))
    split
    · have := zero_le_one.trans hl
      refine ⟨fun n hn => by simp only [zero_apply, abs_zero]; positivity, ?_, Or.inr (Or.inr ?_)⟩
      · intro n hn; simp at hn
      · intro n hn; simp at hn
    · rename_i h
      have hi : R3Increasing (basic i) := by
        cases i
        · exact r3_zeta_increasing
        · contradiction
        exact r3_log_increasing
      exact ⟨(ht.kept _).kept _, smooth_unit _ _ _ _, Or.inr (Or.inl ⟨_, hi, ht, rfl⟩)⟩

def fullLeaf (H : ℕ) (i : Kind) := if i = .mob then truncatedMoebius (high H) else basic i

lemma combine_leaves [R6Large H] (W : ℕ) (i : Kind) (n : ℕ) (hn : n ∈ Ioc 0 H) :
    (∑ j, leaves H W i j) n = clean W (fullLeaf H i) n := by
  have h₁ : low H ≤ high H := Nat.floor_mono (r6_mono (by norm_num [bottom, top] : bottom ≤ top))
  have h₂ : high H ≤ H := by
    have he := (Nat.floor_le (by positivity : 0 ≤ (H:ℝ)^top)).trans
      ((r6_mono (by norm_num [top] : top ≤ 1)).trans_eq (Real.rpow_one _))
    exact_mod_cast he
  rw [Fin.sum_univ_three]
  change (smooth W 0 (low H) (basic i) + centralLeaf H W i +
    (if i = .mob then 0 else big H W (basic i))) n = _
  rw [centralLeaf, consecutive (Nat.zero_le _) h₁]
  by_cases hi : i = .mob
  · subst i
    rw [ite_eq_left rfl, add_zero, fullLeaf, ite_eq_left rfl, smooth, cut_apply, clean_apply, clean_apply]
    change _ = if W.Coprime n then (if n ≤ high H then basic .mob n else 0) else 0
    simp only [mem_Ioc, (mem_Ioc.mp hn).1, true_and]
    split_ifs <;> rfl
  rw [ite_eq_right hi, big, consecutive (Nat.zero_le _) h₂, fullLeaf, ite_eq_right hi, smooth, cut_apply, ite_eq_left hn]

structure Cases (H : ℕ) (x : Shell) (a : ℕ) : Prop where
  middle : ∀ (i : Kind) (V : Weight), Tame H 5 4 V →
      |probe H x (centralLeaf H x.W i * V)| ≤ save H a
  paired : ∀ A B V : Weight, R3Increasing A → R3Increasing B →
      Tame H 1 0 A → Tame H 1 0 B → Tame H 5 4 V → Wang2.Pack.Unit x.W V →
      ShortRest H V → |probe H x (big H x.W A * big H x.W B * V)| ≤ save H a
  single : ∀ A V : Weight, R3Increasing A → Tame H 5 4 V → Wang2.Pack.Unit x.W V →
      Wang2.Pack.Capped H (125/1000) V → ∀ b c : ℕ, |probe H x (smooth x.W b c A * V)| ≤ save H a

/-- After removing two wide factors, at most four remain. If their product
is at most the high cutoff and none is middle, all contributing factors are small. -/
lemma short_rest_of_leaves [R6Large H] (hs : s.card ≤ 4)
    (h : ∀ i ∈ s, Leaf H W (X i)) (hm : ∀ i ∈ s, ¬ Mid H W (X i)) :
    ShortRest H (∏ i ∈ s, X i) := by
  intro n hn hn'
  have ht (i) (hi : i ∈ s) : Wang2.Pack.Capped H bottom (X i) := by
    refine ((h i hi).range.resolve_left (hm i hi)).resolve_left ?_
    rintro ⟨A, _, _, hA⟩
    rw [← mul_prod_erase s X hi, hA] at hn
    obtain ⟨x, y, rfl, hx, hy⟩ := Wang2.Pack.mul_item hn
    exact not_lt_of_ge ((Nat.le_mul_of_pos_right x (Wang2.Pack.pos hy)).trans hn')
      (mem_Ioc.mp (cut_mem hx).1).1
  have hu : (s.card:ℝ) ≤ 4 := by exact_mod_cast hs
  exact (tiny_prod ht n hn).raise (by unfold bottom; linarith)

lemma Cases.placed [R6Large H] (hc : Cases H x a) (hl : 1 ≤ Real.log H)
    {F : Weight} (hf : Wide H x.W F) (hs : s.card ≤ 5)
    (h : ∀ i ∈ s, Leaf H x.W (X i)) (hm : ∀ i ∈ s, ¬ Mid H x.W (X i)) :
    |probe H x (F * ∏ i ∈ s, X i)| ≤ save H a := by
  obtain ⟨A, ha, ht, rfl⟩ := hf
  by_cases hw : ∃ i ∈ s, Wide H x.W (X i)
  · obtain ⟨i, hi, B, hb, hb', he⟩ := hw
    rw [← mul_prod_erase s X hi, he, ← mul_assoc]
    have hh (j) (hj : j ∈ s.erase i) := h j (mem_of_mem_erase hj)
    exact hc.paired _ _ _ ha hb ht hb'
      (tame_five hl ((card_le_card (erase_subset i s)).trans hs) (fun j hj => (hh j hj).tame))
      (unit_prod (fun j hj => (hh j hj).unit))
      (short_rest_of_leaves (by rw [card_erase_of_mem hi]; omega) hh
        (fun j hj => hm j (mem_of_mem_erase hj)))
  have he (i) (hi : i ∈ s) : Wang2.Pack.Capped H bottom (X i) :=
    ((h i hi).range.resolve_left (hm i hi)).resolve_left (fun ht => hw ⟨i, hi, ht⟩)
  exact hc.single _ _ ha (tame_five hl hs (fun j hj => (h j hj).tame))
    (unit_prod (fun j hj => (h j hj).unit)) (tiny_five hs he) _ _

lemma Cases.enough [R6Large H] (hc : Cases H x a) (h : Site ε H x)
    (hl : 1 ≤ Real.log H) (hs : s.card ≤ 6)
    (he : ∀ i ∈ s, Leaf H x.W (X i)) :
    |probe H x (∏ i ∈ s, X i)| ≤ save H a := by
  have hv (i) (hi : i ∈ s) : (s.erase i).card ≤ 5 := by rw [card_erase_of_mem hi]; omega
  by_cases hm : ∃ i ∈ s, Mid H x.W (X i)
  · obtain ⟨i, hi, j, hj⟩ := hm
    rw [← mul_prod_erase s X hi, hj]
    exact hc.middle _ _ (tame_five hl (hv i hi) (fun x hx => (he x (mem_of_mem_erase hx)).tame))
  push Not at hm
  by_cases hw : ∃ i ∈ s, Wide H x.W (X i)
  · obtain ⟨i, hi, hf⟩ := hw
    rw [← mul_prod_erase s X hi]
    exact hc.placed hl hf (hv i hi) (fun _ hj => he _ (mem_of_mem_erase hj))
      (fun _ hj => hm _ (mem_of_mem_erase hj))
  rw [tiny_empty h hs (fun i hi =>
    ((he i hi).range.resolve_left (hm i hi)).resolve_left (fun hx => hw ⟨i, hi, hx⟩)), abs_zero]
  exact save_nonneg _ _

lemma assemble [Fintype ι] [R6Large H] (x : Shell) (t : ι → Kind) :
    probe H x (clean x.W (∏ i, fullLeaf H (t i))) =
      ∑ y : ι → Fin 3, probe H x (∏ i, leaves H x.W (t i) (y i)) := by
  rw [clean_prod]
  have he : probe H x (∏ i, clean x.W (fullLeaf H (t i))) =
      probe H x (∏ i, ∑ j, leaves H x.W (t i) j) := by
    apply probe_on
    intro n hn
    exact prod_on (fun i _ d hd => (combine_leaves x.W (t i) d hd).symm) hn
  rw [he, Fintype.prod_sum (fun i j => leaves H x.W (t i) j)]
  simp only [probe, cut_sum, action_sum]

def Good (ε : ℝ) (P : ℕ → Shell → Prop) (F : ℕ → ℕ → Weight) : Prop :=
  ∀ a : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → P H x → |probe H x (F H x.W)| ≤ save H a

theorem full_saving [Fintype ι] (hs : SingleBound ε P) (hw : WideBound ε P)
    (hm : MidBound ε P) (t : ι → Kind) (ht : Fintype.card ι ≤ 6) :
    Good ε P (fun H W => clean W (∏ i, fullLeaf H (t i))) := by
  intro a
  filter_upwards [hs (a+1), hw (a+1), hm (a+1), logs.eventually_ge_atTop 1,
    logs.eventually_ge_atTop ((univ : Finset (ι → Fin 3)).card:ℝ), dyadic.eventually r6_large]
    with k h₁ h₂ h₃ hl hu hh H x h hP
  have : R6Large H := hh
  have hc : Cases H x (a+1) := ⟨h₃ x h hP, h₂ x h hP, h₁ x h hP⟩
  rw [assemble]
  refine sum_save _ _ (zero_lt_one.trans_le hl) (b:=1) (by rw [pow_one]; exact hu) ?_
  intro y _
  exact hc.enough h hl (by simpa using ht) (fun i _ => leafwise hl x.W (t i) (y i))

/-- Since three times the upper exponent exceeds one, the cubic remainder
vanishes throughout the interval of the probe. -/
lemma cubic_here {H n : ℕ} [hh : R6Large H] (hn : n ≤ H) :
    vonMangoldt n = cubic (high H) n := by
  have he : (H:ℝ) < ((H:ℝ)^top)^3 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact (Real.rpow_one _).symm.trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt hh.large (by norm_num [top]))
  have hu : (H:ℝ) < (((high H + 1 : ℕ):ℝ))^3 := by
    rw [Nat.cast_add, Nat.cast_one]
    exact he.trans_le (pow_le_pow_left₀ (by positivity) (Nat.lt_floor_add_one _).le _)
  exact cubic_identity (hn.trans_lt (by exact_mod_cast hu))

lemma productTwo (H : ℕ) : (∏ i, fullLeaf H (shapeTwo i)) = rowTwo (high H) := by
  rw [Fin.prod_univ_two]; rfl

lemma productFour (H : ℕ) : (∏ i, fullLeaf H (shapeFour i)) = rowFour (high H) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_two]; rfl

lemma productSix (H : ℕ) : (∏ i, fullLeaf H (shapeSix i)) = rowSix (high H) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_two]; rfl

variable {F G : ℕ → ℕ → Weight}

lemma Good.add (h : Good ε P F) (h' : Good ε P G) : Good ε P (fun H W => F H W + G H W) := by
  intro a
  filter_upwards [h (a+1), h' (a+1), logs.eventually_ge_atTop 2] with k hf hg hl H x hx hP
  rw [probe_add]
  exact (abs_add_le ..).trans ((add_le_add (hf x hx hP) (hg x hx hP)).trans (save_join hl a))

lemma Good.sub (h : Good ε P F) (h' : Good ε P G) : Good ε P (fun H W => F H W - G H W) := by
  intro a
  filter_upwards [h (a+1), h' (a+1), logs.eventually_ge_atTop 2] with k hf hg hl H x hx hP
  rw [probe_sub]
  exact (abs_sub ..).trans ((add_le_add (hf x hx hP) (hg x hx hP)).trans (save_join hl a))

lemma good_triples {X Y Z : ℕ → Weight}
    (h₂ : Good ε P (fun H W => clean W (X H)))
    (h₄ : Good ε P (fun H W => clean W (Y H)))
    (h₆ : Good ε P (fun H W => clean W (Z H))) :
    Good ε P (fun H W => clean W (triple (X H) - triple (Y H) + Z H)) := by
  unfold clean at h₂ h₄ h₆ ⊢
  simp only [triple, keep_add, keep_sub]
  exact Good.add (Good.sub (Good.add (Good.add h₂ h₂) h₂) (Good.add (Good.add h₄ h₄) h₄)) h₆

lemma cubic_saving (hs : SingleBound ε P) (hw : WideBound ε P) (hm : MidBound ε P) :
    Good ε P (fun H W => clean W (cubic (high H))) := by
  have h₂ := full_saving hs hw hm shapeTwo (by simp)
  have h₄ := full_saving hs hw hm shapeFour (by simp)
  have h₆ := full_saving hs hw hm shapeSix (by simp)
  simp only [productTwo] at h₂
  simp only [productFour] at h₄
  simp only [productSix] at h₆
  exact good_triples h₂ h₄ h₆

end HB

/-- The single, paired and middle estimates suffice for the prime-power shell. -/
theorem shell_of_cases {ε : ℝ} (hs : SingleBound ε P) (hw : WideBound ε P)
    (hm : MidBound ε P) : ShellBound ε P := by
  intro a
  filter_upwards [HB.cubic_saving hs hw hm a, dyadic.eventually r6_large] with k hc hh H x h hP
  have : R6Large H := hh
  have he : probe H x (clean x.W vonMangoldt) = probe H x (clean x.W (cubic (high H))) := by
    refine probe_on fun n hn => ?_
    rw [clean_apply, clean_apply, HB.cubic_here (mem_Ioc.mp hn).2]
  rw [he]
  exact hc x h hP

end MR
end
