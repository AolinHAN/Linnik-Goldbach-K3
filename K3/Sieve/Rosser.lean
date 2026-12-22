import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Rosser weights and the Buchstab identity -/

/-! The ordinary Rosser weights of Appendix A, expressed on finite
sets in decreasing order. The flag true tests odd positions and
yields the upper sieve. No primality assumption is needed here. -/
noncomputable section
open Finset
open scoped Classical
namespace K3.Rosser

def higher (d : Finset ℕ) (p : ℕ) := d.filter (p < ·)
def tested (up : Bool) (k : ℕ) := k%2 = if up then 0 else 1
def incoming (up : Bool) (D : ℝ) (p : ℕ) := up=false ∨ (p:ℝ)^3 < D
def allowedSet (up : Bool) (D : ℝ) (d : Finset ℕ) :=
  ∀ p ∈ d, tested up (higher d p).card →
    (∏ q ∈ higher d p, (q:ℝ))*(p:ℝ)^3 < D

def selected (up : Bool) (D : ℝ) (s : Finset ℕ) := s.powerset.filter (allowedSet up D)
def total (up : Bool) (D : ℝ) (s : Finset ℕ) (g : ℕ → ℝ) :=
  ∑ d ∈ selected up D s, ∏ p ∈ d, -g p
def densityProduct (s : Finset ℕ) (g : ℕ → ℝ) := ∏ p ∈ s, (1-g p)

theorem tested_succ (up : Bool) (k : ℕ) :
    tested up (k+1) ↔ tested (!up) k := by
  cases up <;> simp [tested] <;> omega

theorem above_not_mem {s : Finset ℕ} {p : ℕ} (h : ∀ t ∈ s, t < p) : p ∉ s :=
  fun hp => (h p hp).false

theorem higher_top {d : Finset ℕ} {p : ℕ} (h : ∀ t ∈ d, t < p) :
    higher (insert p d) p = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hu,hv⟩ := mem_filter.mp ht
  rcases mem_insert.mp hu with rfl|hh
  · exact hv.false
  · exact (h _ hh).not_gt hv

theorem higher_tail {p q : ℕ} (h : q < p) (d : Finset ℕ) :
    higher (insert p d) q = insert p (higher d q) := by
  rw [higher,higher,filter_insert,ite_eq_left h]

theorem allowed_insert (up : Bool) (D : ℝ) {p : ℕ} (hp : 0 < p)
    {d : Finset ℕ} (h : ∀ t ∈ d, t < p) :
    allowedSet up D (insert p d) ↔ incoming up D p ∧ allowedSet (!up) (D/p) d := by
  have h0 := above_not_mem h
  have h1 : (0:ℝ) < p := by positivity
  have he (q : ℕ) (hq : q ∈ d) :
      (tested up (higher (insert p d) q).card →
        (∏ t ∈ higher (insert p d) q, (t:ℝ))*(q:ℝ)^3 < D) ↔
      (tested (!up) (higher d q).card → (∏ t ∈ higher d q, (t:ℝ))*(q:ℝ)^3 < D/p) := by
    have hn : p ∉ higher d q := fun ht => h0 (mem_filter.mp ht).1
    rw [higher_tail (h _ hq),card_insert_of_notMem hn,tested_succ,prod_insert hn,
      lt_div_iff₀ h1,mul_assoc,mul_comm (p:ℝ)]
  have ht : (tested up (higher (insert p d) p).card →
      (∏ t ∈ higher (insert p d) p, (t:ℝ))*(p:ℝ)^3 < D) ↔ incoming up D p := by
    rw [higher_top h];cases up <;> simp [incoming,tested]
  constructor
  · intro hv
    exact ⟨ht.mp (hv p (mem_insert_self _ _)),fun q hq =>
      (he q hq).mp (hv q (mem_insert_of_mem hq))⟩
  · rintro ⟨h2,h3⟩ q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact ht.mpr h2
    · exact (he q hq).mpr (h3 q hq)

theorem selected_empty (up : Bool) (D : ℝ) : selected up D ∅ = {∅} := by
  simp [selected,allowedSet]

theorem total_empty (up : Bool) (D : ℝ) (g : ℕ → ℝ) : total up D ∅ g = 1 := by
  rw [total,selected_empty,sum_singleton,prod_empty]

theorem powerset_split {p : ℕ} {s : Finset ℕ} (h : p ∉ s) (f : Finset ℕ → ℝ) :
    (∑ d ∈ (insert p s).powerset, f d) =
      (∑ d ∈ s.powerset, f d) + ∑ d ∈ s.powerset, f (insert p d) := by
  have hd : Disjoint s.powerset (s.powerset.image (insert p)) := by
    refine disjoint_left.mpr fun d hd hg => ?_
    obtain ⟨t,_,rfl⟩ := mem_image.mp hg
    exact h (mem_powerset.mp hd (mem_insert_self _ _))
  have hi : Set.InjOn (insert p : Finset ℕ → Finset ℕ) (s.powerset : Set _) := by
    intro d hd e he hv
    have hh := congrArg (fun t : Finset ℕ => t.erase p) hv
    simpa only [erase_insert (notMem_of_mem_powerset_of_notMem hd h),
      erase_insert (notMem_of_mem_powerset_of_notMem he h)] using hh
  rw [powerset_insert,sum_union hd,sum_image hi]

theorem total_insert (up : Bool) (D : ℝ) (g : ℕ → ℝ) {p : ℕ} (hp : 0 < p)
    {s : Finset ℕ} (h : ∀ t ∈ s, t < p) :
    total up D (insert p s) g =
      total up D s g - g p * if incoming up D p then total (!up) (D/p) s g else 0 := by
  have h0 := above_not_mem h
  simp only [total,selected,sum_filter]
  rw [powerset_split h0,sub_eq_add_neg]
  congr 1
  by_cases hv : incoming up D p
  · rw [ite_eq_left hv,mul_sum,← sum_neg_distrib]
    refine sum_congr rfl fun d hd => ?_
    rw [allowed_insert up D hp (fun _ hx => h _ (mem_powerset.mp hd hx)),and_iff_right hv,
      prod_insert (notMem_of_mem_powerset_of_notMem hd h0),neg_mul]
    split <;> simp
  · rw [ite_eq_right hv,mul_zero,neg_zero]
    refine sum_eq_zero fun d hd => ?_
    rw [allowed_insert up D hp (fun _ hx => h _ (mem_powerset.mp hd hx))]
    simp [hv]

end K3.Rosser
end

/-! The pointwise upper and lower inequalities and the effect of
deleting primes. The latter is a comparison of *relative* errors. -/
noncomputable section
open Finset
open scoped Classical
namespace K3.Rosser

def error (up : Bool) (D : ℝ) (s : Finset ℕ) (g : ℕ → ℝ) :=
  if up then total up D s g - densityProduct s g else densityProduct s g - total up D s g

def relative (up : Bool) (D : ℝ) (s : Finset ℕ) (g : ℕ → ℝ) :=
  error up D s g / densityProduct s g

theorem error_empty (up : Bool) (D : ℝ) (g : ℕ → ℝ) :
    error up D ∅ g = 0 := by simp [error,total_empty,densityProduct]

theorem density_insert {p : ℕ} {s : Finset ℕ} (h : ∀ t ∈ s, t < p) (g : ℕ → ℝ) :
    densityProduct (insert p s) g = densityProduct s g*(1-g p) := by
  rw [densityProduct,prod_insert (above_not_mem h),mul_comm];rfl

theorem error_insert (up : Bool) (D : ℝ) (g : ℕ → ℝ) {p : ℕ} (hp : 0 < p)
    {s : Finset ℕ} (h : ∀ t ∈ s, t < p) :
    error up D (insert p s) g = error up D s g +
      g p * if incoming up D p then error (!up) (D/p) s g else densityProduct s g := by
  unfold error
  rw [total_insert up D g hp h,density_insert h]
  cases up
  · simp only [show incoming false D p from Or.inl rfl,ite_true,Bool.not_false,
      Bool.false_eq_true,ite_false]
    ring
  · by_cases ht : incoming true D p <;> simp [ht] <;> ring

theorem density_nonneg {s : Finset ℕ} {g : ℕ → ℝ} (h : ∀ p ∈ s, g p ≤ 1) :
    0 ≤ densityProduct s g :=
  prod_nonneg fun p hp => sub_nonneg.mpr (h p hp)

theorem density_pos {s : Finset ℕ} {g : ℕ → ℝ} (h : ∀ p ∈ s, g p < 1) :
    0 < densityProduct s g :=
  prod_pos fun p hp => sub_pos.mpr (h p hp)

theorem error_nonneg {s : Finset ℕ} {g : ℕ → ℝ} (h : ∀ p ∈ s, 0 < p ∧ 0 ≤ g p ∧ g p ≤ 1)
    (up : Bool) (D : ℝ) : 0 ≤ error up D s g := by
  induction s using Finset.induction_on_max generalizing up D with
  | empty => rw [error_empty]
  | insert p s hp ih =>
    have ht := h p (mem_insert_self _ _)
    have hs : ∀ q ∈ s, 0 < q ∧ 0 ≤ g q ∧ g q ≤ 1 :=
      fun q hq => h q (mem_insert_of_mem hq)
    rw [error_insert _ _ _ ht.1 hp]
    refine add_nonneg (ih hs _ _) (mul_nonneg ht.2.1 ?_)
    split
    · exact ih hs _ _
    · exact density_nonneg fun q hq => (hs q hq).2.2

theorem both_bounds {s : Finset ℕ} {g : ℕ → ℝ} (h : ∀ p ∈ s, 0 < p ∧ 0 ≤ g p ∧ g p ≤ 1)
    (D : ℝ) : total false D s g ≤ densityProduct s g ∧ densityProduct s g ≤ total true D s g :=
  ⟨sub_nonneg.mp (error_nonneg h false D),sub_nonneg.mp (error_nonneg h true D)⟩

theorem relative_insert (up : Bool) (D : ℝ) {g : ℕ → ℝ} {p : ℕ} (hp : 0 < p)
    {s : Finset ℕ} (h : ∀ t ∈ s, t < p) (hg : ∀ t ∈ s, g t < 1) :
    relative up D (insert p s) g =
      (relative up D s g + g p*(if incoming up D p then relative (!up) (D/p) s g else 1)) /
      (1-g p) := by
  have ht := density_pos hg
  unfold relative
  rw [error_insert _ _ _ hp h,density_insert h,← div_div]
  split <;> rw [add_div,mul_div_assoc]
  rw [div_self ht.ne']

theorem relative_nonneg {s : Finset ℕ} {g : ℕ → ℝ}
    (h : ∀ p ∈ s, 0 < p ∧ 0 ≤ g p ∧ g p < 1) (up : Bool) (D : ℝ) :
    0 ≤ relative up D s g :=
  div_nonneg (error_nonneg (fun p hp =>
    ⟨(h p hp).1,(h p hp).2.1,(h p hp).2.2.le⟩) up D)
    (density_pos (fun p hp => (h p hp).2.2)).le

theorem relative_mono {s t : Finset ℕ} {g : ℕ → ℝ} (hst : s ⊆ t)
    (h : ∀ p ∈ t, 0 < p ∧ 0 ≤ g p ∧ g p < 1) (up : Bool) (D : ℝ) :
    relative up D s g ≤ relative up D t g := by
  induction t using Finset.induction_on_max generalizing s up D with
  | empty =>
    rw [subset_empty.mp hst]
  | insert p t hp ih =>
    have ht := h p (mem_insert_self _ _)
    have hv : ∀ q ∈ t, 0 < q ∧ 0 ≤ g q ∧ g q < 1 :=
      fun q hq => h q (mem_insert_of_mem hq)
    have hu : ∀ q ∈ t, g q < 1 := fun q hq => (hv q hq).2.2
    have hs : 0 < 1-g p := sub_pos.mpr ht.2.2
    rw [relative_insert _ _ ht.1 hp hu]
    by_cases hm : p ∈ s
    · have hsub : s.erase p ⊆ t := by
        intro q hq
        obtain ⟨hne,hq⟩ := mem_erase.mp hq
        exact (mem_insert.mp (hst hq)).resolve_left hne
      have ha : ∀ q ∈ s.erase p, q < p := fun q hq => hp q (hsub hq)
      rw [← insert_erase hm,relative_insert _ _ ht.1 ha (fun q hq => hu q (hsub hq))]
      apply div_le_div_of_nonneg_right _ hs.le
      apply add_le_add (ih hsub hv _ _)
      apply mul_le_mul_of_nonneg_left _ ht.2.1
      split
      · exact ih hsub hv _ _
      · exact le_rfl
    · have hsub : s ⊆ t := by
        intro q hq
        exact (mem_insert.mp (hst hq)).resolve_left (fun he => hm (he ▸ hq))
      apply (ih hsub hv up D).trans
      apply le_trans _ (le_div_self _ hs (sub_le_self _ ht.2.1))
      · apply le_add_of_nonneg_right
        apply mul_nonneg ht.2.1
        split
        · exact relative_nonneg hv _ _
        · exact zero_le_one
      · exact add_nonneg (relative_nonneg hv _ _) (mul_nonneg ht.2.1
          (by split;exact relative_nonneg hv _ _;exact zero_le_one))

end K3.Rosser
end

/-! Support of the two Rosser weights and the prefix condition
(A.15). Distinct admissible prime sets give distinct moduli. -/
noncomputable section
open Finset
open scoped Classical
namespace K3.Rosser

def modulus (d : Finset ℕ) := ∏ p ∈ d, p

def FitsLevel (D : ℝ) (d : Finset ℕ) :=
  (modulus d:ℝ) < D ∧
    ∀ p ∈ d, (modulus (higher d p):ℝ)*(p:ℝ)^2 < D

theorem level_condition {d : Finset ℕ} {D : ℝ} {up : Bool}
    (h0 : 1 < D) (hp : ∀ p ∈ d, 0 < p)
    (hL : up=false → ∀ p ∈ d, (p:ℝ)^2 < D)
    (hs : allowedSet up D d) : FitsLevel D d := by
  induction d using Finset.induction_on_max generalizing D up with
  | empty => simpa only [FitsLevel,modulus,prod_empty,Nat.cast_one,notMem_empty,false_implies,
      implies_true,and_true] using h0
  | insert p d ht ih =>
    have hp0 := hp p (mem_insert_self _ _)
    have hn : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p from hp0)
    have hl : 0 < (p:ℝ) := by positivity
    obtain ⟨hg,ha⟩ := (allowed_insert _ _ hp0 ht).mp hs
    have h2 : (p:ℝ)^2 < D := by
      rcases hg with hu|hu
      · exact hL hu p (mem_insert_self _ _)
      · exact (pow_le_pow_right₀ hn (by decide : 2 ≤ 3)).trans_lt hu
    have h3 : 1 < D/p := (lt_div_iff₀ hl).mpr (by nlinarith only [hn,h2])
    have h4 (hb : (!up)=false) (q : ℕ) (hq : q ∈ d) : (q:ℝ)^2 < D/p := by
      have h5 := hg.resolve_left (by intro hu;rw [hu] at hb;contradiction)
      have hq' : (q:ℝ) ≤ p := Nat.cast_le.mpr (ht q hq).le
      rw [lt_div_iff₀ hl]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hq' 2) hl.le).trans_lt
        (by rw [← pow_succ];exact h5)
    have hv : FitsLevel (D/p) d := ih h3 (fun q hq => hp q (mem_insert_of_mem hq)) h4 ha
    constructor
    · rw [modulus,prod_insert (above_not_mem ht),Nat.cast_mul,mul_comm]
      exact (lt_div_iff₀ hl).mp hv.1
    · intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · simp [higher_top ht,modulus,h2]
      · have hr : p ∉ higher d q := fun hx => above_not_mem ht (mem_filter.mp hx).1
        rw [higher_tail (ht q hq),modulus,prod_insert hr,Nat.cast_mul,mul_assoc,mul_comm (p:ℝ)]
        exact (lt_div_iff₀ hl).mp (hv.2 q hq)

theorem upper_level {s d : Finset ℕ} {D : ℝ} (h0 : 1 < D) (hp : ∀ p ∈ s, p.Prime)
    (hs : d ∈ selected true D s) : FitsLevel D d := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hs
  exact level_condition h0 (fun p h => (hp p (mem_powerset.mp h1 h)).pos) (by simp) h2

theorem lower_level {s d : Finset ℕ} {D : ℝ} (h0 : 1 < D) (hp : ∀ p ∈ s, p.Prime)
    (hz : ∀ p ∈ s, (p:ℝ)^2 < D) (hs : d ∈ selected false D s) : FitsLevel D d := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hs
  exact level_condition h0 (fun p h => (hp p (mem_powerset.mp h1 h)).pos)
    (fun _ p h => hz p (mem_powerset.mp h1 h)) h2

theorem modulus_factors {s d : Finset ℕ} (hp : ∀ p ∈ s, p.Prime)
    {D : ℝ} {up : Bool} (hd : d ∈ selected up D s) : (modulus d).primeFactors = d :=
  Nat.primeFactors_prod (fun p h => hp p (mem_powerset.mp (mem_filter.mp hd).1 h))

theorem modulus_injective {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime) (D : ℝ) (up : Bool) :
    Set.InjOn modulus (selected up D s) := by
  intro d hd e he hv
  exact (modulus_factors hp hd).symm.trans
    ((congrArg Nat.primeFactors hv).trans (modulus_factors hp he))

end K3.Rosser
end

/-! Conversion from products of local weights to the divisibility test
and the reciprocal totient for the main term. -/
noncomputable section
open Finset
open scoped Classical
namespace K3.Rosser

def primeRate (p : ℕ) := 1/((p:ℝ)-1)
def hits (n p : ℕ) : ℝ := if p ∣ n then 1 else 0
def sift (s : Finset ℕ) (n : ℕ) : ℝ := if ∀ p ∈ s, ¬p ∣ n then 1 else 0
def sign (d : Finset ℕ) : ℝ := (-1:ℝ)^d.card

theorem sign_norm (d : Finset ℕ) : |sign d| = 1 := by simp [sign]

theorem hits_bounds (n p : ℕ) : 0 ≤ hits n p ∧ hits n p ≤ 1 := by
  unfold hits;split <;> norm_num

theorem primeRate_bounds {p : ℕ} (h : 2 < p) : 0 ≤ primeRate p ∧ primeRate p < 1 := by
  have ht : (2:ℝ) < p := by exact_mod_cast h
  unfold primeRate
  exact ⟨div_nonneg one_pos.le (by linarith),(div_lt_one (by linarith)).mpr (by linarith)⟩

theorem hits_product (s : Finset ℕ) (n : ℕ) :
    densityProduct s (hits n) = sift s n := by
  unfold densityProduct sift
  split
  · next h => exact prod_eq_one fun p hp => by simp [hits,h p hp]
  · next h =>
    push Not at h
    obtain ⟨p,hp,hd⟩ := h
    exact prod_eq_zero hp (by simp [hits,hd])

theorem sift_bracket {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime) (D : ℝ) (n : ℕ) :
    total false D s (hits n) ≤ sift s n ∧ sift s n ≤ total true D s (hits n) := by
  rw [← hits_product]
  exact both_bounds (fun p h => ⟨(hp p h).pos,hits_bounds _ _⟩) _

theorem insert_coprime {s : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hs : ∀ q ∈ s, q.Prime) (h : p ∉ s) : p.Coprime (modulus s) := by
  unfold modulus
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [prod_insert hq,Nat.coprime_mul_iff_right]
    have hv := not_or.mp (mt mem_insert.mpr h)
    exact ⟨(Nat.coprime_primes hp (hs q (mem_insert_self _ _))).mpr hv.1,
      ih (fun t ht => hs _ (mem_insert_of_mem ht)) hv.2⟩

theorem modulus_dvd {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) (n : ℕ) :
    modulus s ∣ n ↔ ∀ q ∈ s, q ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p s h ih =>
    have hm := hs p (mem_insert_self _ _)
    have hn : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have he : modulus (insert p s) = p*modulus s := prod_insert h
    rw [he,forall_mem_insert,← ih hn]
    exact ⟨fun g => ⟨(dvd_mul_right _ _).trans g,(dvd_mul_left _ _).trans g⟩,
      fun g => (insert_coprime hm hn h).mul_dvd_of_dvd_of_dvd g.1 g.2⟩

theorem totient_modulus {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) :
    ((modulus s).totient:ℝ) = ∏ p ∈ s, ((p:ℝ)-1) := by
  induction s using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p s h ih =>
    have hm := hs p (mem_insert_self _ _)
    have hn : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have he : modulus (insert p s) = p*modulus s := prod_insert h
    rw [he,Nat.totient_mul (insert_coprime hm hn h),Nat.totient_prime hm,Nat.cast_mul,
      Nat.cast_sub hm.one_le,Nat.cast_one,ih hn,prod_insert h]

theorem test_product {d : Finset ℕ} (hp : ∀ p ∈ d, p.Prime) (n : ℕ) :
    (∏ p ∈ d, -hits n p) = sign d * hits n (modulus d) := by
  rw [sign,prod_neg]
  conv_rhs => simp only [hits,modulus_dvd hp]
  by_cases h : ∀ p ∈ d, p ∣ n
  · have he : ∏ p ∈ d, hits n p = 1 := prod_eq_one fun p ht => ite_eq_left (h _ ht)
    rw [he,ite_eq_left h]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨p,ht,hn⟩ := h
    rw [prod_eq_zero ht (show hits n p=0 from ite_eq_right hn)]

theorem rate_product {d : Finset ℕ} (hp : ∀ p ∈ d, p.Prime) :
    (∏ p ∈ d, -primeRate p) = sign d / (modulus d).totient := by
  rw [totient_modulus hp,sign,prod_neg]
  simp only [primeRate,div_eq_mul_inv,one_mul,prod_inv_distrib]

theorem total_hits {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime) (up : Bool) (D : ℝ) (n : ℕ) :
    total up D s (hits n) = ∑ d ∈ selected up D s, sign d * hits n (modulus d) :=
  sum_congr rfl fun _ hd => test_product (fun p h =>
    hp p (mem_powerset.mp (mem_filter.mp hd).1 h)) _

theorem total_rate {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime) (up : Bool) (D : ℝ) :
    total up D s primeRate = ∑ d ∈ selected up D s, sign d / (modulus d).totient :=
  sum_congr rfl fun _ hd => rate_product (fun p h =>
    hp p (mem_powerset.mp (mem_filter.mp hd).1 h))

end K3.Rosser
end

/-! Appendix A. Three applications of Buchstab's identity. All
divisibility tests are performed on the original integer. The
primes already extracted are strictly larger than every sifting
prime at the corresponding stage. -/
noncomputable section
open Finset
open scoped Classical
namespace K3.Rosser

def below (s : Finset ℕ) (p : ℕ) := s.filter (· < p)

theorem sift_empty (n : ℕ) : sift ∅ n = 1 := by simp [sift]

theorem sift_insert (p : ℕ) (s : Finset ℕ) (n : ℕ) :
    sift (insert p s) n = sift s n - hits n p * sift s n := by
  by_cases h : p ∣ n <;> simp [sift,hits,h]

theorem below_insert {p q : ℕ} (h : q < p) (s : Finset ℕ) :
    below (insert p s) q = below s q := by
  rw [below,filter_insert,ite_eq_right h.asymm];rfl

theorem buchstab_point (u s : Finset ℕ) (n : ℕ) :
    sift (u ∪ s) n = sift u n - ∑ p ∈ s, hits n p * sift (u ∪ below s p) n := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s hp ih =>
    have h0 := above_not_mem hp
    have ht : below (insert p s) p = s := by
      rw [below,filter_insert,ite_eq_right (lt_irrefl _),filter_true_of_mem]
      exact fun j hj => hp _ hj
    rw [union_insert,sift_insert,sum_insert h0,ht]
    have h : (∑ q ∈ s, hits n q * sift (u ∪ below (insert p s) q) n) =
        ∑ q ∈ s, hits n q * sift (u ∪ below s q) n :=
      sum_congr rfl fun q hq => by rw [below_insert (hp q hq)]
    rw [h]
    linarith only [ih]

theorem hits_coprime {p d : ℕ} (h : p.Coprime d) (n : ℕ) :
    hits n d * hits n p = hits n (d*p) := by
  have he : d*p ∣ n ↔ d ∣ n ∧ p ∣ n := by
    exact ⟨fun ht => ⟨(dvd_mul_right _ _).trans ht,(dvd_mul_left _ _).trans ht⟩,
      fun ht => h.symm.mul_dvd_of_dvd_of_dvd ht.1 ht.2⟩
  by_cases hd : d ∣ n <;> by_cases hp : p ∣ n <;> simp [hits,he,hd,hp]

variable {ι : Type*}

def siftCount (t : Finset ι) (f : ι → ℕ) (d : ℕ) (s : Finset ℕ) :=
  ∑ i ∈ t, hits (f i) d * sift s (f i)

theorem buchstab (t : Finset ι) (f : ι → ℕ) (d : ℕ) (u s : Finset ℕ)
    (hc : ∀ p ∈ s, p.Coprime d) :
    siftCount t f d (u ∪ s) = siftCount t f d u -
      ∑ p ∈ s, siftCount t f (d*p) (u ∪ below s p) := by
  unfold siftCount
  rw [sum_comm (s:=s),← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [buchstab_point,mul_sub,mul_sum]
  congr 1
  exact sum_congr rfl fun p hp => by rw [← mul_assoc,hits_coprime (hc p hp)]

def first (t : Finset ι) (f : ι → ℕ) (u s : Finset ℕ) :=
  ∑ p ∈ s, siftCount t f p u

def second (t : Finset ι) (f : ι → ℕ) (u s : Finset ℕ) :=
  ∑ p ∈ s, ∑ q ∈ below s p, siftCount t f (p*q) u

def third (t : Finset ι) (f : ι → ℕ) (u s : Finset ℕ) :=
  ∑ p ∈ s, ∑ q ∈ below s p, ∑ r ∈ below (below s p) q,
    siftCount t f (p*q*r) (u ∪ below (below (below s p) q) r)

theorem three_buchstab (t : Finset ι) (f : ι → ℕ) (u s : Finset ℕ)
    (hp : ∀ p ∈ s, p.Prime) :
    siftCount t f 1 (u ∪ s) = siftCount t f 1 u -
      first t f u s + second t f u s - third t f u s := by
  have h1 (p : ℕ) (h : p ∈ s) (q : ℕ) (hq : q ∈ below s p) : q.Coprime p :=
    (Nat.coprime_primes (hp _ (mem_filter.mp hq).1) (hp p h)).mpr (mem_filter.mp hq).2.ne
  have h2 (p : ℕ) (h : p ∈ s) (q : ℕ) (hq : q ∈ below s p)
      (r : ℕ) (hr : r ∈ below (below s p) q) : r.Coprime (p*q) :=
    Nat.coprime_mul_iff_right.mpr
      ⟨h1 p h r (mem_filter.mp hr).1,
      h1 q (mem_filter.mp hq).1 r (mem_filter.mpr
        ⟨(mem_filter.mp (mem_filter.mp hr).1).1,(mem_filter.mp hr).2⟩)⟩
  rw [buchstab t f 1 u s (fun _ _ => Nat.coprime_one_right _)]
  simp only [one_mul]
  have ht (p : ℕ) (h : p ∈ s) : siftCount t f p (u ∪ below s p) =
      siftCount t f p u - ((∑ q ∈ below s p, siftCount t f (p*q) u) -
        ∑ q ∈ below s p, ∑ r ∈ below (below s p) q,
          siftCount t f (p*q*r) (u ∪ below (below (below s p) q) r)) := by
    rw [buchstab _ _ _ _ _ (h1 p h),← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun q hq => buchstab _ _ _ _ _ (h2 p h q hq)
  rw [sum_congr rfl ht,sum_sub_distrib,sum_sub_distrib,first,second,third]
  ring

end K3.Rosser
end

/-! Greedy placement in two factors under the prefix condition
(A.15). The stronger assertion below retains fixed slack, so it
also applies after replacing primes by upper endpoints. -/
noncomputable section
open Finset
open scoped Classical
namespace K3.Rosser

def batch (s : Finset ℕ) (f : ℕ → ℝ) := ∏ p ∈ s, f p

def fits (s : Finset ℕ) (f : ℕ → ℝ) (D : ℝ) :=
  ∀ p ∈ s, batch (higher s p) f * (f p)^2 ≤ D

def splitInto (s : Finset ℕ) (f : ℕ → ℝ) (A B : ℝ) :=
  ∃ u v : Finset ℕ, Disjoint u v ∧ u ∪ v=s ∧ batch u f ≤ A ∧ batch v f ≤ B

theorem large_slot {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c^2 ≤ a*b) :
    c ≤ a ∨ c ≤ b := by
  by_contra! h
  rw [sq] at hc
  exact hc.not_gt ((mul_le_mul_of_nonneg_right h.1.le hb).trans_lt
    (mul_lt_mul_of_pos_left h.2 (ha.trans_lt h.1)))

theorem fits_tail {s : Finset ℕ} {f : ℕ → ℝ} {D : ℝ} {p : ℕ}
    (hp : ∀ q ∈ s, q < p) (hf : 0 < f p) (hs : fits (insert p s) f D) :
    fits s f (D / f p) := by
  intro q hq
  have ht := hs q (mem_insert_of_mem hq)
  have h : p ∉ higher s q := fun hm => above_not_mem hp (mem_filter.mp hm).1
  rw [higher_tail (hp _ hq),batch,prod_insert h,mul_assoc] at ht
  rw [le_div_iff₀' hf]
  exact ht

theorem greedy_two {s : Finset ℕ} {f : ℕ → ℝ} {D A B : ℝ}
    (hf : ∀ p ∈ s, 0 < f p) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hD : D ≤ A*B) (hs : fits s f D) : splitInto s f A B := by
  induction s using Finset.induction_on_max generalizing D A B with
  | empty => exact ⟨∅,∅,disjoint_empty_left _,by simp,by simpa [batch] using hA,by simpa [batch] using hB⟩
  | insert p s hp ih =>
    have hu := hf p (mem_insert_self _ _)
    have hx := fits_tail hp hu hs
    have hy : ∀ q ∈ s, 0 < f q := fun q hq => hf _ (mem_insert_of_mem hq)
    have hz : f p ^ 2 ≤ A*B := by
      have h := hs p (mem_insert_self _ _)
      rw [higher_top hp,batch,prod_empty,one_mul] at h
      exact h.trans hD
    rcases large_slot (zero_le_one.trans hA) (zero_le_one.trans hB) hz with h|h
    · have ha : 1 ≤ A / f p := (one_le_div hu).mpr h
      have hd : D / f p ≤ A / f p * B := by
        rw [div_mul_eq_mul_div];exact div_le_div_of_nonneg_right hD hu.le
      obtain ⟨u,v,hd',hse,hu',hv⟩ := ih hy ha hB hd hx
      have hm : p ∉ u ∪ v := hse.symm ▸ above_not_mem hp
      obtain ⟨h1,h2⟩ := not_or.mp (mt mem_union.mpr hm)
      refine ⟨insert p u,v,disjoint_insert_left.mpr ⟨h2,hd'⟩,by rw [insert_union,hse],?_,hv⟩
      rw [batch,prod_insert h1]
      exact (le_div_iff₀' hu).mp hu'
    · have hb : 1 ≤ B / f p := (one_le_div hu).mpr h
      have hd : D / f p ≤ A * (B / f p) := by
        rw [← mul_div_assoc];exact div_le_div_of_nonneg_right hD hu.le
      obtain ⟨u,v,hd',hse,hu',hv⟩ := ih hy hA hb hd hx
      have hm : p ∉ u ∪ v := hse.symm ▸ above_not_mem hp
      obtain ⟨h1,h2⟩ := not_or.mp (mt mem_union.mpr hm)
      refine ⟨u,insert p v,disjoint_insert_right.mpr ⟨h1,hd'⟩,by rw [union_insert,hse],hu',?_⟩
      rw [batch,prod_insert h2]
      exact (le_div_iff₀' hu).mp hv

theorem dyadic_fits {s : Finset ℕ} {f : ℕ → ℝ} {D : ℝ}
    (hf : ∀ p ∈ s, 0 < f p ∧ f p ≤ 2*p) (hs : FitsLevel D s) :
    fits s f (2^(s.card+2)*D) := by
  intro p hp
  have ht : higher s p ⊆ s := filter_subset _ _
  have hu : batch (higher s p) f ≤ 2^s.card * (modulus (higher s p):ℝ) := by
    apply (prod_le_prod₀ (s:=higher s p) (fun q hq => (hf q (ht hq)).1.le)
      (fun q hq => (hf q (ht hq)).2)).trans
    rw [prod_mul_distrib,prod_const,modulus,Nat.cast_prod]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_card ht))
      (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  apply (mul_le_mul hu (pow_le_pow_left₀ (hf _ hp).1.le (hf _ hp).2 2)
    (by positivity) (by positivity)).trans
  rw [pow_add,mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs.2 p hp).le (by positivity : 0 ≤
    (2:ℝ)^s.card*2^2))
  exact le_of_eq (by ring)

theorem dyadic_allocation {s : Finset ℕ} {f : ℕ → ℝ} {D A B : ℝ}
    (hf : ∀ p ∈ s, 0 < f p ∧ f p ≤ 2*p) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hD : 2^(s.card+2)*D ≤ A*B) (hs : FitsLevel D s) : splitInto s f A B :=
  greedy_two (fun _ hp => (hf _ hp).1) hA hB hD (dyadic_fits hf hs)

end K3.Rosser
end
