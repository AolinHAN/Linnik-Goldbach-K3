import K3.PrimePairs.Allocation

/-! # Separation of the modulus weights after the three extractions -/

/-! Finite linear forms on functions of a modulus. Adjoining a
prescribed prime to a factor enlarges its support and costs at
most the number of prime divisors of the resulting integer. -/
noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors


abbrev Test := ℕ → ℂ
abbrev Form := Test → ℂ

def series (s : Bag) (a : Test) : Form := fun f => ∑ n ∈ s, a n*f n
def adjoin (s : Bag) (u : Form) : Form :=
  fun f => ∑ p ∈ s, u (fun n => f (p*n))
def three (q r s : Form) (f : Test) :=
  q (fun i => r (fun j => s (fun k => f (i*j*k))))

def Within (L : ℕ) (W A : ℝ) (s : Bag) :=
  ∀ n ∈ s, 0 < n ∧ n.Coprime L ∧ above W n ∧ (n:ℝ) ≤ A

def Control (L : ℕ) (W A B : ℝ) (u : Form) :=
  ∃ s a, Within L W A s ∧ (∀ n ∈ s, ‖a n‖ ≤ B) ∧ u = series s a

def atOne : Form := fun f => f 1
def PrimeGroup (L : ℕ) (W H : ℝ) (s : Bag) :=
  ∀ p ∈ s, p.Prime ∧ ¬p ∣ L ∧ W ≤ p ∧ (p:ℝ) ≤ H

variable {N L : ℕ} {W A B C D H : ℝ} {s t : Bag}

theorem one_ok (L : ℕ) (W A B : ℝ) (ha : 1 ≤ A) (hb : 1 ≤ B) :
    Control L W A B atOne := by
  refine ⟨{1},fun _ => 1,?_,by simpa using hb,?_⟩
  · intro n hn
    rw [mem_singleton] at hn
    subst n
    exact ⟨by decide,Nat.coprime_one_left _,above_one _,by simpa using ha⟩
  · funext f
    simp [atOne,series]

theorem above_mul {n m : ℕ} (h1 : above W n) (h2 : above W m) : above W (n*m) :=
  fun p hp h => (hp.dvd_mul.mp h).elim (h1 p hp) (h2 p hp)

theorem PrimeGroup.relax (h : PrimeGroup L W H s) (ht : C ≤ W) :
    PrimeGroup L C H s := fun p hp =>
  ⟨(h p hp).1,(h p hp).2.1,ht.trans (h p hp).2.2.1,(h p hp).2.2.2⟩

theorem attached (hp : PrimeGroup L W H s) (ht : Within L W A t) :
    Within L W (H*A) ((s ×ˢ t).image (fun i => i.1*i.2)) := by
  intro _ hn
  obtain ⟨⟨p,m⟩,he,rfl⟩ := mem_image.mp hn
  obtain ⟨h1,h2,h3,h4⟩ := hp p (mem_product.mp he).1
  obtain ⟨h5,h6,h7,h8⟩ := ht m (mem_product.mp he).2
  have h9 : above W p := by
    intro z hz hd
    rwa [(Nat.prime_dvd_prime_iff_eq hz h1).mp hd]
  exact ⟨Nat.mul_pos h1.pos h5,(h1.coprime_iff_not_dvd.mpr h2).mul_left h6,
    above_mul h9 h7,by
      rw [Nat.cast_mul]
      exact mul_le_mul h4 h8 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h4)⟩

theorem support_count {n : ℕ} (h : n ≤ N) (hn : 0 < n) (hl : 1 ≤ logn N) :
    (n.primeFactors.card:ℝ) ≤ 3*logn N := by
  have hu : 2^n.primeFactors.card ≤ n := by
    rw [← prod_const (s:=n.primeFactors)]
    exact (prod_le_prod (g:=id) (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)).trans
      (Nat.le_of_dvd hn n.prod_primeFactors_dvd)
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) hu
  exact (Nat.cast_le.mpr ht).trans
    ((le_add_of_nonneg_right zero_le_one).trans (natlog_bound h hn hl))

end K3.Pair.Factors
end

noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors


variable {N L : ℕ} {W A B C D H : ℝ} {s t : Bag} {u : Form}

theorem represent {ι : Type*} {r : Finset ι} {m : ι → ℕ} {g : ι → ℂ}
    (hr : ∀ i ∈ r, 0 < m i ∧ (m i).Coprime L ∧ above W (m i) ∧ (m i:ℝ) ≤ A)
    (hm : Set.InjOn m ↑r) (hg : ∀ i ∈ r, ‖g i‖ ≤ B) :
    Control L W A B (fun f => ∑ i ∈ r, g i*f (m i)) := by
  let a : Test := fun n => ∑ i ∈ r with m i = n, g i
  have he (i : ι) (hi : i ∈ r) : a (m i) = g i := by
    unfold a
    rw [sum_eq_single_of_mem (s:=r.filter (fun j => m j = m i)) i (mem_filter.mpr ⟨hi,rfl⟩)]
    exact fun _ hj hne => False.elim (hne (hm (mem_filter.mp hj).1 hi (mem_filter.mp hj).2))
  refine ⟨r.image m,a,?_,?_,?_⟩
  · intro _ h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hr i hi
  · intro _ h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [he i hi]
    exact hg i hi
  · funext f
    rw [series,sum_image hm]
    exact sum_congr rfl fun i hi => by rw [he _ hi]

def pairs (s t : Bag) (n : ℕ) := (s ×ˢ t).filter (fun i => i.1*i.2=n)

theorem pairs_le (hp : PrimeGroup L W H s) (t : Bag) {n : ℕ} (hn : 0 < n) :
    (pairs s t n).card ≤ n.primeFactors.card := by
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨p,m⟩ he
    obtain ⟨he,h⟩ := mem_filter.mp he
    exact (hp _ (mem_product.mp he).1).1.mem_primeFactors ⟨m,h.symm⟩ hn.ne'
  · rintro ⟨p,m⟩ hm ⟨q,k⟩ hk (he : p = q)
    subst q
    have h0 := (hp _ (mem_product.mp (mem_filter.mp hm).1).1).1.pos
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left h0
      ((mem_filter.mp hm).2.trans (mem_filter.mp hk).2.symm))

theorem Control.adjoin (h : Control L W A B u) (hp : PrimeGroup L W H s)
    (hn : H*A ≤ N) (hl : 1 ≤ logn N) (hb : 0 ≤ B) :
    Control L W (H*A) ((3*logn N)*B) (Factors.adjoin s u) := by
  obtain ⟨t,a,ht,ha,rfl⟩ := h
  let e := fun i : ℕ × ℕ => i.1*i.2
  let v := (s ×ˢ t).image e
  refine ⟨v,fun n => ∑ i ∈ pairs s t n, a i.2,attached hp ht,?_,?_⟩
  · intro n h
    have hm := attached hp ht n h
    apply (norm_sum_le _ _).trans
    have hg := pairs_le hp t hm.1
    apply (sum_le_sum (s:=pairs s t n) fun i hi =>
      ha i.2 (mem_product.mp (mem_filter.mp hi).1).2).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hg).trans
      (support_count (Nat.cast_le.mp (hm.2.2.2.trans hn)) hm.1 hl)) hb
  · funext f
    simp only [Factors.adjoin,series,← sum_product',sum_mul]
    have he := sum_fiberwise_of_maps_to (t:=v) (g:=e)
      (fun i hi => mem_image_of_mem e hi) (fun i => a i.2*f (e i))
    refine he.symm.trans ?_
    exact sum_congr rfl fun _ _ => sum_congr rfl fun i hi => by unfold e;rw [(mem_filter.mp hi).2]

theorem Control.exchange (h : Control L W A B u) {ι : Type*} (s : Finset ι) (g : ι → Test) :
    u (fun n => ∑ i ∈ s, g i n) = ∑ i ∈ s, u (g i) := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  simp only [series,mul_sum]
  rw [sum_comm]

end K3.Pair.Factors
end

/-! A rectangular test is stable under adjoining a prescribed
prime to any one of the three factors. -/
noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors


def block (s : Bag) (f : Test) : Test := fun n => ∑ p ∈ s, f (p*n)
def cap (N k : ℕ) := (3 * logn N)^k

/-- A support restriction described in terms of the functional. -/
def Depends (s : Form) (P : ℕ → Prop) :=
  ∀ f g : Test, (∀ n, P n → f n = g n) → s f = s g

theorem Depends.adjoin {s : Form} {T : Bag} {P : ℕ → Prop}
    (h : Depends s (fun n => ∀ p ∈ T, P (p*n))) :
    Depends (Factors.adjoin T s) P := by
  intro f g he
  exact sum_congr rfl fun p hp => h _ _ (fun n hn => he (p*n) (hn p hp))

def Trial (N L : ℕ) (W C J R S : ℝ) (k : ℕ) (f : Test) (P : ℕ → Prop) :=
  ∀ q r s, Control L 0 (power N J) (cap N k) q →
    Control L W (power N R) (cap N k) r → Control L W (power N S) (cap N k) s → Depends s P →
    ‖three q r s f‖ ≤ C

variable {N L k : ℕ} {W C X J R S : ℝ} {f : Test} {T : Bag} {u : Form}

theorem cap_le (hl : 1 ≤ logn N) (k : ℕ) : 1 ≤ cap N k :=
  one_le_pow₀ (by linarith)

theorem Control.next (h : Control L W (power N R) (cap N k) u)
    (hl : 1 ≤ logn N) : Control L W (power N R) (cap N (k+1)) u := by
  obtain ⟨s,a,hs,ha,rfl⟩ := h
  exact ⟨s,a,hs,fun i hi => (ha i hi).trans
    (pow_le_pow_right₀ (by linarith) (Nat.le_succ k)),rfl⟩

theorem Control.join (h : Control L W (power N (R-X)) (cap N k) u)
    (hn : 0 < N) (hl : 1 ≤ logn N) (hr : R ≤ 1) (hp : PrimeGroup L W (power N X) T) :
    Control L W (power N R) (cap N (k+1)) (Factors.adjoin T u) := by
  have he : power N X * power N (R-X) = power N R := by rw [power_mul hn,add_sub_cancel]
  have ht := h.adjoin hp (he.trans_le ((power_mono hn hr).trans_eq (power_one N)))
    hl (zero_le_one.trans (cap_le hl k))
  rwa [he,← show cap N (k+1) = (3*logn N)*cap N k by rw [cap,pow_succ',cap]] at ht

theorem Trial.left {P : ℕ → Prop} (h : Trial N L W C J R S (k+1) f P) (hn : 0 < N) (hl : 1 ≤ logn N)
    (hj : J ≤ 1) (hp : PrimeGroup L W (power N X) T) (hw : 0 ≤ W) :
    Trial N L W C (J-X) R S k (block T f) P := by
  intro q r s hq hr hs hdep
  have ht := h _ _ _ (hq.join hn hl hj (hp.relax hw)) (hr.next hl) (hs.next hl) hdep
  obtain ⟨_,_,_,_,rfl⟩ := hq
  obtain ⟨_,_,_,_,rfl⟩ := hr
  obtain ⟨_,_,_,_,rfl⟩ := hs
  simp only [three,series,block,adjoin,mul_assoc,mul_sum] at ht ⊢
  rw [sum_comm] at ht
  refine le_trans (le_of_eq (congrArg norm ?_)) ht
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=T)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (s:=T)]

theorem Trial.middle {P : ℕ → Prop} (h : Trial N L W C J R S (k+1) f P) (hn : 0 < N) (hl : 1 ≤ logn N)
    (hr' : R ≤ 1) (hp : PrimeGroup L W (power N X) T) :
    Trial N L W C J (R-X) S k (block T f) P := by
  intro q r s hq hr hs hdep
  have ht := h _ _ _ (hq.next hl) (hr.join hn hl hr' hp) (hs.next hl) hdep
  obtain ⟨_,_,_,_,rfl⟩ := hq
  obtain ⟨_,_,_,_,rfl⟩ := hr
  obtain ⟨_,_,_,_,rfl⟩ := hs
  simp only [three,series,block,adjoin,mul_assoc,mul_sum] at ht ⊢
  refine le_trans (le_of_eq (congrArg norm ?_)) ht
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=T)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (s:=T)]
  refine sum_congr rfl fun k _ => sum_congr rfl fun p _ => ?_
  rw [mul_left_comm p i]

theorem Trial.right {P : ℕ → Prop} (h : Trial N L W C J R S (k+1) f P) (hn : 0 < N) (hl : 1 ≤ logn N)
    (hs' : S ≤ 1) (hp : PrimeGroup L W (power N X) T) :
    Trial N L W C J R (S-X) k (block T f) (fun n => ∀ p ∈ T, P (p*n)) := by
  intro q r s hq hr hs hdep
  have ht := h _ _ _ (hq.next hl) (hr.next hl) (hs.join hn hl hs' hp) hdep.adjoin
  obtain ⟨_,_,_,_,rfl⟩ := hq
  obtain ⟨_,_,_,_,rfl⟩ := hr
  obtain ⟨_,_,_,_,rfl⟩ := hs
  simp only [three,series,block,adjoin,mul_assoc,mul_sum] at ht ⊢
  refine le_trans (le_of_eq (congrArg norm ?_)) ht
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm (s:=T)]
  refine sum_congr rfl fun k _ => sum_congr rfl fun p _ => ?_
  rw [mul_left_comm p i,mul_left_comm p j]

end K3.Pair.Factors
end

/-! Prime factors below the auxiliary threshold all belong to
the first group. They are recovered uniquely by intersection. -/
noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors


open K3.Pair.Triples

def leftForm (s : Bag) (t : Finset Bag) (A : ℝ) (a : Test) : Form := fun f =>
  ∑ u ∈ packs s A, ∑ m ∈ t, a (modulus u)*sign u*sign m*f (modulus u*modulus m)
def rightForm (s : Bag) (B : ℝ) (b : Test) : Form := fun f =>
  ∑ v ∈ packs s B, b (modulus v)*sign v*f (modulus v)

variable {N L : ℕ} {w y A B M : ℝ} {i j : Bool} {s t : Bag} {a b : Test}

theorem coprime_product (hp : ∀ p ∈ s, p.Prime ∧ ¬p ∣ L) :
    0 < modulus s ∧ (modulus s).Coprime L := by
  rw [modulus,Nat.coprime_prod_left_iff]
  exact ⟨prod_pos (fun _ h => (hp _ h).1.pos),
    fun _ h => (hp _ h).1.coprime_iff_not_dvd.mpr (hp _ h).2⟩

theorem right_control (L N : ℕ) (y w B : ℝ) (hb : ∀ n, ‖b n‖ ≤ 1) :
    Control L (power N w) B 1 (rightForm (large N L y w) B b) := by
  apply represent (g:=fun v => b (modulus v)*sign v) (m:=modulus)
  · intro v hv
    obtain ⟨h1,h2⟩ := pack_mem.mp hv
    have hp (p : ℕ) (h : p ∈ v) := (large_mem.mp (h1 h)).2.2.2
    obtain ⟨h3,h4⟩ := coprime_product hp
    refine ⟨h3,h4,?_,h2⟩
    intro p hq hd
    have h5 := hq.mem_primeFactors hd h3.ne'
    rw [decode large_primes hv] at h5
    exact (large_mem.mp (h1 h5)).2.1
  · intro u hu v hv he
    exact (decode large_primes hu).symm.trans
      ((congrArg Nat.primeFactors he).trans (decode large_primes hv))
  · intro v _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,sign_norm,mul_one]
    exact hb _

theorem pack_uniq (hs : s ⊆ large N L y w) (ht : t ⊆ factors N L w) :
    (modulus s * modulus t).primeFactors ∩ large N L y w = s ∧
    (modulus s * modulus t).primeFactors ∩ factors N L w = t := by
  have h : Disjoint (large N L y w) (factors N L w) := sdiff_disjoint
  have he : (modulus s * modulus t).primeFactors = s ∪ t := by
    rw [modulus,modulus,← prod_union (h.mono hs ht)]
    apply Nat.primeFactors_prod
    intro p hp
    exact (mem_union.mp hp).elim (fun x => large_primes p (hs x)) (fun x => small_primes p (ht x))
  rw [he]
  constructor
  · ext p
    simp only [mem_inter,mem_union]
    have hn : p ∈ large N L y w → p ∈ factors N L w → False := fun g => disjoint_left.mp h g
    exact ⟨fun h' => h'.1.resolve_right (fun g => hn h'.2 (ht g)),fun g => ⟨.inl g,hs g⟩⟩
  · ext p
    simp only [mem_inter,mem_union]
    have hn : p ∈ large N L y w → p ∈ factors N L w → False := fun g => disjoint_left.mp h g
    exact ⟨fun h' => h'.1.resolve_left (fun g => hn (hs g) h'.2),fun g => ⟨.inr g,ht g⟩⟩

end K3.Pair.Factors
end

noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors

open K3.Pair.Triples

variable {N L k : ℕ} {w y A B M C D : ℝ} {i j : Bool} {s t : Bag} {a b f : Test}

theorem left_control (A y : ℝ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (hm : ∀ m ∈ selected j M (factors N L w), (modulus m:ℝ) ≤ M) :
    Control L 0 (A*M) 1 (leftForm (large N L y w) (selected j M (factors N L w)) A a) := by
  let r := packs (large N L y w) A ×ˢ selected j M (factors N L w)
  let code := fun x : Bag × Bag => modulus x.1 * modulus x.2
  let g := fun x : Bag × Bag => a (modulus x.1) * sign x.1 * sign x.2
  have he : leftForm (large N L y w) (selected j M (factors N L w)) A a =
      fun f => ∑ i ∈ r, g i * f (code i) := by
    funext f
    rw [show r = packs (large N L y w) A ×ˢ selected j M (factors N L w) from rfl,sum_product]
    rfl
  rw [he]
  apply represent
  · rintro ⟨s,t⟩ ht
    obtain ⟨h1,h2⟩ := mem_product.mp ht
    obtain ⟨h3,h4⟩ := pack_mem.mp h1
    obtain ⟨h5,h6⟩ := coprime_product (fun p hp => (large_mem.mp (h3 hp)).2.2.2)
    obtain ⟨h7,h8⟩ := coprime_product (fun p hp => (cut_mem.mp (selected_subset h2 hp)).2.2)
    refine ⟨Nat.mul_pos h5 h7,h6.mul_left h8,fun q _ _ => Nat.cast_nonneg _,?_⟩
    unfold code
    rw [Nat.cast_mul]
    exact mul_le_mul h4 (hm _ h2) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h4)
  · intro x hx z hz he
    have hg (i : Bag × Bag) (hi : i ∈ r) := pack_uniq
      (pack_mem.mp (mem_product.mp hi).1).1 (selected_subset (mem_product.mp hi).2)
    change modulus x.1*modulus x.2 = modulus z.1*modulus z.2 at he
    have ht := hg x hx
    rw [he,(hg z hz).1,(hg z hz).2] at ht
    exact Prod.ext ht.1.symm ht.2.symm
  · intro x _
    simp only [g,norm_mul,Complex.norm_real,Real.norm_eq_abs,sign_norm,mul_one]
    exact ha _

def smallPart (m : Finset Bag) (f : Test) : Test := fun d =>
  ∑ a ∈ m, (sign a:ℂ)*f (d*modulus a)

theorem pack_identity (s : Bag) (m : Finset Bag) (A B : ℝ) (a b f : Test) :
    bilinear s A B (smallPart m f) (fun u v => a u*b v) =
      three (leftForm s m A a) (rightForm s B b) atOne f := by
  simp only [bilinear,leftForm,rightForm,atOne,three,smallPart,mul_one,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun v _ => ?_
  rw [mul_right_comm (modulus u) (modulus v)]
  ring

theorem Trial.packs {J R S δ : ℝ} {P : ℕ → Prop} (h : Trial N L (power N w) C J R S 0 f P) (hP : P 1)
    (hn : 0 < N) (hs : 0 ≤ S) (y : ℝ) (j : Bool)
    (hm : ∀ m ∈ selected j (power N δ) (factors N L w), (modulus m:ℝ) ≤ power N δ) :
    Bounded (large N L y w) (power N (J-δ)) (power N R)
      (smallPart (selected j (power N δ) (factors N L w)) f) C := by
  intro a b ha hb
  rw [pack_identity]
  have hl := left_control (power N (J-δ)) y ha hm
  rw [power_mul hn,sub_add_cancel] at hl
  have h1 : 1 ≤ power N S := by simpa [power] using power_mono hn hs
  unfold Trial at h
  rw [cap,pow_zero] at h
  exact h _ _ _ hl (right_control _ _ _ _ _ hb) (one_ok _ _ _ _ h1 le_rfl)
    (fun _ _ he => he 1 hP)

end K3.Pair.Factors
end

/-! The coordinate intervals in a sufficiently small cube
are disjoint and already ordered. -/
noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors

open K3.Pair.Triples

def column (N L : ℕ) (u ρ x : ℝ) :=
  (band N L u).filter (fun p => dist (factorLog N p) x < ρ)

/-- The three prime intervals may have different widths. For factorization
we only need that they are contained in the three indicated columns. -/
structure Columns (N L : ℕ) (u ρ : ℝ) (x : Space) where
  first : Bag
  second : Bag
  third : Bag
  sub₁ : first ⊆ column N L u ρ x.1
  sub₂ : second ⊆ column N L u ρ x.2.1
  sub₃ : third ⊆ column N L u ρ x.2.2

def allColumns (N L : ℕ) (u ρ : ℝ) (x : Space) : Columns N L u ρ x :=
  ⟨_,_,_,Subset.rfl,Subset.rfl,Subset.rfl⟩

def Columns.product {N L : ℕ} {u ρ : ℝ} {x : Space} (D : Columns N L u ρ x) :=
  D.first ×ˢ (D.second ×ˢ D.third)

def grouped {N L : ℕ} {u ρ : ℝ} {x : Space} (D : Columns N L u ρ x) (f : Test) :=
  block D.third (block D.second (block D.first f))

variable {N L : ℕ} {u w ρ t : ℝ} {x : Space}

theorem column_primes (hn : 0 < N) (hl : 0 < logn N) (hw : w < u) (L : ℕ) (t ρ : ℝ) :
    PrimeGroup L (power N w) (power N (t+ρ)) (column N L u ρ t) := by
  intro p hp
  obtain ⟨h1,h2,h3,h4,h5⟩ := band_mem.mp (mem_filter.mp hp).1
  have ht := (mem_filter.mp hp).2
  rw [Real.dist_eq,abs_lt] at ht
  refine ⟨h4,h5,(power_mono hn hw.le).trans h2,le_of_lt ?_⟩
  rw [← not_le,← Slice.log_lower hn hl _ _ h4.pos]
  linarith only [ht.2]

theorem columns (hl : 0 < logn N) (hs : Small u ρ x) (L : ℕ) :
    box N L u ρ x = column N L u ρ x.1 ×ˢ
      (column N L u ρ x.2.1 ×ˢ column N L u ρ x.2.2) := by
  ext ⟨p,q,r⟩
  simp only [Triples.box,Triples.triples,column,Triples.pos,mem_filter,mem_product,Metric.mem_ball,Prod.dist_eq,
    max_lt_iff,Real.dist_eq,abs_lt]
  constructor
  · tauto
  · rintro ⟨⟨h1,h1a,h1b⟩,⟨h2,h2a,h2b⟩,h3,h3a,h3b⟩
    have hp := (band_mem.mp h1).2.2.2.1.pos
    have hq := (band_mem.mp h2).2.2.2.1.pos
    have hr := (band_mem.mp h3).2.2.2.1.pos
    exact ⟨⟨⟨h1,h2,h3⟩,(increasing_log hl hr hq).mp (by linarith only [h3b,h2a,hs.mid]),
      (increasing_log hl hq hp).mp (by linarith only [h2b,h1a,hs.hi])⟩,
        ⟨h1a,h1b⟩,⟨h2a,h2b⟩,h3a,h3b⟩

theorem grouped_sum (D : Columns N L u ρ x) (f : Test) (n : ℕ) :
    grouped D f n = ∑ e ∈ D.product, f (pstar e*n) := by
  simp only [Columns.product,sum_product,grouped,block,pstar,mul_assoc]
  rw [sum_comm (s:=D.first)]
  conv_rhs =>
    enter [2,q]
    rw [sum_comm]
  rw [sum_comm (s:=D.second)]

end K3.Pair.Factors
end

/-! All lengths here are logarithms to base N. The reserve δ
in the first group is never spent on a prescribed prime. -/
noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors

open K3.Pair.Triples

structure Slots (J R δ : ℝ) : Prop where
  left : δ ≤ J
  leftMax : J ≤ 1
  middle : 0 ≤ R
  middleMax : R ≤ 1

structure Scale (z J R S : ℝ) : Prop where
  left : 0 ≤ J
  middle : 0 ≤ R
  right : 0 ≤ S
  size : J+R+S ≤ 0.60
  first : J+0.000012 ≤ z
  total : z+R+S ≤ 0.5979
  length : 2*z+S+2*R ≤ 0.99983
  dual : z+R+3*S ≤ 0.993

def medium (z : ℝ) := 0.001 ≤ z ∧ z ≤ 1/3+0.001

variable {N L k : ℕ} {W C X J R S z δ l : ℝ} {f : Test} {T : Bag}

theorem Trial.consume {P : ℕ → Prop} (h : Trial N L W C J R S (k+1) f P) (hn : 0 < N) (hl : 1 ≤ logn N)
    (h0 : Slots J R δ) (hp : PrimeGroup L W (power N X) T) (hw : 0 ≤ W)
    (hx : 0 ≤ X) (hu : 2*X ≤ J-δ+R) :
    ∃ j r, Slots j r δ ∧ j+r=J+R-X ∧ Trial N L W C j r S k (block T f) P := by
  rcases h0 with ⟨hj,hj',hr,hr'⟩
  rcases le_total X (J-δ) with ht|ht
  · exact ⟨J-X,R,⟨by linarith,by linarith,hr,hr'⟩,by ring,h.left hn hl hj' hp hw⟩
  · exact ⟨J,R-X,⟨hj,hj',by linarith,by linarith⟩,by ring,h.middle hn hl hr' hp⟩

theorem Scale.slots (h : Scale z J R S) (hj : δ ≤ J) : Slots J R δ :=
  ⟨hj,by linarith only [h.size,h.middle,h.right],h.middle,by linarith only [h.size,h.left,h.right]⟩

theorem choose_scale (hz : medium z) (hd : 0 < δ) (hd' : δ < 0.0001)
    (hl : 0.335 < cutLevel l-l) (hs : l ≤ S) (hs' : S ≤ l+δ/10) (hp : 0 ≤ S) :
    ∃ J R, Scale z J R S ∧ Slots J R δ ∧ J+R+S = cutLevel l-δ := by
  let J := z-0.000012
  let R := cutLevel l-δ-S-J
  have hj : δ ≤ J := by unfold J;linarith only [hd',hz.1]
  have h : Scale z J R S := by
    constructor
    · exact hd.le.trans hj
    · unfold R J;linarith only [hs',hl,hz.2,hd']
    · exact hp
    · unfold R J;linarith only [level_max l,hd]
    · unfold J;linarith
    · unfold R J;linarith only [level_max l,hd]
    · unfold R J;linarith only [level_first l,hs,hd]
    · have top : l < 0.2193 := by linarith only [hl, level_second l]
      unfold R J;linarith only [level_second l,hs',hd,top]
  exact ⟨J,R,h,h.slots hj,by unfold R;ring⟩

end K3.Pair.Factors
end

/-! Either the largest prime or the product of the other two
occupies the distinguished slot. The choice is made at the
centre of the box. -/
noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors

open K3.Pair.Triples

def Tested (N L : ℕ) (W C z : ℝ) (f : Test) :=
  ∀ J R S, Scale z J R S → Trial N L W C J R S 3 f Squarefree

variable {N L : ℕ} {x : Space} {u ρ s δ w z C : ℝ} {f : Test}

theorem placement (D : Columns N L u ρ x) (hn : 0 < N) (hl : 1 ≤ logn N) (hu : 0 < u) (hs : Small u ρ x)
    (hd : Room x ρ s δ) (hw : w < u) (hz : medium z)
    (hf : Tested N L (power N w) C z f) :
    ∃ J R, Slots J R δ ∧ s*(x.2.2+ρ) ≤ J-δ+R ∧
      ∃ P : ℕ → Prop, Trial N L (power N w) C J R 0 0 (grouped D f) P ∧ P 1 := by
  have hl' := zero_lt_one.trans_le hl
  have ht : PrimeGroup L (power N w) (power N (x.1+ρ)) D.first :=
    fun _ h => column_primes hn hl' hw L x.1 ρ _ (D.sub₁ h)
  have hv : PrimeGroup L (power N w) (power N (x.2.1+ρ)) D.second :=
    fun _ h => column_primes hn hl' hw L x.2.1 ρ _ (D.sub₂ h)
  have hr : PrimeGroup L (power N w) (power N (x.2.2+ρ)) D.third :=
    fun _ h => column_primes hn hl' hw L x.2.2 ρ _ (D.sub₃ h)
  have h0 := hs.pos
  have h1 := hs.lo
  have h2 := hs.mid
  have h3 := hs.hi
  have h4 := hd.width
  have h5 := hd.support
  unfold upperSum at h5
  have h6 := mul_lt_mul_of_pos_right hd.levelPos (show 0 < x.2.2+ρ by linarith)
  have h7 := hd.margin
  rcases hd.placement with ⟨he,hg,h⟩|⟨he,hg,h⟩
  · rw [he] at h5
    obtain ⟨J,R,hJ,hR,hc⟩ := choose_scale (l:=x.1) (S:=x.1+ρ) hz h7 hd.range
      (by linarith) (by linarith) (by linarith) (by linarith)
    have h8 := (hf J R _ hJ).right hn hl (by linarith only [hJ.size,hJ.left,hJ.middle]) ht
    rw [sub_self] at h8
    obtain ⟨j,r,hj,he',h9⟩ := h8.consume hn hl hR hv (power_pos hn _).le
      (by linarith) (by linarith)
    obtain ⟨j',r',hj',he'',h10⟩ := h9.consume hn hl hj hr (power_pos hn _).le
      (by linarith) (by linarith)
    refine ⟨j',r',hj',by linarith,_,h10,?_⟩
    intro p hp
    rw [mul_one]
    exact (ht p hp).1.squarefree
  · rw [he] at h5
    obtain ⟨J,R,hJ,hR,hc⟩ := choose_scale (l:=x.2.1+x.2.2) (S:=x.2.1+ρ+(x.2.2+ρ))
      hz h7 hd.range hg (by linarith) (by linarith) (by linarith)
    obtain ⟨j,r,hj,he',h8⟩ := (hf J R _ hJ).consume hn hl hR ht (power_pos hn _).le
      (by linarith) (by linarith)
    have hu' : x.2.1+ρ+(x.2.2+ρ) ≤ 1 := by linarith only [hJ.size,hJ.left,hJ.middle]
    have h9 := (h8.right hn hl hu' hv).right hn hl (by linarith) hr
    rw [add_sub_cancel_left,sub_self] at h9
    refine ⟨j,r,hj,by linarith,_,h9,?_⟩
    intro p hp q hq
    rw [mul_one]
    have e : q ≠ p := by
      rintro rfl
      have a := (mem_filter.mp (D.sub₃ hp)).2
      have b := (mem_filter.mp (D.sub₂ hq)).2
      rw [Real.dist_eq,abs_lt] at a b
      linarith only [a.2,b.1,hs.mid]
    have cop := (Nat.coprime_primes (hv _ hq).1 (hr _ hp).1).mpr e
    exact (Nat.squarefree_mul cop).mpr ⟨(hv _ hq).1.squarefree,(hr _ hp).1.squarefree⟩

end K3.Pair.Factors
end

noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors

open K3.Pair.Triples

variable {N L : ℕ} {w y D A B δ J R : ℝ} {i j : Bool}

theorem prime_count {s : Bag} (hn : 1 < N) (hw : 0 < w)
    (hs : ∀ p ∈ s, power N w ≤ p) (h : (modulus s:ℝ) ≤ N) :
    s.card ≤ ⌈1/w⌉₊ := by
  have hn' : 0 < N := by omega
  have he : power N (w*s.card) ≤ N := by
    rw [← power_pow hn',← prod_const (s:=s)]
    rw [modulus,Nat.cast_prod] at h
    exact (prod_le_prod₀ (fun _ _ => (power_pos hn' w).le) hs).trans h
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  rw [le_div_iff₀' hw]
  by_contra! ht
  exact he.not_gt (by
    rw [← power_one N]
    exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hn) ht)

theorem sieve_level (hn : 1 < N) (hy : 0 < y) (hd : 2*y < D)
    {s : Bag} (hp : ∀ p ∈ s, p.Prime ∧ (p:ℝ) < power N y)
    {d : Bag} (h : d ∈ selected i (power N D) s) :
    FitsLevel (power N D) d := by
  have hn' : 1 < (N:ℝ) := by exact_mod_cast hn
  have hq := selected_subset h
  apply level_condition (Real.one_lt_rpow hn' (by linarith))
    (fun p ht => (hp p (hq ht)).1.pos) _ (mem_filter.mp h).2
  intro _ p ht
  apply (pow_lt_pow_left₀ (hp p (hq ht)).2 (Nat.cast_nonneg _) (by decide : 2 ≠ 0)).trans
  rw [power_pow (by omega)]
  exact Real.rpow_lt_rpow_of_exponent_lt hn' (by norm_num;linarith)

theorem small_size (hn : 1 < N) (hw : 0 < w) (hd : 2*w < δ) (L : ℕ) (j : Bool) :
    ∀ m ∈ selected j (power N δ) (factors N L w), (modulus m:ℝ) ≤ power N δ := by
  intro m hm
  exact (sieve_level hn hw hd (fun p hp =>
    ⟨(cut_mem.mp hp).2.2.1,(cut_mem.mp hp).2.1⟩) hm).1.le

theorem data_ready (hn : 1 < N) (hw : 0 < w) (hy : 0 < y) (hd : 2*y < D)
    (hd' : D ≤ 1) (h : Slots J R δ) (he : D ≤ J-δ+R) (i : Bool) (L : ℕ) :
    RouteData ⌈1/w⌉₊ i (power N D) (power N (J-δ)) (power N R) (large N L y w) := by
  have hn' : 0 < N := by omega
  have ht (d) (hb : d ∈ selected i (power N D) (large N L y w)) :=
    sieve_level hn hy hd (fun p hp =>
      ⟨large_primes p hp,(large_mem.mp hp).2.2.1⟩) hb
  refine ⟨large_primes,?_,?_,?_,ht,?_⟩
  · simpa [power] using power_mono hn' (sub_nonneg.mpr h.left)
  · simpa [power] using power_mono hn' h.middle
  · rw [power_mul hn'];exact power_mono hn' he
  · intro d hb
    exact prime_count hn hw (fun p hp => (large_mem.mp (selected_subset hb hp)).2.1)
      ((ht _ hb).1.le.trans ((power_mono hn' hd').trans_eq (power_one N)))

end K3.Pair.Factors
end

/-! The actual modulus weight, before the choice of a bilinear
length. It has logarithmically bounded coefficients. -/
noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors

open K3.Pair.Triples

def independent (N L : ℕ) (y w D M : ℝ) (i j : Bool) : Form := fun f =>
  ∑ d ∈ selected i D (large N L y w), (sign d:ℂ) *
    smallPart (selected j M (factors N L w)) f (modulus d)

def fullWeight {N L : ℕ} {x : Space} {u ρ : ℝ} (D : Columns N L u ρ x) (s δ w : ℝ) (i j : Bool) : Form :=
  fun f => independent N L (x.2.2+ρ) w (power N (s*(x.2.2+ρ))) (power N δ) i j
    (grouped D f)

variable {N L : ℕ} {w y D M δ s ρ u : ℝ} {i j : Bool} {x : Space}

theorem independent_ok (hd : ∀ d ∈ selected i D (large N L y w), FitsLevel D d)
    (hm : ∀ m ∈ selected j M (factors N L w), (modulus m:ℝ) ≤ M) :
    Control L 0 (D*M) 1 (independent N L y w D M i j) := by
  let a : Test := fun n => if n.primeFactors ∈ selected i D (large N L y w) then 1 else 0
  have ha : ∀ n, ‖a n‖ ≤ 1 := fun n => by unfold a;split <;>simp
  have hs : selected i D (large N L y w) ⊆ packs (large N L y w) D :=
    fun d h => pack_mem.mpr ⟨selected_subset h,(hd _ h).1.le⟩
  have he : independent N L y w D M i j =
      leftForm (large N L y w) (selected j M (factors N L w)) D a := by
    funext f
    rw [independent,leftForm]
    refine (sum_congr rfl (g:=fun d => ∑ m ∈ selected j M (factors N L w),
      a (modulus d)*sign d*sign m*f (modulus d*modulus m)) (fun d h => ?_)).trans
      (sum_subset hs ?_)
    · simp only [a,modulus_factors large_primes h,h,ite_true,smallPart,one_mul,mul_sum,mul_assoc]
    · intro d h hn
      simp only [a,decode large_primes h,hn,ite_false,zero_mul,sum_const_zero]
  rw [he]
  exact left_control D y ha hm

theorem weight_eq (hl : 0 < logn N) (hs : Small u ρ x)
    (Q a h : ℕ) (s δ w : ℝ) (i j : Bool) :
    fullWeight (allColumns N (Q*h) u ρ x) s δ w i j (fun d => Triples.defect N Q a h d) =
      (Triples.residual N Q a h x u ρ s δ w i j:ℂ) := by
  have eh : (allColumns N (Q*h) u ρ x).product = box N (Q*h) u ρ x := (columns hl hs _).symm
  simp only [fullWeight,independent,smallPart,grouped_sum,eh,Triples.residual,Triples.term,
    Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,mul_assoc]
  rw [sum_comm (s:=Triples.box N (Q*h) u ρ x)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem Control.block_eq {A B W : ℝ} {v : Form} (h : Control L W A B v)
    (T : Bag) (f : Test) : v (block T f) = Factors.adjoin T v f :=
  h.exchange T (fun p n => f (p*n))

theorem Control.increase {A B W E : ℝ} {v : Form}
    (h : Control L W A B v) (he : A ≤ E) : Control L W E B v := by
  obtain ⟨t,a,ht,ha,rfl⟩ := h
  exact ⟨t,a,fun n hn => ⟨(ht _ hn).1,(ht _ hn).2.1,(ht _ hn).2.2.1,(ht _ hn).2.2.2.trans he⟩,ha,rfl⟩

end K3.Pair.Factors
end

noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors

open K3.Pair.Triples

variable {N L : ℕ} {w y D M δ s ρ u : ℝ} {i j : Bool} {x : Space}

theorem Control.add_column {A t : ℝ} {v : Form} {k : ℕ} {S : Bag}
    (h : Control L 0 (power N A) (cap N k) v) (hn : 0 < N) (hl : 1 ≤ logn N)
    (hs : S ⊆ column N L u ρ t) (ht : t+ρ+A ≤ 1) :
    Control L 0 (power N (t+ρ+A)) (cap N (k+1)) (fun f => v (block S f)) := by
  have hp : PrimeGroup L 0 (power N (t+ρ)) S :=
    fun _ h => (column_primes hn (zero_lt_one.trans_le hl) (show u-1 < u by linarith) L t ρ).relax
      (power_nonneg _ _) _ (hs h)
  have he := h.adjoin hp (N:=N)
    (by rw [power_mul hn];exact (power_mono hn ht).trans_eq (power_one N)) hl
    (zero_le_one.trans (cap_le hl k))
  rw [power_mul hn,← show cap N (k+1) = (3*logn N)*cap N k by rw [cap,pow_succ',cap]] at he
  simp only [h.block_eq]
  exact he

theorem level_size (x : Space) : level x.1 x.2.1 x.2.2 ≤ 0.59753671875 := by
  unfold level;split
  · exact max_le (level_max _) (level_max _)
  · exact level_max _

theorem total_size (hu : 0 < u) (hs : Small u ρ x) (hd : Room x ρ s δ) :
    2*(x.2.2+ρ) < s*(x.2.2+ρ) ∧ s*(x.2.2+ρ) ≤ 1 ∧
    x.1+ρ+(x.2.1+ρ+(x.2.2+ρ+(s*(x.2.2+ρ)+δ))) ≤ 0.60 := by
  have h := hd.support
  unfold upperSum at h
  have he := hs.pos
  have h1 := hs.lo
  have h2 := hs.mid
  have h3 := hs.hi
  exact ⟨mul_lt_mul_of_pos_right hd.levelPos (by linarith),by linarith [level_size x,hd.margin],
    by linarith [level_size x,hd.margin]⟩

theorem weight_control (hn : 1 < N) (hl : 1 ≤ logn N) (hu : 0 < u) (hs : Small u ρ x)
    (hd : Room x ρ s δ) (hw : 0 < w) (hw' : 2*w < δ) (D : Columns N L u ρ x) (i j : Bool) :
    Control L 0 (power N 0.60) (cap N 3) (fullWeight D s δ w i j) := by
  have hN : 0 < N := by omega
  obtain ⟨h1,_,h2⟩ := total_size hu hs hd
  have ha := hs.pos
  have hb := hs.lo
  have hc := hs.mid
  have he := hs.hi
  have hg := independent_ok (i:=i) (y:=x.2.2+ρ)
    (fun _ hd => sieve_level hn (by linarith) h1
      (fun _ hp => ⟨large_primes _ hp,(large_mem.mp hp).2.2.1⟩) hd)
    (small_size hn hw hw' L j)
  rw [power_mul hN,← show cap N 0 = 1 by rw [cap,pow_zero]] at hg
  have h3 := hg.add_column hN hl D.sub₃ (by linarith)
  have h4 := h3.add_column hN hl D.sub₂ (by linarith)
  have h5 := h4.add_column hN hl D.sub₁ (by linarith)
  exact h5.increase (power_mono hN h2)

end K3.Pair.Factors
end

/-! The condition is formulated by testing against arbitrary
complex functions on the moduli. Each bilinear length may use
its own factorization. -/
noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors

open Filter K3.Pair.Triples

structure Factored (N L : ℕ) (w : ℝ) (k : ℕ) (v : Form) : Prop where
  support : Control L 0 (power N 0.60) (cap N 3) v
  decompose : ∀ z, medium z → ∀ f C, 0 ≤ C → Tested N L (power N w) C z f →
    ‖v f‖ ≤ logn N^k * C

/-- In Lemma (A.4) only the class of the prime must be reduced.
The extra condition on a+h is needed later, for the prime-pair sieve. -/
structure PrimeRange (N Q a h : ℕ) : Prop where
  pos : 0 < h
  even : Even h
  small : (h:ℝ) ≤ (N:ℝ)/(Real.log N)^20
  first : a.Coprime Q

def PrimeLaw (Q : ℕ) :=
  ∀ w : ℝ, 0 < w → ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∀ a h, PrimeRange N Q a h → ∀ v, Factored N (Q*h) w k v →
      ‖v (fun d => Triples.defect N Q a h d)‖ ≤ ε*N

variable {N L Q : ℕ} {x : Space} {w y D M δ s ρ u : ℝ}

theorem full_factorization (hn : 1 < N) (hl : 7 ≤ logn N) (hu : 0 < u)
    (hs : Small u ρ x) (hd : Room x ρ s δ) (hw : 0 < w) (hw' : w < u)
    (hw'' : 2*w < δ) (D : Columns N L u ρ x) (i j : Bool) :
    Factored N L w (7*⌈1/w⌉₊) (fullWeight D s δ w i j) := by
  have hn' : 0 < N := by omega
  have hl' : 1 ≤ logn N := by linarith
  refine ⟨weight_control hn hl' hu hs hd hw hw'' D i j,?_⟩
  intro z hz f C hc hf
  obtain ⟨J,R,hJ,he,P,ht,hP⟩ := placement D hn' hl' hu hs hd hw' hz hf
  obtain ⟨h1,h2,_⟩ := total_size hu hs hd
  have hy : 0 < x.2.2+ρ := by linarith only [hu,hs.lo,hs.pos]
  have hR := data_ready hn hw hy h1 h2 hJ he i L
  have hA : power N (J-δ) ≤ N :=
    (power_mono hn' (show J-δ ≤ 1 by linarith only [hJ.leftMax,hd.margin])).trans_eq (power_one N)
  have hB : power N R ≤ N := (power_mono hn' hJ.middleMax).trans_eq (power_one N)
  have hb := ht.packs hP hn' le_rfl (x.2.2+ρ) j (small_size hn hw hw'' L j)
  exact (hR.estimate (power_pos hn' _) hA hB _ hb).trans
    (mul_le_mul_of_nonneg_right (toll_bound hn' hl _) hc)

theorem PrimeLaw.triples (h : PrimeLaw Q) : Distribution Q := by
  intro x u ρ s δ w hu hs hd hw hw' hw'' i j ε hε
  filter_upwards [h w hw (7*⌈1/w⌉₊) ε hε,
    eventually_gt_atTop 1,logn_top.eventually (eventually_ge_atTop 7)] with N h' hn hl
  intro a l ha
  have he := h' a l ⟨ha.pos,ha.even,ha.small,ha.first⟩ _
    (full_factorization hn hl hu hs hd hw hw' hw'' (allColumns N (Q*l) u ρ x) i j)
  rw [weight_eq (by linarith) hs,Complex.norm_real,Real.norm_eq_abs] at he
  exact he

end K3.Pair.Factors
end
