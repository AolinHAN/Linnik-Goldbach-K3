import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Allocation
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Shape
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Termination
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Sieve.Weights
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Expansion
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Progressions

section

/-!
Derived from WangS1.Split (PortWangSieveS1BaseCountLowerPremise,
nnzphy, commit c46408e8cfc7ba278353f68faebb1587bc62b920).
The full lower weight at level 0.56495 is used without deleting any
Rosser profiles. The three ranges use a level 0.565 decomposition.
-/
noncomputable section
namespace WangS1.Split565
open WangS1.Split
variable {α : Type*} {v : α → ℝ} {xs : List α} {ν y a b : ℝ}

structure Profile (v : α → ℝ) (xs : List α) : Prop where
  pos : ∀ i : ℕ, 0 ≤ term v xs i
  cap : ∀ i : ℕ, term v xs i ≤ 9/100
  mono : Antitone (term v xs)
  square : ∀ i : ℕ, acc v xs i + 2 * term v xs i ≤ 56496/100000
  cube : ∀ i : ℕ, Odd i → acc v xs i + 3 * term v xs i ≤ 56496/100000

namespace Profile
variable (p : Profile v xs)

include p
theorem ordered : xs.Pairwise (fun x y => v y ≤ v x) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa only [term_eq hi,term_eq hj] using p.mono hij.le

end Profile

def Packed (v : α → ℝ) (ν : ℝ) (xs : List α) : Prop :=
  ∃ (p : Plan565 ν) (l s t : List α),
    xs.Perm (l ++ s ++ t) ∧ mass v l ≤ left ν ∧
      ((mass v s ≤ p.w ∧ mass v t ≤ p.t ∧ (p.u = 0 ∨ p.u = p.w)) ∨
       (mass v s ≤ p.u ∧ mass v t ≤ p.w - p.u ∧ p.t = 0))

def Put (v : α → ℝ) (ν y : ℝ) (xs : List α) : Prop :=
  ∃ l s t : List α, xs.Perm (l ++ s ++ t) ∧ mass v l ≤ left ν ∧
    mass v s ≤ y ∧ mass v t ≤ span565 ν - y

theorem reserve {l z s t : List α} (h : Room v (left ν + span565 ν) (l ++ z ++ s ++ t))
    (hl : mass v l ≤ left ν) (hz : mass v z ≤ span565 ν - y) (hs : mass v s ≤ y)
    (he : y ≤ mass v s ∨ t = []) : Put v ν y (l ++ z ++ s ++ t) := by
  have aux : ∃ l' z' : List α, t.Perm (l' ++ z') ∧
      mass v l' ≤ left ν - mass v l ∧ mass v z' ≤ span565 ν - y - mass v z := by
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
    (h : Room v (left ν + span565 ν) (l ++ z ++ t))
    (hl : mass v l ≤ left ν) (hz : mass v z ≤ span565 ν - b)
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


theorem pack (p : Profile v xs) (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) :
    Packed v ν xs := by
  have hl : 0 ≤ left ν := by unfold left; linarith [(split_cost ν).1]
  have hr := span_nonneg565 hν'
  have room : Room v (left ν + span565 ν) xs := by
    apply room_of_prefix
    intro i
    unfold left span565 level565
    linarith [p.square i]
  have simple := Room.pack room hl hr
  by_cases h₁ : ν < 4348/10000
  · obtain ⟨l,s,h,hl',hs⟩ := simple
    let plan : Plan565 ν := ⟨0,span565 ν,0,le_rfl,hr,le_rfl,add_zero _,by norm_num,
      hr,rfl,Or.inl ⟨h₁,rfl⟩⟩
    exact ⟨plan,l,s,[],by simpa only [List.append_nil] using h,hl',
      Or.inl ⟨hs,by simp [plan],Or.inl rfl⟩⟩
  by_cases h₂ : ν < 448/1000
  · have hr' : 9/100 ≤ span565 ν := by
      unfold span565 level565
      linarith [(split_cost ν).2]
    have ht : ∀ x ∈ xs, 0 ≤ v x ∧ v x ≤ 9/100 := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
      simpa only [term_eq hi] using And.intro (p.pos i) (p.cap i)
    obtain ⟨y,hy,hy',hp⟩ := reserve_prefix (v := v) (ν := ν) (l := []) (z := [])
      (t := xs) (a := 3/100) (b := 9/100)
      (by simpa using room) (by simpa using hl)
      (by rw [mass_nil]; linarith) (by norm_num) (by norm_num) ht p.ordered
    simp only [List.nil_append] at hp
    obtain ⟨l,s,t,h,hl',hs,ht'⟩ := hp
    let plan : Plan565 ν := ⟨0,y,span565 ν-y,le_rfl,by linarith,by linarith,
      by ring,by norm_num,hr,rfl,Or.inr (Or.inl ⟨le_of_not_gt h₁,h₂,hy,hy'⟩)⟩
    exact ⟨plan,l,s,t,h,hl',Or.inl ⟨hs,ht',Or.inl rfl⟩⟩
  obtain ⟨l,t,h,hl',ht⟩ := simple
  let plan : Plan565 ν := ⟨0,0,span565 ν,le_rfl,le_rfl,hr,zero_add _,by norm_num,
    hr,rfl,Or.inr (Or.inr ⟨le_of_not_gt h₂,rfl⟩)⟩
  exact ⟨plan,l,[],t,by simpa only [List.append_nil] using h,hl',
    Or.inl ⟨by simp [plan],ht,Or.inl rfl⟩⟩

end WangS1.Split565
end

end

section

/-!
Derived from WangS1.Split (PortWangSieveS1BaseCountLowerPremise,
nnzphy, commit c46408e8cfc7ba278353f68faebb1587bc62b920).
The full lower weight at level 0.56495 is used without deleting any
Rosser profiles. The three ranges use a level 0.565 decomposition.
-/
noncomputable section
namespace WangS1.Split565
open Finset WangSieve Dyadic2k.RI
open WangS1.Split (term acc acc_zero acc_fin acc_succ term_fin term_out initial mem_initial
  tagWeight bin_le bin_nonneg prefix_log_bound weight_eq)
open scoped Classical
variable {r k D : ℕ} {x : Fin r → ℕ} {v : Fin r → ℝ}

theorem prefix_log (hk : (r+2)*100000 ≤ k) (hp : ∀ j, 0 < x j)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^(56495/100000:ℝ))
    (I : Finset (Fin r)) (j : Fin r) (he : (∏ i ∈ I, x i) * x j ^ 2 < D) :
    (∑ i ∈ I, bin k (x i)) + 2 * bin k (x j) ≤ 56496/100000 := by
  linarith [prefix_log_bound hk hp hD I j he]

theorem mk_profile (hpos : ∀ i : ℕ, 0 ≤ term v (List.finRange r) i)
    (hcap : ∀ i : ℕ, term v (List.finRange r) i ≤ 9/100)
    (hm : Antitone (term v (List.finRange r)))
    (hc : ∀ i : ℕ, i < r → Odd i →
      acc v (List.finRange r) i + 3 * term v (List.finRange r) i ≤ 56496/100000) :
    Profile v (List.finRange r) := by
  have hs (i : ℕ) :
      acc v (List.finRange r) i + 2 * term v (List.finRange r) i ≤ 56496/100000 := by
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
    (hD : (D:ℝ) ≤ (2^k:ℝ)^(56495/100000:ℝ)) (h : tupleRosserCut D false x) :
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
      exact WangS1.Split.bin_mono _ (h.1.antitone hij)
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

variable {r k D R : ℕ} {P : Finset ℕ} {x j : Fin r → ℕ} {ν η : ℝ}

structure Frame (k Pₗ : ℕ) (P : Finset ℕ) : Prop where
  level₂ : 2 ≤ Pₗ
  cost : (Pₗ : ℝ) ≤ (2^k:ℝ)^(56495/100000 : ℝ)
  level_cap : Pₗ ≤ 2^k
  prime : ∀ p ∈ P, p.Prime
  cap : ∀ p ∈ P, (p : ℝ) ≤ (2^k : ℝ)^(9/100 : ℝ)
  cap' : ∀ p ∈ P, p ≤ 2^k

def boxes (k D r : ℕ) (P : Finset ℕ) :=
  boxProfiles P (2^k) r D false

def selected (k D r : ℕ) (P : Finset ℕ) (d : ℕ) :=
  ∑ j ∈ boxes k D r P, rosserBoxCount P j D false d

theorem frame_profile (f : Frame k D P) (hk : (r+2)*100000 ≤ k)
    (hx : x ∈ Fintype.piFinset (fun i => primeBin P (j i))) (ht : tupleRosserCut D false x) :
    Profile (fun i => tagWeight k (j i)) (List.finRange r) := by
  rw [← weight_eq hx]
  exact bin_profile hk (fun i =>
    (f.prime _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1).pos) f.cost ht

theorem pack_box (f : Frame k D P) (hk : (r+2)*100000 ≤ k)
    (hj : j ∈ boxes k D r P) (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) :
    Packed (fun i => tagWeight k (j i)) ν (List.finRange r) := by
  obtain ⟨x,hx,ht⟩ := (mem_filter.mp hj).2
  exact pack (frame_profile f hk hx ht) hν hν'

theorem selected_eq (f : Frame k D P) (r d : ℕ) :
    selected k D r P d = rosserDegreeCount P r D false d := by
  rw [selected,boxes,rosserDegreeCount,rosser_group_by_bins P (2^k) r D d false f.cap']

theorem rank_expansion (f : Frame k D P)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k : ℕ) : ℝ)^η ≤ p) (d : ℕ) :
    rosserArithmeticWeight P D false d =
      ∑ r : Fin (R+1), (-1:ℝ) ^ r.val * (selected k D r.val P d).re := by
  simp_rw [fun r => selected_eq f r d]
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

end WangS1.Split565
end

end

section

/-!
Derived from WangS1.Split (PortWangSieveS1BaseCountLowerPremise,
nnzphy, commit c46408e8cfc7ba278353f68faebb1587bc62b920).
The full lower weight at level 0.56495 is used without deleting any
Rosser profiles. The three ranges use a level 0.565 decomposition.
-/
noncomputable section
namespace WangS1.Split565
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus WangSieve
open scoped Classical
open WangS1.Split (Choice signed signed_le Bounded Length Rough size_mul divide_right
  Rows tagWeight bin_covers support_iff Grid fourier_tuple coord output conv_apply_real
  coord_zero coord_le expand_coord left rough_one length_one one_value split_mul cost liftSeed)

section
def Expansion (k J : ℕ) (ν : ℝ) (c : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
    (∑ i, |b i|) ≤ C ∧
    (∀ i, APFactor565 J k ν (α i) (β i) ∧ Shape565 (2^k) J ν (β i)) ∧
    ∀ r, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

variable {k J : ℕ} {ν C C' : ℝ} {c c' : ℕ → ℝ}

theorem Expansion.mk {ι : Type*} [Fintype ι] (b : ι → ℝ) (α β : ι → ℕ → ℝ)
    (h : (∑ i, |b i|) ≤ C)
    (hf : ∀ i, APFactor565 J k ν (α i) (β i) ∧ Shape565 (2^k) J ν (β i))
    (he : ∀ r, c r = ∑ i, b i * divisorConvolution (α i) (β i) r) :
    Expansion k J ν c C := by
  classical
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,b ∘ e,α ∘ e,β ∘ e,?_,fun i => hf (e i),?_⟩
  · change (∑ i, |b (e i)|) ≤ _
    rwa [e.sum_comp (fun i => |b i|)]
  intro r
  exact (he r).trans (e.sum_comp (fun i => b i * divisorConvolution (α i) (β i) r)).symm

theorem Expansion.sum {ι : Type*} [Fintype ι] (a : ι → ℕ → ℝ) (d : ι → ℝ)
    (h : ∀ i, Expansion k J ν (a i) (d i)) :
    Expansion k J ν (fun n => ∑ i, a i n) (∑ i, d i) := by
  classical
  choose N b A B hb hf he using h
  apply Expansion.mk (fun i : Σ j, Fin (N j) => b i.1 i.2)
    (fun i => A i.1 i.2) (fun i => B i.1 i.2)
  · rw [Fintype.sum_sigma]
    exact sum_le_sum fun i _ => hb i
  · exact fun i => hf i.1 i.2
  intro r
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => he i r

theorem Expansion.transfer (h : Expansion k J ν c C) (hle : C ≤ C')
    (he : ∀ n, c' n = c n) : Expansion k J ν c' C' := by
  obtain ⟨N,b,A,B,hb,hf,heq⟩ := h
  exact ⟨N,b,A,B,hb.trans hle,hf,fun n => (he n).trans (heq n)⟩

theorem Expansion.scale (h : Expansion k J ν c C) (s : ℝ) (hs : |s| = 1) :
    Expansion k J ν (fun n => s * c n) C := by
  obtain ⟨N,b,A,B,hb,hf,heq⟩ := h
  refine ⟨N,fun i => s*b i,A,B,?_,hf,?_⟩
  · simpa only [abs_mul,hs,one_mul]
  intro r
  simp only [heq,mul_sum,mul_assoc]

end
section
def Prepared (J k : ℕ) (ν : ℝ) (f g h : ArithmeticFunction ℂ) : Prop :=
  Bounded J f ∧ Bounded J g ∧ Bounded J h ∧ Length k (hbSplit ν) f ∧
  Rough k g ∧ Rough k h ∧
  ∃ p : Plan565 ν, Length k p.w g ∧ Length k p.t h ∧
    ∀ a b, g a ≠ 0 → h b ≠ 0 → HasPart (2^k) p.u (span565 ν-p.u) (a*b)

variable {k J K m n : ℕ} {f g : ArithmeticFunction ℂ} {x y : ℝ}

theorem direct_divisor {ν : ℝ} (p : Plan565 ν) (hu : p.u = 0 ∨ p.u = p.w)
    (hm : 0 < m) (hn : 0 < n)
    (ha : (m : ℝ) ≤ (2^k:ℝ)^p.w) (hb : (n : ℝ) ≤ (2^k:ℝ)^p.t) :
    HasPart (2^k) p.u (span565 ν - p.u) (m*n) := by
  rcases hu with hu | hu
  · have hh := size_mul ha hb
    rw [p.split] at hh
    rw [hu,sub_zero]
    exact ⟨1,by simp [(Nat.mul_pos hm hn).ne'],by simp,by simpa using hh⟩
  rw [hu,show span565 ν - p.w = p.t by linarith [p.split]]
  exact divide_right hm hn ha hb

variable {r D : ℕ} {P : Finset ℕ} {j : Fin r → ℕ}

theorem rows_of_bin (f : Frame k D P) (hk : 0 < k)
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

theorem fourier (f : Frame k D P) (j : Fin r → ℕ) :
    ∃ (w : Grid k r → ℂ) (g : Grid k r → Fin r → ArithmeticFunction ℂ),
      (∑ a, ‖w a‖) ≤ (3 + 2 * Real.log (rosserGridModulus (2^k) r)) ^ Fintype.card (RosserRow r) ∧
      (∀ a i n, ‖g a i n‖ ≤ 1 ∧ (g a i n ≠ 0 → n ∈ primeBin P (j i))) ∧
      ∀ d, rosserBoxCount P j D false d = ∑ a, w a * (∏ i, g a i) d :=
  fourier_tuple f.level₂ f.level_cap f.prime f.cap' false j

end
section
variable {J M k : ℕ} {ν : ℝ} {f g h : ArithmeticFunction ℂ}

theorem prepared_real (hp : Prepared M k ν f g h) (hJ : M+M+1 ≤ J) (v : Choice) :
    APFactor565 J k ν (coord v.1 f) (output v g h) ∧ Shape565 (2^k) J ν (output v g h) := by
  obtain ⟨hf,hg,hh,hl,hr,ht,p,hw,hu,hd⟩ := hp
  have hJ' : M ≤ J := by omega
  have hβ (n : ℕ) : |output v g h n| ≤ (n.divisors.card:ℝ)^J := by
    rw [output,conv_apply_real]
    have hb := convolution_abs_le_divisors_pow (coord_le v.2.1 hg) (coord_le v.2.2 hh) n
    by_cases hn : n = 0
    · subst n; simp
    have hc : (1:ℝ) ≤ n.divisors.card := by
      exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1, by simp [hn]⟩)
    exact hb.trans (pow_le_pow_right₀ hc hJ)
  constructor
  · refine ⟨fun n => ⟨coord_le v.1 (hf.mono hJ') n,hβ n⟩,?_⟩
    intro n
    constructor
    · intro he
      by_contra hn
      apply he.not_ge
      exact Nat.le_floor (by simpa using hl n (coord_zero v.1 hn))
    intro he
    by_contra hn
    unfold output divisorConvolution at hn
    obtain ⟨a,ha,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
    have hx := size_mul (hw _ (coord_zero v.2.1 (left_ne_zero_of_mul hne)))
      (hu _ (coord_zero v.2.2 (right_ne_zero_of_mul hne)))
    rw [p.split,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)] at hx
    exact he.not_ge (Nat.le_floor (by simpa using hx))
  refine ⟨p,coord v.2.1 g,coord v.2.2 h,fun n =>
    ⟨coord_le _ (hg.mono hJ') n,coord_le _ (hh.mono hJ') n⟩,?_,?_,?_,rfl⟩
  · intro n hn
    have he := coord_zero v.2.1 hn
    exact ⟨hr n he,by simpa using hw n he⟩
  · intro n hn
    have he := coord_zero v.2.2 hn
    exact ⟨ht n he,by simpa using hu n he⟩
  intro a b ha hb
  exact hd _ _ (coord_zero v.2.1 ha) (coord_zero v.2.2 hb)

theorem packet (hp : Prepared M k ν f g h) (hJ : M+M+1 ≤ J) (z : ℂ) :
    Expansion k J ν (fun n => (z * (f*(g*h)) n).re) (8*‖z‖) := by
  refine Expansion.mk (fun v : Choice => signed v z) (fun v => coord v.1 f)
    (fun v => output v g h) ?_ (prepared_real hp hJ) (fun n => expand_coord z n)
  refine (sum_le_sum (fun i _ => signed_le i z)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  norm_num [Choice,Fintype.card_prod]

end
section
variable {k r : ℕ} {ν : ℝ} {v : Fin r → ℝ} {g : Fin r → ArithmeticFunction ℂ}
  {seed : ArithmeticFunction ℂ}

theorem prepare_list {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ}
    {xs : List ι} (hg : Rows k v g) (hs : Bounded 0 seed) (hl : Length k (1/100000) seed)
    (hp : Packed v ν (xs)) :
    ∃ f W T : ArithmeticFunction ℂ, Prepared (xs.length+1) k ν f W T ∧
      f * (W*T) = seed * (xs.map g).prod := by
  obtain ⟨p,l,s,t,he,ha,hw⟩ := hp
  let f := seed * (l.map g).prod
  let A := (s.map g).prod
  let B := (t.map g).prod
  have hlen : l.length + s.length + t.length = xs.length := by
    simpa [Nat.add_assoc] using he.length_eq.symm
  have hf : Bounded (xs.length+1) f := by
    have ht : Bounded (0+l.length+1) f :=
      convolution_norm_le_divisors_pow hs (hg.bound_list l)
    exact ht.mono (by omega)
  have hf' : Length k (hbSplit ν) f :=
    (hl.mul (hg.length_list l)).mono (by unfold left at ha; linarith)
  have hmul : f * (A*B) = seed * (xs.map g).prod := by
    have hh := (he.map g).prod_eq
    rw [List.map_append,List.map_append,List.prod_append,List.prod_append] at hh
    unfold f A B
    rw [hh]
    ac_rfl
  rcases hw with ⟨h₁,h₂,hu⟩ | ⟨h₁,h₂,ht⟩
  · have hA : Length k p.w A := (hg.length_list s).mono h₁
    have hB : Length k p.t B := (hg.length_list t).mono h₂
    refine ⟨f,A,B,⟨hf,(hg.bound_list s).mono (by omega),(hg.bound_list t).mono (by omega),
      hf',hg.rough_list s,hg.rough_list t,p,hA,hB,?_⟩,hmul⟩
    intro a b ha hb
    exact direct_divisor p hu (hg.rough_list s a ha).1 (hg.rough_list t b hb).1
      (hA a ha) (hB b hb)
  have hAB : A*B = ((s++t).map g).prod := by simp [A,B]
  have hab : Bounded (xs.length+1) (A*B) := by
    rw [hAB]
    exact (hg.bound_list _).mono (by rw [List.length_append]; omega)
  have hone : Bounded (xs.length+1) 1 := by
    simpa using (hg.bound_list []).mono (by simp : ([] : List ι).length ≤ xs.length+1)
  have hA : Length k p.u A := (hg.length_list s).mono h₁
  have hB : Length k (p.w-p.u) B := (hg.length_list t).mono h₂
  have hB' : Length k (span565 ν-p.u) B := hB.mono (by linarith [p.split])
  refine ⟨f,A*B,1,⟨hf,hab,hone,hf',(hg.rough_list s).mul (hg.rough_list t),rough_one k,
    p,(hA.mul hB).mono (by linarith),by rw [ht]; exact length_one k,?_⟩,
    by rw [mul_one,hmul]⟩
  intro a b ha hb
  obtain ⟨i,j,rfl,hi,hj⟩ := split_mul ha
  rw [one_value hb,mul_one]
  exact divide_right (hg.rough_list s i hi).1 (hg.rough_list t j hj).1
    (hA i hi) (hB' j hj)

theorem prepare (hg : Rows k v g) (hs : Bounded 0 seed) (hl : Length k (1/100000) seed)
    (hp : Packed v ν (List.finRange r)) :
    ∃ f W T : ArithmeticFunction ℂ, Prepared (r+1) k ν f W T ∧
      f * (W*T) = seed * ∏ i, g i := by
  simpa [Fin.prod_univ_def] using prepare_list hg hs hl hp

end
section
variable {k D r J R : ℕ} {P : Finset ℕ} {ν η : ℝ} {seed : ArithmeticFunction ℂ}

theorem box_expansion (f : Frame k D P) (hk : (r+2)*100000 ≤ k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : r+1+(r+1)+1 ≤ J)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2)
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed)
    {j : Fin r → ℕ} (hj : j ∈ boxes k D r P) :
    Expansion k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * rosserBoxCount P j D false (n/d)).re)
      (cost k r) := by
  obtain ⟨w,g,hw,hg,he⟩ := fourier f j
  have hp := pack_box f hk hj hν hν'
  let component (a : Grid k r) (n : ℕ) :=
    (w a * (seed * ∏ i, g a i) n).re
  have hpiece (a : Grid k r) : Expansion k J ν (component a) (8 * ‖w a‖) := by
    have hr := rows_of_bin f (by omega : 0 < k) hrough (hg a)
    obtain ⟨l,s,t,ht,h⟩ := prepare hr hs hl hp
    unfold component
    rw [← h]
    exact packet ht hJ (w a)
  apply (Expansion.sum component (fun a => 8*‖w a‖) hpiece).transfer
  · rw [← mul_sum,cost]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  intro n
  simp_rw [he,mul_sum]
  rw [sum_comm,Complex.re_sum]
  apply sum_congr rfl
  intro a _
  rw [show component a n = (w a * (seed * ∏ i, g a i) n).re from rfl,
    convolution_apply,mul_sum]
  exact congrArg Complex.re (sum_congr rfl fun d _ => by ring)

theorem degree_expansion (f : Frame k D P) (hk : (r+2)*100000 ≤ k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : r+1+(r+1)+1 ≤ J)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2)
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed) :
    Expansion k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * selected k D r P (n/d)).re)
      (2 * rosserExpansionCost (2^k) r) := by
  let F := boxes k D r P
  let c (j : F) (n : ℕ) := (∑ d ∈ n.divisors,
    seed d * rosserBoxCount P j.val D false (n/d)).re
  have hc (j : F) : Expansion k J ν (c j) (cost k r) :=
    box_expansion f hk hrough hJ hν hν' hs hl j.property
  apply (Expansion.sum c (fun _ => cost k r) hc).transfer
  · have hcnt : F.card ≤ (Nat.log 2 (2^k) + 1)^r := by
      unfold F boxes boxProfiles
      refine (card_le_card (filter_subset ..)).trans_eq ?_
      simp [Fintype.card_piFinset,prod_const]
    have hcost : 0 ≤ cost k r := by
      have hlog : 0 ≤ Real.log (rosserGridModulus (2^k) r) :=
        Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus (2^k) r))
      unfold cost
      positivity
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcnt) hcost).trans_eq ?_
    rw [Nat.cast_pow,rosserExpansionCost,cost]
    ring
  intro n
  simp only [selected,mul_sum]
  rw [sum_comm,Complex.re_sum,← sum_attach F]
  rfl

theorem raw (f : Frame k D P) (hk : (R+2)*100000 ≤ k)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ) : ℝ)^η ≤ p)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : R+1+(R+1)+1 ≤ J)
    (hcost : 2 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J)
    (s : ArithmeticFunction ℝ) (hs : Bounded 0 (liftSeed s))
    (hl : Length k (1/100000) (liftSeed s)) :
    RawSplit565 J k (↑(s * rosserArithmeticWeight P D false) : ℕ → ℝ) := by
  intro ν hν hν'
  let c (r : Fin (R+1)) (n : ℕ) :=
    (-1:ℝ)^r.val * (∑ d ∈ n.divisors, liftSeed s d * selected k D r.val P (n/d)).re
  have hh (r : Fin (R+1)) : Expansion k J ν (c r) (2*rosserExpansionCost (2^k) r.val) := by
    have he := (Nat.mul_le_mul_right _ (Nat.add_le_add_right (show r.val ≤ R by omega) 2)).trans hk
    exact (degree_expansion f he hrough (by omega) hν hν' hs hl).scale _
      (by simp [abs_pow])
  have e : Expansion k J ν (↑(s * rosserArithmeticWeight P D false) : ℕ → ℝ) ((1+(k:ℝ))^J) := by
    apply (Expansion.sum c _ hh).transfer
    · rwa [← mul_sum]
    intro n
    rw [convolution_apply]
    simp_rw [rank_expansion f hη hR hp,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    simp only [c,Complex.re_sum,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [show liftSeed s d = (s d : ℂ) from rfl, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  obtain ⟨N,b,A,B,hb,hpair,he⟩ := e
  exact ⟨N,b,A,B,hb,hpair,fun n _ => he n⟩

end
end WangS1.Split565
end

noncomputable section
namespace WangS1
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (block_half rough_cut block_cost liftSeed)
namespace Split565

theorem frame_large {L k : ℕ} (η : ℝ) (h2 : 2 ≤ L) (hu : L ≤ 2^k)
    (hd : 2 ≤ WeakChenS1.Wang.lowerLevel L) : Frame k (WeakChenS1.Wang.lowerLevel L) (WeakChenS1.Wang.largeQ η L) := by
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hm : (L:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hu
  have hs {a : ℝ} (ha : a ≤ 1) : (L:ℝ)^a ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le h1 ha).trans_eq (Real.rpow_one _)
  refine ⟨hd,?_,?_,fun p hp => (band_mem.mp hp).1,?_,?_⟩
  · exact (Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^(56495/100000:ℝ))).trans
      (Real.rpow_le_rpow (by positivity) hm (by norm_num))
  · exact (Nat.floor_le_of_le (hs (by norm_num : (56495/100000:ℝ) ≤ 1))).trans hu
  · intro p hp
    exact (band_mem.mp hp).2.2.2.2.trans
      ((Real.rpow_le_rpow_of_exponent_le h1
        (show WeakChenS1.Wang.zExp ≤ 9/100 by unfold WeakChenS1.Wang.zExp; norm_num)).trans
        (Real.rpow_le_rpow (by positivity) hm (by norm_num)))
  intro p hp
  exact (Nat.cast_le (α := ℝ) |>.mp ((band_mem.mp hp).2.2.2.2.trans (hs (by unfold WeakChenS1.Wang.zExp; norm_num)))).trans hu

end Split565
open Split565

theorem good_raw_split565 {η : ℝ} (hη : 0 < η) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, 2 ≤ L → 2^k ≤ 2*L → L ≤ 2^k →
      ∀ seed : ArithmeticFunction ℝ, (∀ n, smallLevel L < n → seed n = 0) →
      (∀ n, |seed n| ≤ 1) →
      RawSplit565 J k (↑(seed * WeakChenS1.Wang.largeLower η L) : ℕ → ℝ) := by
  let R := ⌈1/(η/2)⌉₊
  obtain ⟨J,hJ,hcost⟩ := block_cost R
  refine ⟨J,by omega,?_⟩
  have hη' := half_pos hη
  have hd := ((tendsto_rpow_atTop (show 0 < (56495/100000:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [hcost,rough_cut hη', eventually_ge_atTop ((R+2)*100000),
    eventually_on_block hd] with k hc hr hk hd'
  intro L h2 hl hu s hs hb
  have hD : 2 ≤ WeakChenS1.Wang.lowerLevel L := Nat.le_floor (by simpa [WeakChenS1.Wang.lowerExp] using hd' L hl)
  have hp (p : ℕ) (hm : p ∈ WeakChenS1.Wang.largeQ η L) : ((2^k:ℕ) : ℝ)^(η/2) < p :=
    (block_half h2 hl hη.le).trans_lt (band_mem.mp hm).2.2.2.1
  apply raw (frame_large η h2 hu hD) hk hη' (le_refl R) (fun p hm => (hp p hm).le)
    _ hJ hc
  · intro n
    change ‖(s n:ℂ)‖ ≤ _
    simpa using hb n
  · intro n hn
    have he : n ≤ smallLevel L := le_of_not_gt (fun h => hn (by simp [liftSeed,hs _ h]))
    exact (Nat.cast_le.mpr he).trans
      ((Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^(1/100000:ℝ))).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))
  intro p hm he
  exact (hr.trans_lt (hp p hm)).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)

end WangS1

end

end

section

/-!
Transfer the moving-residue theorem to the full lower Rosser weight.
All moduli and coefficients are kept unchanged through this transfer.
-/

noncomputable section
namespace WeakChenS1.Wang
open Filter Finset
open Goldbach.Dyadic2k.HighModulus (DirichletGRH)

private theorem seed_divisor_bound {η : ℝ} {N J : ℕ} {aU : ArithmeticFunction ℝ}
    (h : WangSieve.Seed η N aU) (d : ℕ) :
    |(aU * largeLower η N) d| ≤ (((J+J+4:ℕ):ℝ)+1) * (d.divisors.card : ℝ)^(J+J+4) := by
  by_cases hd : d = 0
  · subst d
    simp only [ArithmeticFunction.map_zero, abs_zero]
    positivity
  have hc : (1:ℝ) ≤ d.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hd⟩
  exact (lower_bound h d).trans ((pow_le_pow_right₀ hc (by omega : 1 ≤ J+J+4)).trans
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity))))

theorem high_of_good (hgrh : DirichletGRH)
    (h : WangS1.AdaptedBound565 FIGold.goodCost) : High := by
  intro η hη _ ε hε
  obtain ⟨J,_,hgood⟩ := WangS1.good_raw_split565 hη
  filter_upwards [hgood, WangS1.distribution_of_good565 h hgrh (J+J+4) ε hε,
    eventually_ge_atTop 200] with k hgood' hh hk
  intro N heven hl hu aU hr'
  have hN : 2 ≤ N := by
    have h4 : 4 ≤ (2:ℕ)^k := by
      exact (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have ha : ∀ n, WangSieve.smallLevel N < n → aU n = 0 :=
    fun n hn => hr'.support n (fun h => hn.not_ge h.2)
  have hg := hgood' N hN hl hu aU ha hr'.bounded
  exact hh N heven hl hu (↑(aU * largeLower η N) : ℕ → ℝ)
    ⟨fun r _ => seed_divisor_bound (J := J) hr' r, hg.window hk⟩

end WeakChenS1.Wang
end

end
