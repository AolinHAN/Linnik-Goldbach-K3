import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Packet

/-!
Adapted from Conjectures.Goldbach.RoughSemiprimeJointTenth.WeightedDistribution,
goldbach-proofs 535756d182695a46dcc52db63def774131db933d, Apache-2.0.
The expansion also follows WangS1.Split and WangS1.Split565 in
PortWangSieveS1BaseCountLowerPremise and WeakChenLi2026S1SieveLower,
commit d4e785c37e7733e64e175f86b07156eb324f7f0f, Apache-2.0.

A choice of real or imaginary part in the first three factors leaves
one signed linear functional on the fourth factor. This keeps the
eight-term cost even though all three residual factors are sliced.
-/

section
open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace Wang2.Sort
open WangS1.Split (Choice signed signed_le Bounded Length Rough mass Rows coord
  output conv_apply_real coord_zero coord_le expand_coord)
open Wang2.Pack (Weight Small Limits Capped)

def Simple (k J : ℕ) (ν : ℝ) (w : Weight) : Prop :=
  ∃ (f a b c : Weight) (q x y z : ℝ), Limits ν q x y z ∧
  Small J f ∧ Small J a ∧ Small J b ∧ Small J c ∧ Capped (2^k) q f ∧
  Capped (2^k) x a ∧ Capped (2^k) y b ∧ Capped (2^k) z c ∧
  Pack.Rough (2^k) a ∧ Pack.Rough (2^k) b ∧ Pack.Rough (2^k) c ∧ w = f*(a*b*c)

def Prepared (J k : ℕ) (ν : ℝ) (f g h d : ArithmeticFunction ℂ) : Prop :=
  ∃ q x y z : ℝ, Limits ν q x y z ∧ Bounded J f ∧ Bounded J g ∧ Bounded J h ∧ Bounded J d ∧
    Length k q f ∧ Length k x g ∧ Length k y h ∧ Length k z d ∧ Rough k g ∧ Rough k h ∧ Rough k d

def lastCoord (v : Choice) (z : ℂ) (d : ArithmeticFunction ℂ) : Weight where
  toFun n := signed v (z * d n) / ‖z‖
  map_zero' := by simp [signed]

lemma lastCoord_zero (v : Choice) (z : ℂ) {d : ArithmeticFunction ℂ} {n : ℕ}
    (hn : lastCoord v z d n ≠ 0) : d n ≠ 0 := by
  intro he
  exact hn (by simp [lastCoord,signed,he])

lemma lastCoord_le (v : Choice) (z : ℂ) {d : ArithmeticFunction ℂ} {M : ℕ}
    (hd : Bounded M d) (n : ℕ) : |lastCoord v z d n| ≤ (n.divisors.card : ℝ)^M := by
  change |signed v (z * d n) / ‖z‖| ≤ _
  by_cases hz : z = 0
  · rw [hz,norm_zero,div_zero,abs_zero]; positivity
  rw [abs_div,abs_norm,div_le_iff₀ (norm_pos_iff.mpr hz)]
  refine (signed_le _ _).trans ?_
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hd n) (norm_nonneg _)

lemma lastCoord_eq (v : Choice) (z : ℂ) (d : ArithmeticFunction ℂ) (n : ℕ) :
    ‖z‖ * lastCoord v z d n = signed v (z * d n) := by
  change ‖z‖ * (signed v (z * d n) / ‖z‖) = _
  by_cases hz : z = 0
  · simp [hz,signed]
  exact mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)

theorem ready {k M J : ℕ} {ν : ℝ} {f g h d : ArithmeticFunction ℂ}
    (hp : Prepared M k ν f g h d) (hJ : M ≤ J) (z : ℂ) (v : Choice) :
    Simple k J ν (coord v.1 f * (coord v.2.1 g * coord v.2.2 h * lastCoord v z d)) := by
  obtain ⟨q,x,y,t,ht,hf,hg,hh,hd,hl,ha,hb,hc,hs,hr,hu⟩ := hp
  exact ⟨_,_,_,_,q,x,y,t,ht,coord_le v.1 (hf.mono hJ),coord_le v.2.1 (hg.mono hJ),
    coord_le v.2.2 (hh.mono hJ),lastCoord_le v z (hd.mono hJ),
    fun n hn => ⟨by positivity,by simpa using hl n (coord_zero v.1 hn)⟩,
    fun n hn => ⟨by positivity,by simpa using ha n (coord_zero v.2.1 hn)⟩,
    fun n hn => ⟨by positivity,by simpa using hb n (coord_zero v.2.2 hn)⟩,
    fun n hn => ⟨by positivity,by simpa using hc n (lastCoord_zero v z hn)⟩,
    fun n hn => hs n (coord_zero v.2.1 hn),fun n hn => hr n (coord_zero v.2.2 hn),
    fun n hn => hu n (lastCoord_zero v z hn),rfl⟩

section
variable {k : ℕ} {ν η : ℝ} {seed : ArithmeticFunction ℂ}

theorem prepare_list {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ}
    {xs l a b c : List ι} (hg : Rows k v g) (hs : Bounded 0 seed) (hl : Length k η seed)
    (he : xs.Perm (l ++ a ++ b ++ c))
    (hz : Pack.Limits ν (η + mass v l) (mass v a) (mass v b) (mass v c)) :
    ∃ f A B C : ArithmeticFunction ℂ, Prepared (xs.length+1) k ν f A B C ∧
      f * (A*B*C) = seed * (xs.map g).prod := by
  let f := seed * (l.map g).prod
  let A := (a.map g).prod
  let B := (b.map g).prod
  let C := (c.map g).prod
  have hlen : l.length + a.length + b.length + c.length = xs.length := by
    simpa only [List.length_append] using he.length_eq.symm
  have hf : Bounded (xs.length+1) f := by
    have ht : Bounded (0+l.length+1) f :=
      convolution_norm_le_divisors_pow hs (hg.bound_list l)
    exact ht.mono (by omega)
  have hmul : f * (A*B*C) = seed * (xs.map g).prod := by
    have hh := (he.map g).prod_eq
    simp only [List.map_append,List.prod_append] at hh
    unfold f A B C
    rw [hh]
    ac_rfl
  exact ⟨f,A,B,C,⟨_,_,_,_,hz,hf,(hg.bound_list a).mono (by omega),
    (hg.bound_list b).mono (by omega),(hg.bound_list c).mono (by omega),
    hl.mul (hg.length_list l),hg.length_list a,hg.length_list b,hg.length_list c,
    hg.rough_list a,hg.rough_list b,hg.rough_list c⟩,hmul⟩

end

section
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

theorem packet {M : ℕ} {f g h d : ArithmeticFunction ℂ}
    (hp : Prepared M k ν f g h d) (hJ : M ≤ J) (z : ℂ) :
    Expansion k J ν (fun n => (z * (f*(g*h*d)) n).re) (8*‖z‖) := by
  refine Expansion.mk (fun _ : Choice => ‖z‖)
    (fun v => coord v.1 f * (coord v.2.1 g * coord v.2.2 h * lastCoord v z d)) ?_
    (ready hp hJ z) ?_
  · rw [sum_const,nsmul_eq_mul,card_univ,abs_norm]
    norm_num [Choice,Fintype.card_prod]
  intro n
  rw [show f*(g*h*d) = d*(f*(g*h)) by ac_rfl,convolution_apply,mul_sum,Complex.re_sum]
  have hterm (a : ℕ) :
      (z * (d a * (f*(g*h)) (n/a))).re =
        ∑ v : Choice, signed v (z*d a) * divisorConvolution (coord v.1 f) (output v g h) (n/a) := by
    rw [← mul_assoc,expand_coord]
  simp_rw [hterm]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [show coord v.1 f * (coord v.2.1 g * coord v.2.2 h * lastCoord v z d) =
     lastCoord v z d * (coord v.1 f * (coord v.2.1 g * coord v.2.2 h)) by ac_rfl,
     convolution_apply,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc,lastCoord_eq,output,show divisorConvolution (coord v.2.1 g) (coord v.2.2 h) =
    (↑(coord v.2.1 g * coord v.2.2 h) : ℕ → ℝ) from funext (conv_apply_real _ _),conv_apply_real]

variable {η : ℝ} {seed : ArithmeticFunction ℂ}

theorem packet_list {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ}
    {xs l a b c : List ι} (hg : Rows k v g) (hs : Bounded 0 seed) (hl : Length k η seed)
    (he : xs.Perm (l ++ a ++ b ++ c))
    (hz : Pack.Limits ν (η + mass v l) (mass v a) (mass v b) (mass v c))
    (hJ : xs.length + 1 ≤ J) (z : ℂ) :
    Expansion k J ν (fun n => (z * (seed * (xs.map g).prod) n).re) (8*‖z‖) := by
  obtain ⟨f,A,B,C,hp,heq⟩ := prepare_list hg hs hl he hz
  rw [← heq]
  exact packet hp hJ z

theorem packet_fin {r : ℕ} {v : Fin r → ℝ} {g : Fin r → ArithmeticFunction ℂ}
    {l a b c : List (Fin r)} (hg : Rows k v g) (hs : Bounded 0 seed) (hl : Length k η seed)
    (he : (List.finRange r).Perm (l ++ a ++ b ++ c))
    (hz : Pack.Limits ν (η + mass v l) (mass v a) (mass v b) (mass v c))
    (hJ : r + 1 ≤ J) (z : ℂ) :
    Expansion k J ν (fun n => (z * (seed * ∏ i, g i) n).re) (8*‖z‖) := by
  simpa [Fin.prod_univ_def] using packet_list hg hs hl he hz (J := J) (by simpa using hJ) z

end
end Wang2.Sort
end
end


section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace Wang2.Pack
open Variance Rates

variable {n m k H L i J : ℕ} {f g : Weight} {x : ℝ}

def keep (p : ℕ → Prop) (f : Weight) : Weight where
  toFun n := if p n then f n else 0
  map_zero' := by simp

lemma keep_ne {p : ℕ → Prop} (hn : keep p f n ≠ 0) : p n ∧ f n ≠ 0 := by
  change (if p n then f n else 0) ≠ 0 at hn
  split at hn <;> simp_all

lemma Small.keep_on (h : Small J f) (p : ℕ → Prop) : Small J (keep p f) := by
  intro n
  change |if p n then f n else 0| ≤ _
  split
  · exact h n
  · rw [abs_zero];positivity

lemma Capped.keep_on (h : Capped H x f) (p : ℕ → Prop) : Capped H x (keep p f) :=
  fun n hn => h n (keep_ne hn).2

lemma Rough.keep_on (h : Rough H f) (p : ℕ → Prop) : Rough H (keep p f) :=
  fun n hn => h n (keep_ne hn).2

def clean (L : ℕ) := keep (Nat.Coprime L)

lemma clean_apply (L : ℕ) (f : Weight) (n : ℕ) :
    clean L f n = if L.Coprime n then f n else 0 := by
  simp [clean,keep]

lemma clean_mul (L : ℕ) (f g : Weight) : clean L (f*g) = clean L f * clean L g := by
  ext n
  rw [clean_apply,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  have heq : (if L.Coprime n then ∑ z ∈ n.divisorsAntidiagonal, f z.1*g z.2 else 0) =
      ∑ z ∈ n.divisorsAntidiagonal, if L.Coprime n then f z.1*g z.2 else 0 := by
    by_cases h : L.Coprime n <;> simp [h]
  rw [heq]
  apply sum_congr rfl
  intro z hz
  have he : L.Coprime n ↔ L.Coprime z.1 ∧ L.Coprime z.2 :=
    (Nat.mem_divisorsAntidiagonal.mp hz).1 ▸ Nat.coprime_mul_iff_right
  simp only [clean_apply,he]
  split_ifs <;> simp_all

lemma clean_unit (L : ℕ) (f : Weight) : Unit L (clean L f) :=
  fun _ hn => (keep_ne hn).1

lemma Unit.clean_eq (h : Unit L f) : clean L f = f := by
  ext n
  rw [clean_apply]
  split
  · rfl
  exact (not_not.mp (mt (h n) ‹¬ L.Coprime n›)).symm

def bandIndex (n : ℕ) := Nat.log 2 (n^4)
def slice (i : ℕ) := keep (fun n => bandIndex n = i)

lemma band_le (h : n ≤ 2^k) : bandIndex n ≤ k*4 := by
  have he := Nat.log_mono_right (b:=2) (Nat.pow_le_pow_left h 4)
  rwa [← pow_mul,Nat.log_pow (by decide : 1 < 2)] at he

lemma ratio (hn : 0 < n) (h : bandIndex m = bandIndex n) : 4*m ≤ 5*n := by
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m^4)
  unfold bandIndex at h
  rw [h,pow_succ 2 (Nat.log 2 (n^4))] at ht
  have hd := ht.trans_le (Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2
    (by positivity : n^4 ≠ 0)))
  by_contra! hx
  have hy := Nat.pow_le_pow_left hx.le 4
  rw [mul_pow,mul_pow] at hy
  omega

lemma slice_thin (i : ℕ) (f : Weight) : Thin (slice i f) :=
  fun _ _ hm hn => ratio (pos hn) ((keep_ne hm).1.trans (keep_ne hn).1.symm)

def slabs (k : ℕ) := range (k*4+1)

lemma slice_sum (h : n ≤ 2^k) (f : Weight) :
    (∑ i ∈ slabs k, slice i f n) = f n := by
  rw [slabs,sum_eq_single_of_mem (bandIndex n) (mem_range.mpr (Nat.lt_succ_of_le (band_le h)))]
  · simp [slice,keep]
  intro i _ hi
  simp [slice,keep,Ne.symm hi]

lemma sliced (hs : Small J f) (hc : Capped H x f) (hr : Rough H f)
    (L i : ℕ) : Atom H L J x (slice i (clean L f)) :=
  ⟨(hs.keep_on _).keep_on _,fun _ hn => clean_unit L f _ (keep_ne hn).2,
    (hc.keep_on _).keep_on _,(hr.keep_on _).keep_on _,slice_thin _ _⟩

end Wang2.Pack

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace Wang2.Pack
open Variance Rates

variable {k H J L : ℕ} {f g a b c : Weight} {p : ℕ → ℝ} {C : ℝ}

lemma assess_slice (k : ℕ) (p : ℕ → ℝ) (f g : Weight) :
    assess (2^k) (f*g) p = ∑ i ∈ slabs k, assess (2^k) (f*slice i g) p := by
  unfold assess
  rw [sum_comm (s:=slabs k)]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_mul,ArithmeticFunction.mul_apply]
  simp_rw [ArithmeticFunction.mul_apply]
  rw [sum_comm (s:=slabs k)]
  apply congrArg (· * p n)
  refine sum_congr rfl fun z hz => ?_
  have hm := (Nat.mem_divisorsAntidiagonal.mp hz).1
  have hpos : 0 < z.1*z.2 := (mem_Icc.mp hn).1.trans_eq hm.symm
  have hb := (Nat.le_mul_of_pos_left z.2 (Nat.pos_of_mul_pos_right hpos)).trans
    (hm.trans_le (mem_Icc.mp hn).2)
  rw [← mul_sum,slice_sum hb]

lemma both_slices (k : ℕ) (p : ℕ → ℝ) (f a b : Weight) :
    assess (2^k) (f*(a*b)) p =
      ∑ i ∈ slabs k, ∑ j ∈ slabs k, assess (2^k) (f*(slice i a*slice j b)) p := by
  rw [mul_comm a b,← mul_assoc,assess_slice]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc,mul_comm b,← mul_assoc,assess_slice]
  exact sum_congr rfl fun j _ => by rw [mul_assoc]

lemma three_slices (k : ℕ) (p : ℕ → ℝ) (f a b c : Weight) :
    assess (2^k) (f*(a*b*c)) p =
      ∑ i ∈ slabs k, ∑ j ∈ slabs k, ∑ l ∈ slabs k,
        assess (2^k) (f*(slice i a*slice j b*slice l c)) p := by
  rw [show f*(a*b*c) = (f*c)*(a*b) by ac_rfl,both_slices]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show f*c*(slice i a*slice j b) = f*(slice i a*slice j b)*c by ac_rfl,assess_slice]
  exact sum_congr rfl fun l _ => by rw [mul_assoc]

lemma slab_count (h : ∀ i j l, |assess (2^k) (f*(slice i a*slice j b*slice l c)) p| ≤ C) :
    |assess (2^k) (f*(a*b*c)) p| ≤ ((k:ℝ)*4+1)^3*C := by
  rw [three_slices]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ =>
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun l _ => h i j l))).trans_eq ?_)
  rw [sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,slabs,card_range]
  push_cast
  ring

end Wang2.Pack

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace Wang2.Pack
open Variance Rates

variable {k J L : ℕ} {C ν D : ℝ} {p : ℕ → ℝ} {w : Weight}

def Tested (k L J : ℕ) (ν : ℝ) (p : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ f a b c : Weight, Packet (2^k) L J ν f a b c →
    |assess (2^k) (f*(a*b*c)) p| ≤ C

lemma Tested.simple (h : Tested k L J ν p C) (hw : Sort.Simple k J ν w) :
    |assess (2^k) (clean L w) p| ≤ ((k:ℝ)*4+1)^3*C := by
  obtain ⟨f,a,b,c,q,x,y,z,hl,hf,ha,hb,hc,hq,hx,hy,hz,hra,hrb,hrc,rfl⟩ := hw
  rw [clean_mul,clean_mul,clean_mul]
  apply slab_count
  intro i j l
  exact h (clean L f) (slice i (clean L a)) (slice j (clean L b)) (slice l (clean L c))
    ⟨q,x,y,z,hl,hf.keep_on _,clean_unit _ _,hq.keep_on _,
      sliced ha hx hra _ _,sliced hb hy hrb _ _,sliced hc hz hrc _ _⟩

lemma Tested.transfer (h : Tested k L J ν p C) (hc : 0 ≤ C)
    (hw : Sort.Expansion k J ν w D) (hu : Unit L w) :
    |assess (2^k) w p| ≤ D*(((k:ℝ)*4+1)^3*C) := by
  obtain ⟨n,b,A,hb,hA,he⟩ := hw
  have hsum (d : ℕ) : w d = ∑ i, b i * clean L (A i) d := by
    by_cases hd : L.Coprime d
    · simpa only [clean_apply,ite_eq_left hd] using he d
    simp [clean_apply,hd,not_not.mp (mt (hu _) hd)]
  have heq : assess (2^k) w p = ∑ i, b i * assess (2^k) (clean L (A i)) p := by
    simp_rw [assess,hsum,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [heq]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => ?_)).trans
    ((sum_mul (s:=univ) (f:=fun i => |b i|) (a:=((k:ℝ)*4+1)^3*C)).ge.trans
    (mul_le_mul_of_nonneg_right hb (by positivity))))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h.simple (hA i)) (abs_nonneg _)

end Wang2.Pack

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace Wang2.Pack
open Variance Rates

open WangSieve

/-- Data supplied by a single Rosser term, including the initial Brun factor. -/
structure Ready (k L J : ℕ) (w : Weight) : Prop where
  unit : Unit L w
  small : Small 1 w
  level : Capped (2^k) (58205/100000) w
  expands : ∀ ν : ℝ, 24/1000 ≤ ν → ν ≤ 4175/10000 →
    Sort.Expansion k J ν w ((1+(k:ℝ))^J)

def loss (J a : ℕ) := 2*J+6+a
def save (H a : ℕ) := (H:ℝ)/(Real.log H)^a

theorem k_log :
    ∀ᶠ k : ℕ in atTop, (k:ℝ)*4+1 ≤ (Real.log ((2^k:ℕ):ℝ))^2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
    (5 / (Real.log 2)^2)
  filter_upwards [hk,eventually_ge_atTop 1] with k h h'
  have he : (1:ℝ) ≤ k := by exact_mod_cast h'
  have hu : 5 ≤ (k:ℝ)*(Real.log 2)^2 := (div_le_iff₀ (by positivity)).mp h
  simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  nlinarith only [he,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k)]

theorem absorb (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, (1+(k:ℝ))^J * (((k:ℝ)*4+1)^3*save (2^k) (loss J a)) ≤
      save (2^k) a := by
  filter_upwards [k_log,eventually_ge_atTop 1] with k h hk
  let H := (2^k:ℕ)
  have hl := Real.log_pos (show (1:ℝ) < H from by
    exact_mod_cast (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : k ≠ 0)))
  have ht : (k:ℝ)*4+1 ≤ (Real.log H)^2 := h
  have hs : 1+(k:ℝ) ≤ (Real.log H)^2 := by linarith
  have hv : 0 ≤ save H (loss J a) := by unfold save;positivity
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hs J)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 3) hv)
    (by positivity) (by positivity)).trans_eq ?_
  change _ = save H a
  unfold save loss
  rw [pow_add,pow_add,pow_mul]
  field_simp

def pay (J a : ℕ) := price J (loss J a)

theorem medium (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
      ∀ (M N : ℕ) (B A : Weight), Physical H P M N B A → Inside L B A →
      ShortUnits L A → Budget (Index J) (pay J a) H N A → middle H N →
      ∀ w : Weight, Ready k L J w →
      |assess H w (fun i => hbCentered L i (B*A))| ≤ save H a := by
  filter_upwards [packet_estimate J P (loss J a),absorb J a,
    eventually_ge_atTop 1] with k hp ha hk H L he hl hu M N B A hB hi hU hc hN w hw
  have ht : Tested k L J (r6Log H N) (fun i => hbCentered L i (B*A)) (save H (loss J a)) :=
    hp L he hl hu M N B A hB hi hU hc hN
  have hlog : 0 < Real.log H := Real.log_pos (by
    exact_mod_cast (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : k ≠ 0)))
  exact (ht.transfer (by unfold save;positivity) (hw.expands _ hN.1 hN.2) hw.unit).trans ha

end Wang2.Pack

end
end
