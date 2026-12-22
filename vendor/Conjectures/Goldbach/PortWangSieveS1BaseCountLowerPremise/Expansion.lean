import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Geometry
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Termination
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density

section

/-! Real trilinear expansions and their coefficient costs. -/

noncomputable section
namespace WangS1.Split
open Finset Goldbach.Dyadic2k.HighModulus

def Expansion (k J : ℕ) (ν : ℝ) (c : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
    (∑ i, |b i|) ≤ C ∧
    (∀ i, APFactor J k ν (α i) (β i) ∧ Shape (2^k) J ν (β i)) ∧
    ∀ r, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

variable {k J : ℕ} {ν C C' : ℝ} {c c' : ℕ → ℝ}

theorem Expansion.mk {ι : Type*} [Fintype ι] (b : ι → ℝ) (α β : ι → ℕ → ℝ)
    (h : (∑ i, |b i|) ≤ C)
    (hf : ∀ i, APFactor J k ν (α i) (β i) ∧ Shape (2^k) J ν (β i))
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

abbrev Choice := Bool × Bool × Bool

def comp (i : Bool) (z : ℂ) : ℝ := if i then z.im else z.re

def unit (i : Bool) : ℂ := if i then Complex.I else 1

def signed (v : Choice) (z : ℂ) :=
  (z * unit v.1 * unit v.2.1 * unit v.2.2).re

theorem comp_le (i : Bool) (z : ℂ) : |comp i z| ≤ ‖z‖ := by
  cases i
  · exact Complex.abs_re_le_norm _
  exact Complex.abs_im_le_norm _

theorem signed_le (v : Choice) (z : ℂ) : |signed v z| ≤ ‖z‖ := by
  have hu (i : Bool) : ‖unit i‖ = 1 := by cases i <;> simp [unit]
  exact (Complex.abs_re_le_norm _).trans_eq (by simp [norm_mul,hu])

theorem real_triple (z a b c : ℂ) :
    (z * (a * (b*c))).re =
      ∑ v : Choice, signed v z * (comp v.1 a * (comp v.2.1 b * comp v.2.2 c)) := by
  simp only [Choice,Fintype.sum_prod_type,Fintype.sum_bool,signed,unit,comp,ite_true,
    Bool.false_eq_true,ite_false,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im]
  ring

end WangS1.Split

end
end

section

noncomputable section
namespace WangS1.Split
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

def Bounded (J : ℕ) (f : ArithmeticFunction ℂ) : Prop :=
  ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ)^J

def Length (k : ℕ) (x : ℝ) (f : ArithmeticFunction ℂ) : Prop :=
  ∀ n, f n ≠ 0 → (n : ℝ) ≤ (2^k:ℝ)^x

def Rough (k : ℕ) (f : ArithmeticFunction ℂ) : Prop :=
  ∀ n, f n ≠ 0 → PrimeSupport (2^k) n

def Prepared (J k : ℕ) (ν : ℝ) (f g h : ArithmeticFunction ℂ) : Prop :=
  Bounded J f ∧ Bounded J g ∧ Bounded J h ∧ Length k (hbSplit ν) f ∧
  Rough k g ∧ Rough k h ∧
  ∃ p : Plan ν, Length k p.w g ∧ Length k p.t h ∧
    ∀ a b, g a ≠ 0 → h b ≠ 0 → HasPart (2^k) p.u (span ν-p.u) (a*b)

variable {k J K m n : ℕ} {f g : ArithmeticFunction ℂ} {x y : ℝ}

theorem split_mul (h : (f*g) n ≠ 0) :
    ∃ a b, n = a*b ∧ f a ≠ 0 ∧ g b ≠ 0 := by
  rw [convolution_apply] at h
  obtain ⟨a,ha,he⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨a,n/a,(Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)).symm,
    left_ne_zero_of_mul he,right_ne_zero_of_mul he⟩

theorem Bounded.mono (h : Bounded J f) (hle : J ≤ K) : Bounded K f := by
  intro n
  by_cases hn : n = 0
  · subst n; simp
  have hcard : (1 : ℝ) ≤ n.divisors.card := by
    exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1, by simp [hn]⟩)
  exact (h n).trans (pow_le_pow_right₀ hcard hle)

theorem Length.mono (h : Length k x f) (hle : x ≤ y) : Length k y f := by
  intro n hn
  exact (h n hn).trans (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hle)

theorem size_mul (ha : (m : ℝ) ≤ (2^k:ℝ)^x) (hb : (n : ℝ) ≤ (2^k:ℝ)^y) :
    ((m*n : ℕ) : ℝ) ≤ (2^k:ℝ)^(x+y) := by
  rw [Nat.cast_mul,Real.rpow_add (by positivity)]
  gcongr

theorem Length.mul (hf : Length k x f) (hg : Length k y g) : Length k (x+y) (f*g) := by
  intro n hn
  obtain ⟨a,b,rfl,ha,hb⟩ := split_mul hn
  exact size_mul (hf a ha) (hg b hb)

theorem support_iff :
    PrimeSupport (2^k) n ↔ 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∉ r3Primes (2^k) := by
  unfold PrimeSupport
  rw [roughMask_apply]
  by_cases hn : n = 0
  · simp [hn]
  simp [hn]

theorem Rough.mul (hf : Rough k f) (hg : Rough k g) : Rough k (f*g) := by
  intro n hn
  obtain ⟨a,b,rfl,ha,hb⟩ := split_mul hn
  obtain ⟨ha',ea⟩ := support_iff.mp (hf a ha)
  obtain ⟨hb',eb⟩ := support_iff.mp (hg b hb)
  apply support_iff.mpr
  exact ⟨Nat.mul_pos ha' hb',fun p hp h => (hp.dvd_mul.mp h).elim (ea p hp) (eb p hp)⟩

theorem one_value (h : (1 : ArithmeticFunction ℂ) n ≠ 0) : n = 1 := by
  by_contra hn
  exact h (ArithmeticFunction.one_apply_ne hn)

theorem length_one (k : ℕ) : Length k 0 1 := by
  intro n hn
  simp [one_value hn]

theorem rough_one (k : ℕ) : Rough k 1 := by
  intro n hn
  rw [one_value hn,support_iff]
  exact ⟨by decide,fun p hp he => False.elim (hp.not_dvd_one he)⟩

theorem divide_right (hm : 0 < m) (hn : 0 < n) (ha : (m : ℝ) ≤ (2^k:ℝ)^x)
    (hb : (n : ℝ) ≤ (2^k:ℝ)^y) : HasPart (2^k) x y (m*n) := by
  refine ⟨m,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos hm hn).ne'⟩,?_,?_⟩
  · simpa using ha
  · simpa [Nat.mul_div_cancel_left _ hm] using hb

theorem direct_divisor {ν : ℝ} (p : Plan ν) (hu : p.u = 0 ∨ p.u = p.w)
    (hm : 0 < m) (hn : 0 < n)
    (ha : (m : ℝ) ≤ (2^k:ℝ)^p.w) (hb : (n : ℝ) ≤ (2^k:ℝ)^p.t) :
    HasPart (2^k) p.u (span ν - p.u) (m*n) := by
  rcases hu with hu | hu
  · have hh := size_mul ha hb
    rw [p.split] at hh
    rw [hu,sub_zero]
    exact ⟨1,by simp [(Nat.mul_pos hm hn).ne'],by simp,by simpa using hh⟩
  rw [hu,show span ν - p.w = p.t by linarith [p.split]]
  exact divide_right hm hn ha hb

variable {r D : ℕ} {P : Finset ℕ} {j : Fin r → ℕ}

structure Rows {ι : Type*} (k : ℕ) (v : ι → ℝ) (g : ι → ArithmeticFunction ℂ) : Prop where
  bounded : ∀ i n, ‖g i n‖ ≤ 1
  size : ∀ i, Length k (v i) (g i)
  rough : ∀ i, Rough k (g i)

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

namespace Rows
variable {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ}
variable (hrows : Rows k v g)
include hrows

theorem rough_list (l : List ι) : Rough k (l.map g).prod := by
  induction l with
  | nil => exact rough_one k
  | cons i l ih => exact (hrows.rough i).mul ih

theorem length_list (l : List ι) : Length k (mass v l) (l.map g).prod := by
  induction l with
  | nil => simpa using length_one k
  | cons i l ih => simpa using (hrows.size i).mul ih

theorem bound_list (l : List ι) : Bounded l.length (l.map g).prod :=
  convolution_box_norm_le_divisors_pow l g hrows.bounded

end Rows
end WangS1.Split

end
end

section

/-!
A trilinear extension of the prime-box Fourier argument used in
FouvryIwaniec1983GoldbachUpperBound34over9.SieveRegions, from
logtrusoul's Dyadic2kLitRiNarrowStripSieve (Apache-2.0). The prime
factors are kept separate until the plan has selected the three lists.
-/

noncomputable section
namespace WangS1.Split
open Finset Dyadic2k.RI
open scoped Classical

private def point (n : ℕ) (z : ℂ) : ArithmeticFunction ℂ where
  toFun d := if d = n ∧ d ≠ 0 then z else 0
  map_zero' := by simp

private theorem point_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (z w : ℂ) :
    point m z * point n w = point (m*n) (z*w) := by
  ext d
  rw [convolution_apply]
  by_cases hd : d = m*n
  · subst d
    have hm' : m ∈ (m*n).divisors := Nat.mem_divisors.mpr
      ⟨dvd_mul_right _ _, (Nat.mul_pos hm hn).ne'⟩
    rw [sum_eq_single_of_mem m hm' (fun a _ ha => by simp [point,ha])]
    simp [Nat.mul_div_cancel_left _ hm,point,hm.ne',hn.ne']
  refine Eq.trans (sum_eq_zero ?_) (by simp [point,hd])
  intro a ha
  by_cases he : a = m
  · subst a
    have h : d/m ≠ n := fun e => hd (by rw [←e,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)])
    simp [point,h]
  simp [point,he]

private theorem point_prod {ι : Type*} (S : Finset ι) (x : ι → ℕ) (z : ι → ℂ)
    (hx : ∀ i ∈ S, 0 < x i) :
    ∏ i ∈ S, point (x i) (z i) = point (∏ i ∈ S, x i) (∏ i ∈ S, z i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    ext d
    simp only [ArithmeticFunction.one_apply,point]
    split <;> simp_all
  | insert i S hi ih =>
    have h := fun j (hj : j ∈ S) => hx j (mem_insert_of_mem hj)
    rw [prod_insert hi,prod_insert hi,prod_insert hi,ih h,point_mul
      (hx i (mem_insert_self ..)) (prod_pos h)]

private theorem sum_eval {ι : Type*} (S : Finset ι) (f : ι → ArithmeticFunction ℂ) (n : ℕ) :
    (∑ i ∈ S, f i) n = ∑ i ∈ S, f i n := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [sum_insert hi,sum_insert hi,ArithmeticFunction.add_apply,ih]

private def row (S : Finset ℕ) (c : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ∑ p ∈ S, point p (c p)

private theorem row_apply (S : Finset ℕ) (c : ℕ → ℂ) (n : ℕ) :
    row S c n = if n ∈ S ∧ n ≠ 0 then c n else 0 := by
  rw [row,sum_eval]
  by_cases hn : n ∈ S
  · rw [sum_eq_single_of_mem n hn (fun p _ hp => by simp [point,Ne.symm hp])]
    simp [point,hn]
  rw [sum_eq_zero (fun p hp => by simp [point,show n ≠ p from fun h => hn (h ▸ hp)])]
  simp [hn]

private theorem row_prod {r : ℕ} (S : Fin r → Finset ℕ) (c : Fin r → ℕ → ℂ)
    (hp : ∀ i p, p ∈ S i → 0 < p) (n : ℕ) :
    (∏ i, row (S i) (c i)) n =
      ∑ x ∈ Fintype.piFinset S, (∏ i, c i (x i)) * (if n = ∏ i, x i then 1 else 0) := by
  unfold row
  rw [prod_univ_sum,sum_eval]
  refine sum_congr rfl fun x hx => ?_
  have h (i : Fin r) (_ : i ∈ univ) : 0 < x i := hp i _ (Fintype.mem_piFinset.mp hx i)
  rw [point_prod univ x (fun i => c i (x i)) h]
  by_cases hn : n = ∏ i, x i
  · simp [point,hn,(prod_pos h).ne']
  simp [point,hn]

variable {r k D : ℕ} {P : Finset ℕ} {j : Fin r → ℕ}

abbrev Grid (k r : ℕ) := RosserRow r → ZMod (rosserGridModulus (2^k) r)

theorem fourier_tuple (h₂ : 2 ≤ D) (hD : D ≤ 2^k) (hP : ∀ p ∈ P, p.Prime)
    (hP' : ∀ p ∈ P, p ≤ 2^k) (t : Bool) (j : Fin r → ℕ) :
    ∃ (w : Grid k r → ℂ) (g : Grid k r → Fin r → ArithmeticFunction ℂ),
      (∑ a, ‖w a‖) ≤ (3 + 2 * Real.log (rosserGridModulus (2^k) r)) ^ Fintype.card (RosserRow r) ∧
      (∀ a i n, ‖g a i n‖ ≤ 1 ∧ (g a i n ≠ 0 → n ∈ primeBin P (j i))) ∧
      ∀ d, rosserBoxCount P j D t d = ∑ a, w a * (∏ i, g a i) d := by
  let H := 2^k
  let U := rosserGridScale H r
  let T := rowCutoff H D U (r := r)
  let v := rowCoordinate H U t (r := r)
  let S (i : Fin r) := primeBin P (j i)
  have hp (i p) (hm : p ∈ S i) : 0 < p ∧ p ≤ H :=
    ⟨(hP _ (mem_filter.mp hm).1).pos,hP' _ (mem_filter.mp hm).1⟩
  obtain ⟨ht,hv⟩ := rosser_grid_size (r := r) (h₂.trans hD)
    h₂ hD t
  obtain ⟨w,hw,hw'⟩ := multiple_box_cuts (ι := Fin r) T ht
  let c (a : Grid k r) (i : Fin r) (p : ℕ) := ∏ t, boxPhase (a t) (v t i p)
  let g (a : Grid k r) (i : Fin r) := row (S i) (c a i)
  refine ⟨w,g,hw,?_,?_⟩
  · intro a i n
    rw [show g a i = row (S i) (c a i) from rfl,row_apply]
    split
    · rename_i h
      exact ⟨by simp [c,norm_prod,boxPhase,ZMod.stdAddChar_apply],fun _ => h.1⟩
    exact ⟨by simp,fun h => False.elim (h rfl)⟩
  intro d
  rw [rosserBoxCount_eq_mask t P j h₂ hD
    (fun p hp => ⟨hP p hp,hP' p hp⟩)]
  unfold maskedPrimeBox
  calc
    _ = ∑ x ∈ Fintype.piFinset S,
        (∑ a, w a * ∏ i, c a i (x i)) * (if d = ∏ i, x i then 1 else 0) := by
      refine sum_congr rfl fun x hx => ?_
      rw [hw' (fun t i => v t i (x i))
        (hv x (fun i => hp i _ (Fintype.mem_piFinset.mp hx i)))]
    _ = _ := by
      simp_rw [g,row_prod S _ (fun i p hm => (hp i p hm).1)]
      simp only [sum_mul,mul_sum,mul_assoc]
      rw [sum_comm]

theorem fourier (f : Frame k D P) (j : Fin r → ℕ) :
    ∃ (w : Grid k r → ℂ) (g : Grid k r → Fin r → ArithmeticFunction ℂ),
      (∑ a, ‖w a‖) ≤ (3 + 2 * Real.log (rosserGridModulus (2^k) r)) ^ Fintype.card (RosserRow r) ∧
      (∀ a i n, ‖g a i n‖ ≤ 1 ∧ (g a i n ≠ 0 → n ∈ primeBin P (j i))) ∧
      ∀ d, rosserBoxCount P j D false d = ∑ a, w a * (∏ i, g a i) d :=
  fourier_tuple f.level₂ f.level_cap f.prime f.cap' false j

end WangS1.Split

end
end

section

noncomputable section
namespace WangS1.Split
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

variable {J M k : ℕ} {ν : ℝ} {f g h : ArithmeticFunction ℂ}

def coord (i : Bool) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℝ where
  toFun n := comp i (f n)
  map_zero' := by cases i <;> simp [comp]

theorem coord_zero (i : Bool) {n : ℕ} (h : coord i f n ≠ 0) : f n ≠ 0 := by
  intro he
  exact h (by cases i <;> simp [coord,comp,he])

theorem coord_le (i : Bool) (hf : Bounded M f) (n : ℕ) :
    |coord i f n| ≤ (n.divisors.card:ℝ)^M := (comp_le i _).trans (hf n)

theorem conv_apply_real (g h : ArithmeticFunction ℝ) (n : ℕ) :
    divisorConvolution g h n = (g*h) n := (convolution_apply _ _ _).symm

def output (v : Choice) (g h : ArithmeticFunction ℂ) : ℕ → ℝ :=
  divisorConvolution (coord v.2.1 g) (coord v.2.2 h)

theorem conv_coord (v : Choice) (z : ℂ) (n : ℕ) :
    signed v z * divisorConvolution (coord v.1 f) (output v g h) n =
    ∑ a ∈ n.divisors, ∑ b ∈ (n/a).divisors,
      signed v z * (comp v.1 (f a) * (comp v.2.1 (g b) * comp v.2.2 (h (n/a/b)))) := by
  simp only [divisorConvolution,output,coord,mul_sum]
  rfl

theorem expand_coord (z : ℂ) (n : ℕ) :
    (z * (f*(g*h)) n).re =
      ∑ v : Choice, signed v z * divisorConvolution (coord v.1 f) (output v g h) n := by
  simp_rw [conv_coord]
  rw [convolution_apply,mul_sum,Complex.re_sum,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [convolution_apply,mul_sum,mul_sum,Complex.re_sum,sum_comm]
  exact sum_congr rfl fun b _ => real_triple _ _ _ _

theorem prepared_real (hp : Prepared M k ν f g h) (hJ : M+M+1 ≤ J) (v : Choice) :
    APFactor J k ν (coord v.1 f) (output v g h) ∧ Shape (2^k) J ν (output v g h) := by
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

end WangS1.Split

end
end

section

noncomputable section
namespace WangS1.Split
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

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
  have hB' : Length k (span ν-p.u) B := hB.mono (by linarith [p.split])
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

end WangS1.Split

end
end

section

/-! The same prime-box Fourier transform is used for the marked factors
and the upper-sieve factors. Keep the bin labels until they are joined. -/

noncomputable section
namespace WangS1.Split
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open scoped Classical

def Series (k r : ℕ) (A : (Fin r → ℝ) → Prop) (f : ℕ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℂ)
    (v : ι → Fin r → ℝ) (g : ι → Fin r → ArithmeticFunction ℂ),
    (∑ a, ‖w a‖) ≤ rosserExpansionCost (2^k) r ∧
    (∀ a, Rows k (v a) (g a) ∧ A (v a)) ∧
    ∀ d, f d = ∑ a, w a * (∏ j, g a j) d

variable {k r D E : ℕ} {P : Finset ℕ} {t : Bool}
  {B : Finset (Fin r → ℕ)} {A : (Fin r → ℝ) → Prop}

theorem expansion_nonneg (k r : ℕ) : 0 ≤ rosserExpansionCost (2^k) r := by
  have hlog : 0 ≤ Real.log (rosserGridModulus (2^k) r) :=
    Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus (2^k) r))
  unfold rosserExpansionCost
  positivity

theorem series_of_boxes (f : Frame k D P) (hk : 0 < k)
    (h₂ : 2 ≤ E) (hE : E ≤ 2^k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hB : B ⊆ boxProfiles P (2^k) r E t)
    (hA : ∀ j ∈ B, A (fun a => tagWeight k (j a))) :
    Series k r A (fun d => ∑ j ∈ B, rosserBoxCount P j E t d) := by
  choose w g hw hg he using fourier_tuple (r := r) h₂ hE f.prime f.cap' t
  let F := ↥B × Grid k r
  refine ⟨F,inferInstance,fun a => w a.1.val a.2,
    fun a b => tagWeight k (a.1.val b),fun a => g a.1.val a.2,?_,?_,?_⟩
  · have hcnt : B.card ≤ (Nat.log 2 (2^k)+1)^r := by
      refine (card_le_card hB).trans ((card_le_card (filter_subset ..)).trans_eq ?_)
      simp [Fintype.card_piFinset,prod_const]
    have hlog : 0 ≤ Real.log (rosserGridModulus (2^k) r) :=
      Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus (2^k) r))
    unfold F
    rw [Fintype.sum_prod_type]
    refine (sum_le_sum (fun j _ => hw j.val)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,rosserExpansionCost]
    refine mul_le_mul (by exact_mod_cast hcnt) ?_ (by positivity) (by positivity)
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · exact fun a => ⟨rows_of_bin f hk hrough (hg a.1.val a.2),hA _ a.1.property⟩
  intro d
  dsimp only
  unfold F
  rw [Fintype.sum_prod_type,← sum_attach B]
  exact sum_congr rfl fun j _ => he j.val d

theorem boxes_real (B : Finset (Fin r → ℕ)) (P : Finset ℕ) (D d : ℕ) (t : Bool) :
    (∑ j ∈ B, rosserBoxCount P j D t d).im = 0 := by
  rw [Complex.im_sum]
  apply sum_eq_zero
  intro j _
  rw [rosserBoxCount,Complex.im_sum]
  apply sum_eq_zero
  intro x _
  split <;> simp

end WangS1.Split

end
end

section

/-! Summation of the Fourier pieces over the retained dyadic profiles and ranks. -/

noncomputable section
namespace WangS1.Split
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus WangSieve
open scoped Classical

variable {k D r J R : ℕ} {P : Finset ℕ} {ν η : ℝ} {seed : ArithmeticFunction ℂ}

def cost (k r : ℕ) :=
  8 * (3 + 2 * Real.log (rosserGridModulus (2^k) r)) ^ Fintype.card (RosserRow r)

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
      refine (card_le_card (filter_subset ..)).trans
        ((card_le_card (filter_subset ..)).trans_eq ?_)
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

def liftSeed (s : ArithmeticFunction ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => (s n : ℂ), by simp⟩

theorem raw (f : Frame k D P) (hk : (R+2)*100000 ≤ k)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ) : ℝ)^η ≤ p)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : R+1+(R+1)+1 ≤ J)
    (hcost : 2 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J)
    (s : ArithmeticFunction ℝ) (hs : Bounded 0 (liftSeed s))
    (hl : Length k (1/100000) (liftSeed s)) :
    RawSplit J k (↑(s * goodLower (bad k) P D) : ℕ → ℝ) := by
  intro ν hν hν'
  let c (r : Fin (R+1)) (n : ℕ) :=
    (-1:ℝ)^r.val * (∑ d ∈ n.divisors, liftSeed s d * selected k D r.val P (n/d)).re
  have hh (r : Fin (R+1)) : Expansion k J ν (c r) (2*rosserExpansionCost (2^k) r.val) := by
    have he := (Nat.mul_le_mul_right _ (Nat.add_le_add_right (show r.val ≤ R by omega) 2)).trans hk
    exact (degree_expansion f he hrough (by omega) hν hν' hs hl).scale _
      (by simp [abs_pow])
  have e : Expansion k J ν (↑(s * goodLower (bad k) P D) : ℕ → ℝ) ((1+(k:ℝ))^J) := by
    apply (Expansion.sum c _ hh).transfer
    · rwa [← mul_sum]
    intro n
    rw [convolution_apply]
    simp_rw [rank_expansion f hk hη hR hp,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    simp only [c,Complex.re_sum,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [show liftSeed s d = (s d : ℂ) from rfl, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  obtain ⟨N,b,A,B,hb,hpair,he⟩ := e
  exact ⟨N,b,A,B,hb,hpair,fun n _ => he n⟩

end WangS1.Split

end
end

section

/-!
Uniform factorization of the retained lower sieve over a dyadic block.
The seed is arbitrary subject to its support and pointwise size bounds.
-/

noncomputable section
namespace WangS1
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

namespace Split

theorem block_half {L k : ℕ} (h2 : 2 ≤ L) (hl : 2^k ≤ 2*L)
    {x : ℝ} (hx : 0 ≤ x) : ((2^k:ℕ) : ℝ)^(x/2) ≤ (L:ℝ)^x := by
  have hs : 2^k ≤ L^2 := hl.trans (by rw [sq]; exact Nat.mul_le_mul_right _ h2)
  refine (Real.rpow_le_rpow (by positivity) (show ((2^k:ℕ):ℝ) ≤ (L:ℝ)^2 by
    exact_mod_cast hs) (show 0 ≤ x/2 by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast_mul (by positivity)]
  congr 1
  push_cast
  ring

theorem frame_large {L k : ℕ} (η : ℝ) (h2 : 2 ≤ L) (hu : L ≤ 2^k)
    (hd : 2 ≤ lowerLevel L) : Frame k (lowerLevel L) (largeQ η L) := by
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hm : (L:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hu
  have hs {a : ℝ} (ha : a ≤ 1) : (L:ℝ)^a ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le h1 ha).trans_eq (Real.rpow_one _)
  refine ⟨hd,?_,?_,fun p hp => (band_mem.mp hp).1,?_,?_⟩
  · exact (Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^(54632/100000:ℝ))).trans
      (Real.rpow_le_rpow (by positivity) hm (by norm_num))
  · exact (Nat.floor_le_of_le (hs (by norm_num : (54632/100000:ℝ) ≤ 1))).trans hu
  · exact fun p hp => (band_mem.mp hp).2.2.2.2.trans
      (Real.rpow_le_rpow (by positivity) hm (by norm_num))
  intro p hp
  exact (Nat.cast_le (α := ℝ) |>.mp ((band_mem.mp hp).2.2.2.2.trans (hs (by norm_num)))).trans hu

theorem rough_cut {x : ℝ} (hx : 0 < x) :
    ∀ᶠ k : ℕ in atTop, (ablRoughPrimeBound ((2^k:ℕ) : ℝ) : ℝ) ≤ ((2^k:ℕ) : ℝ)^x := by
  have hd : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd)
  have hh := Real.tendsto_log_atTop.comp hlog
  filter_upwards [hh.eventually_ge_atTop 1,hh.eventually_ge_atTop (1/x)] with k h1 h2
  let H := ((2^k:ℕ):ℝ)
  change 1 ≤ Real.log (Real.log H) at h1
  change 1/x ≤ Real.log (Real.log H) at h2
  have hH : 1 ≤ H := by unfold H; exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := k))
  refine (Nat.floor_le (show 0 ≤ ablRoughCutoff H by unfold ablRoughCutoff; positivity)).trans ?_
  change ablRoughCutoff H ≤ H^x
  rw [ablRoughCutoff,Real.rpow_def_of_pos (zero_lt_one.trans_le hH),Real.exp_le_exp,
    div_le_iff₀ (pow_pos (zero_lt_one.trans_le h1) 2),mul_assoc]
  refine le_mul_of_one_le_right (Real.log_nonneg hH) ?_
  rw [mul_comm]
  exact (div_le_iff₀ hx).mp (h2.trans (by nlinarith))

theorem block_cost (R : ℕ) :
    ∃ J : ℕ, R+1+(R+1)+1 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      2 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J := by
  obtain ⟨C,_,hc⟩ := rosserWholeCost_dyadic R
  let m := (R+1)^2
  refine ⟨max (R+1+(R+1)+1) (m+1),le_max_left _ _,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2*C)] with k hk
  calc
    _ ≤ 2 * (C * (1+(k:ℝ))^m) := mul_le_mul_of_nonneg_left (hc k) (by norm_num)
    _ ≤ (1+(k:ℝ))^(m+1) := by
      rw [← mul_assoc,pow_succ']
      exact mul_le_mul_of_nonneg_right (hk.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)
    _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (le_max_right _ _)

end Split

open Split

theorem good_raw_split {η : ℝ} (hη : 0 < η) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, 2 ≤ L → 2^k ≤ 2*L → L ≤ 2^k →
      ∀ seed : ArithmeticFunction ℝ, (∀ n, smallLevel L < n → seed n = 0) →
      (∀ n, |seed n| ≤ 1) →
      RawSplit J k (↑(seed * goodLower (bad k) (largeQ η L) (lowerLevel L)) : ℕ → ℝ) := by
  let R := ⌈1/(η/2)⌉₊
  obtain ⟨J,hJ,hcost⟩ := block_cost R
  refine ⟨J,by omega,?_⟩
  have hη' := half_pos hη
  have hd := ((tendsto_rpow_atTop (show 0 < (54632/100000:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [hcost,rough_cut hη', eventually_ge_atTop ((R+2)*100000),
    eventually_on_block hd] with k hc hr hk hd'
  intro L h2 hl hu s hs hb
  have hD : 2 ≤ lowerLevel L := Nat.le_floor (by simpa using hd' L hl)
  have hp (p : ℕ) (hm : p ∈ largeQ η L) : ((2^k:ℕ) : ℝ)^(η/2) < p :=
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
