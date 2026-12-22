import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Geometry

section

/-! Dyadic resolution of the two right-hand factors. -/
noncomputable section
namespace WangS1.Trilinear
open Finset Goldbach.Dyadic2k.HighModulus

def part (W g : ℕ → ℝ) (i n : ℕ) : ℝ :=
  if 0 < n ∧ Nat.log 2 n = i then W n * g n else 0

def left (α f : ℕ → ℝ) (n : ℕ) : ℝ := if 0 < n then α n * f n else 0

variable {H k i j n A B J K : ℕ} {W T α β g b f : ℕ → ℝ} {ν : ℝ}

theorem split_pos (h : part W g i n ≠ 0) : W n ≠ 0 ∧ 0 < n ∧ Nat.log 2 n = i := by
  unfold part at h
  split at h
  · exact ⟨left_ne_zero_of_mul h,by assumption⟩
  · contradiction

theorem part_box : InBox (2^i) (part W g i) := by
  intro n hn
  obtain ⟨_,hn',rfl⟩ := split_pos hn
  exact (r4_dyad_range hn').2

theorem part_sum (hn : 0 < n) (hu : n ≤ 2^k) :
    (∑ i ∈ range (k+1), part W g i n) = W n * g n := by
  have hl : Nat.log 2 n ≤ k := by
    simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) hu
  simp [part, hn, hl]

theorem up_tau (h : J ≤ K) (hn : 0 < n) :
    (n.divisors.card : ℝ)^J ≤ (n.divisors.card : ℝ)^K := by
  have : 1 ≤ n.divisors.card := card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩⟩
  exact pow_le_pow_right₀ (by exact_mod_cast this) h

theorem part_size (hj : J ≤ K) (hw : |W n| ≤ (n.divisors.card : ℝ)^J)
    (hg : |g n| ≤ 1) : |part W g i n| ≤ (n.divisors.card : ℝ)^K := by
  unfold part
  split
  · rename_i h
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hg).trans (hw.trans (up_tau hj h.1))
  · rw [abs_zero]; positivity

theorem left_size (hj : J ≤ K) (ha : |α n| ≤ (n.divisors.card : ℝ)^J)
    (hf : |f n| ≤ 1) : |left α f n| ≤ (n.divisors.card : ℝ)^K := by
  unfold left
  split
  · rename_i h
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hf).trans (ha.trans (up_tau hj h))
  · rw [abs_zero]; positivity

theorem conv_size (hj : J+J+1 ≤ K)
    (hwt : ∀ d, |W d| ≤ (d.divisors.card : ℝ)^J ∧ |T d| ≤ (d.divisors.card : ℝ)^J) :
    |divisorConvolution W T n| ≤ (n.divisors.card : ℝ)^K := by
  by_cases hn : n = 0
  · subst n
    rw [divisorConvolution,Nat.divisors_zero,sum_empty,abs_zero]
    positivity
  have hm {d : ℕ} (hd : d ∣ n) : (d.divisors.card:ℝ)^J ≤ (n.divisors.card:ℝ)^J :=
    pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hn hd)) _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ n.divisors, ((n.divisors.card:ℝ)^J * (n.divisors.card:ℝ)^J) := by
      refine sum_le_sum fun d hd => ?_
      rw [abs_mul]
      exact mul_le_mul ((hwt d).1.trans (hm (Nat.dvd_of_mem_divisors hd)))
        ((hwt _).2.trans (hm (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))))
        (abs_nonneg _) (by positivity)
    _ = (n.divisors.card:ℝ)^(J+J+1) := by
      rw [sum_const,nsmul_eq_mul,pow_succ,pow_add,mul_comm]
    _ ≤ _ := up_tau hj (Nat.pos_of_ne_zero hn)

theorem clean (h : DyadicShape (2^k) J ν β A B) : r3SmallBeta (2^k) β = β := by
  funext n
  unfold r3SmallBeta
  by_cases hn : β n = 0
  · rw [hn,zero_mul]
  have hs := (h.support hn).1
  have hu : (1:ℝ) ≤ r3Y (2^k) :=
    Real.one_le_rpow (by exact_mod_cast one_le_pow₀ (by decide : (1:ℕ) ≤ 2)) (by norm_num)
  rw [r3_small_mass _ hs.1,hs.factor.1,Nat.cast_one,ite_eq_left hu,mul_one]

theorem factor_parts (hj : J+J+1 ≤ K) (ha : APFactor J k ν α β)
    (p : Plan ν)
    (hwt : ∀ n, |W n| ≤ (n.divisors.card : ℝ)^J ∧ |T n| ≤ (n.divisors.card : ℝ)^J)
    (hw : ∀ n, W n ≠ 0 → PrimeSupport (2^k) n ∧ (n : ℝ) ≤ ((2^k:ℕ) : ℝ)^p.w)
    (ht : ∀ n, T n ≠ 0 → PrimeSupport (2^k) n ∧ (n : ℝ) ≤ ((2^k:ℕ) : ℝ)^p.t)
    (hp : ∀ a b, W a ≠ 0 → T b ≠ 0 → HasPart (2^k) p.u (span ν - p.u) (a*b))
    (hf : ∀ n, |f n| ≤ 1) (hg : ∀ n, |g n| ≤ 1) (hb : ∀ n, |b n| ≤ 1) :
    APFactor K k ν (left α f) (divisorConvolution (part W g i) (part T b j)) ∧
    DyadicShape (2^k) K ν (divisorConvolution (part W g i) (part T b j)) (2^i) (2^j) := by
  have hj' : J ≤ K := by omega
  refine ⟨⟨fun n => ⟨left_size hj' (ha.1 n).1 (hf n),conv_size hj fun d =>
    ⟨part_size le_rfl (hwt d).1 (hg d),part_size le_rfl (hwt d).2 (hb d)⟩⟩,?_⟩,
    p,part W g i,part T b j,fun n => ⟨part_size hj' (hwt n).1 (hg n),
    part_size hj' (hwt n).2 (hb n)⟩,fun n hn => hw n (split_pos hn).1,
    fun n hn => ht n (split_pos hn).1,
    fun a b ha hb => hp a b (split_pos ha).1 (split_pos hb).1,part_box,part_box,rfl⟩
  intro n
  constructor
  · intro hn
    simp [left,(ha.2 n).1 hn]
  intro hn
  by_contra hnz
  obtain ⟨d,hd,h'⟩ := exists_ne_zero_of_sum_ne_zero hnz
  have hh := mul_le_mul (hw _ (split_pos (left_ne_zero_of_mul h')).1).2
    (ht _ (split_pos (right_ne_zero_of_mul h')).1).2 (by positivity) (by positivity)
  rw [← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),
    ← Real.rpow_add (by positivity),p.split] at hh
  exact not_lt_of_ge (Nat.le_floor hh) hn

end WangS1.Trilinear

end
end

section

/-! The high-modulus cutoff expressed on divisor triples. -/
noncomputable section
namespace WangS1.Trilinear
open Finset Goldbach.Dyadic2k.HighModulus

abbrev Triple := Σ _ : ℕ × ℕ, ℕ

def triples (k : ℕ) : Finset Triple := (r4Pairs k).sigma fun p => p.2.divisors

def z (α W T G : ℕ → ℝ) (i : Triple) :=
  α i.1.1 * (W i.2 * T (i.1.2/i.2)) * G (i.1.1*i.1.2)

theorem pair_range {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ r4Pairs k) :
    (0 < p.1 ∧ p.1 ≤ hbD k) ∧ 0 < p.2 ∧ p.2 ≤ hbD k := by
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
  exact ⟨mem_Ioc.mp ha,mem_Ioc.mp hb⟩

theorem triple_range {k : ℕ} {i : Triple} (hi : i ∈ triples k) :
    0 < i.1.1 ∧ i.1.1 ≤ hbD k ∧ 0 < i.2 ∧ i.2 ≤ hbD k ∧
      0 < i.1.2/i.2 ∧ i.1.2/i.2 ≤ hbD k := by
  obtain ⟨hp,hd⟩ := mem_sigma.mp hi
  obtain ⟨⟨ha,ha'⟩,hb,hb'⟩ := pair_range hp
  have h := Nat.dvd_of_mem_divisors hd
  exact ⟨ha,ha',Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd hb h).trans hb',
    Nat.div_pos (Nat.le_of_dvd hb h) (Nat.pos_of_mem_divisors hd),
    (Nat.div_le_self _ _).trans hb'⟩

theorem pair_filter (k : ℕ) :
    (((Ioc 0 (hbD k)).product (Ioc 0 (hbD k))).filter
      (fun p => p.1 * p.2 ∈ oddInterval (hbT k) (hbD k))) =
    (r4Pairs k).filter (fun p => hbT k < p.1*p.2) := by
  ext p
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    obtain ⟨hr,ho⟩ := mem_filter.mp hb
    obtain ⟨ht,hu⟩ := mem_Ioc.mp hr
    exact mem_filter.mpr ⟨r4_all_required _ _
      (mem_filter.mpr ⟨ha,mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_lt_of_lt ht,hu⟩,ho⟩⟩) ht,ht⟩
  · intro h
    obtain ⟨hp,ht⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hp).1
    obtain ⟨hr,ho⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨ha,mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht,(mem_Ioc.mp hr).2⟩,ho⟩⟩

theorem sliced (k : ℕ) (α W T G : ℕ → ℝ) :
    weightedError (highModuliAbove (49999/100000) k)
      (divisorConvolution α (divisorConvolution W T)) G =
    ∑ i ∈ triples k, z α W T G i * (if hbT k < i.1.1 * (i.2 * (i.1.2/i.2)) then 1 else 0) := by
  change weightedError (oddInterval (hbT k) (hbD k)) _ _ = _
  rw [weightedError_convolution_pairs, pair_filter, sum_filter, triples, sum_sigma]
  refine sum_congr rfl fun p hp => ?_
  by_cases ht : hbT k < p.1*p.2
  · rw [ite_eq_left ht,divisorConvolution,mul_sum,sum_mul]
    refine sum_congr rfl fun d hd => ?_
    simp only [z,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),ite_eq_left ht,mul_one]
  · rw [ite_eq_right ht]
    symm
    refine sum_eq_zero fun d hd => ?_
    simp [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),ht]

theorem triple_upper (k : ℕ) (α W T G : ℕ → ℝ) {C : ℝ}
    (h : ∀ f g b : ℕ → ℝ, (∀ n, |f n| ≤ 1) → (∀ n, |g n| ≤ 1) → (∀ n, |b n| ≤ 1) →
      |∑ i ∈ triples k, z α W T G i * f i.1.1 * g i.2 * b (i.1.2/i.2)| ≤ C) :
    |weightedError (highModuliAbove (49999/100000) k)
      (divisorConvolution α (divisorConvolution W T)) G| ≤ cost (hbT k) (hbD k) * C := by
  rw [sliced]
  obtain ⟨ht,hu,_⟩ := hb_modulus_ranges k
  exact upper (triples k) _ (fun i => i.1.1) (fun i => i.2) (fun i => i.1.2/i.2)
    ht hu (fun _ hi => triple_range hi) h

theorem hbD_le (k : ℕ) : hbD k ≤ 2^k := by
  have hH : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast one_le_pow₀ (by decide : (1:ℕ) ≤ 2)
  have he := Real.rpow_le_rpow_of_exponent_le hH (by norm_num : (14/25:ℝ) ≤ 1)
  rw [Real.rpow_one] at he
  exact (Nat.floor_mono he).trans_eq (Nat.floor_natCast _)

theorem cost_le (k : ℕ) : cost (hbT k) (hbD k) ≤ 200*(1+(k:ℝ)) := by
  let m := productCutoffModulus (hbT k) 3 (hbD k)
  have hm : 0 < m := by unfold m productCutoffModulus; positivity
  have hi : 1 ≤ 2^k := one_le_pow₀ (by decide)
  have hu : m ≤ 2^(8+2*k) := by
    refine (productCutoffModulus_le (hb_modulus_ranges k).2.1).trans ?_
    have hd : hbD k + 1 ≤ 2 * 2^k := by have := hbD_le k; omega
    calc
      _ ≤ (2 * (3 + 1) ^ 2 + 2) * (2 * 2^k)^2 := by gcongr
      _ = 136 * (2^k)^2 := by ring
      _ ≤ 2^(8+2*k) := by rw [pow_add,mul_comm 2 k,pow_mul]; gcongr; norm_num
  have hl := Real.log_le_log (Nat.cast_pos.mpr hm : 0 < (m:ℝ)) (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hl
  have h₂ := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (8+2*k))
  push_cast at hl h₃
  change (4+2*Real.log m)*8 ≤ _
  linarith [Nat.cast_nonneg (α:=ℝ) k]

end WangS1.Trilinear

end
end

section

/-! Lift a real factorization of the weights to the moving-residue test. -/
noncomputable section
namespace WangS1
open Finset Filter Goldbach.Dyadic2k.HighModulus
namespace Trilinear

def block (k : ℕ) (α W T G f g b : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ p ∈ r4Pairs k, left α f p.1 *
    divisorConvolution (part W g i) (part T b j) p.2 * G (p.1*p.2)

theorem block_eq (k : ℕ) (α W T G f g b : ℕ → ℝ) :
    (∑ e ∈ triples k, z α W T G e * f e.1.1 * g e.2 * b (e.1.2/e.2)) =
    ∑ i ∈ range (k+1), ∑ j ∈ range (k+1), block k α W T G f g b i j := by
  have eq (i j : ℕ) : block k α W T G f g b i j =
      ∑ e ∈ triples k, left α f e.1.1 *
        (part W g i e.2 * part T b j (e.1.2/e.2)) * G (e.1.1*e.1.2) := by
    rw [triples,sum_sigma]
    unfold block
    refine sum_congr rfl fun p _ => ?_
    rw [divisorConvolution,mul_sum,sum_mul]
  simp_rw [eq]
  conv_rhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm (s := range (k+1)) (t := triples k)]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨hx,_,hy,hy',ht,ht'⟩ := triple_range he
  simp_rw [← sum_mul,← mul_sum,part_sum ht (ht'.trans (hbD_le k)),
    ← sum_mul,part_sum hy (hy'.trans (hbD_le k)),left,ite_eq_left hx,z]
  ring

def Test (K k : ℕ) (ν : ℝ) (G : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ α β : ℕ → ℝ, APFactor K k ν α β → Bins (2^k) K ν β →
      ‖hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k)) G α
        (r3SmallBeta (2^k) β) 1 1‖ ≤ C

theorem fromTest {k K : ℕ} {ν : ℝ} {G : ℕ → ℝ} {C : ℝ} (htest : Test K k ν G C)
    (α β : ℕ → ℝ) (hab : APFactor K k ν α β) (hb : Bins (2^k) K ν β) :
    |∑ p ∈ r4Pairs k, α p.1 * β p.2 * G (p.1*p.2)| ≤ C := by
  have h := htest α β hab hb
  obtain ⟨_,_,_,_,hs⟩ := hb
  rw [clean hs] at h
  simpa only [hbTest,Pi.one_apply,mul_one,← Complex.ofReal_sum,Complex.norm_real,
    Real.norm_eq_abs] using h

theorem raw_factor {k J K : ℕ} {ν : ℝ} {α β G : ℕ → ℝ} {C : ℝ}
    (hj : J+J+1 ≤ K) (ha : APFactor J k ν α β) (hβ : Shape (2^k) J ν β)
    (hc : 0 ≤ C) (htest : Test K k ν G C) :
    |weightedError (highModuliAbove (49999/100000) k) (divisorConvolution α β) G| ≤
      200*(1+(k:ℝ))*((1+(k:ℝ))^2*C) := by
  obtain ⟨p,W,T,hwt,hw,ht,hp,rfl⟩ := hβ
  refine (triple_upper k α W T G ?_).trans
    (mul_le_mul_of_nonneg_right (cost_le k) (by positivity))
  intro f g b hf hg hb
  rw [block_eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (k+1), ∑ _j ∈ range (k+1), C := by
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      obtain ⟨hab,hbox⟩ := factor_parts (i := i) (j := j) hj ha p hwt hw ht hp hf hg hb
      exact fromTest htest _ _ hab ⟨_,_,by positivity,by positivity,hbox⟩
    _ = _ := by rw [sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]; push_cast; ring

end Trilinear

theorem RawSplit.window {J k : ℕ} {c : ℕ → ℝ} (h : RawSplit J k c) (hk : 200 ≤ k) :
    APWindow (J+J+4) k c := by
  intro ν hν hν' G C hC ht
  obtain ⟨N,b,α,β,hb,hab,hc⟩ := h ν hν hν'
  refine (abs_weightedError_le_of_factorization (fun r hr => hc r ((hb_modulus_ranges k).2.2 hr))
    hb (by positivity) (fun i => Trilinear.raw_factor (K := J+J+4) (by omega) (hab i).1
      (hab i).2 hC ht)).trans ?_
  have hk' : (200:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (1:ℝ) ≤ 1+k := by simp
  calc
    _ ≤ (1+(k:ℝ))^J * ((1+(k:ℝ)) * (1+k) * ((1+k)^2*C)) := by gcongr; linarith
    _ = (1+(k:ℝ))^(J+4) * C := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk₀ (by omega)) hC

end WangS1

end
end

section

/-! Product cutoff in the case of a direct two-factor estimate. -/
noncomputable section
namespace WangS1
open Finset Goldbach.Dyadic2k.HighModulus

namespace Trilinear
variable {J K k : ℕ} {ν C : ℝ} {α β G : ℕ → ℝ}

def AnyTest (K k : ℕ) (ν : ℝ) (G : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ α β : ℕ → ℝ, APFactor K k ν α β → Available (2^k) K ν α β →
      ‖hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k)) G α
        (r3SmallBeta (2^k) β) 1 1‖ ≤ C

theorem left_nz {f : ℕ → ℝ} {n : ℕ} (hn : left α f n ≠ 0) : α n ≠ 0 := by
  intro h
  exact hn (by simp [left,h])

theorem left_pair (hj : J ≤ K) (ha : APFactor J k ν α β)
    (hb : LeanRight (2^k) ν α β) (htest : AnyTest K k ν G C)
    (f g : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (hg : ∀ n, |g n| ≤ 1) :
    |∑ p ∈ r4Pairs k, (α p.1 * β p.2 * G (p.1*p.2)) * f p.1 * g p.2| ≤ C := by
  have hab : APFactor K k ν (left α f) (left β g) :=
    ⟨fun n => ⟨left_size hj (ha.1 n).1 (hf n),left_size hj (ha.1 n).2 (hg n)⟩,
      fun n => ⟨fun hn => by simp [left,(ha.2 n).1 hn],fun hn => by simp [left,(ha.2 n).2 hn]⟩⟩
  have hs : LeanRight (2^k) ν (left α f) (left β g) :=
    ⟨hb.1,fun r hr => hb.2.1 _ (left_nz hr),
      fun q r hq hr => hb.2.2 _ _ (left_nz hq) (left_nz hr)⟩
  have ht := htest _ _ hab (Or.inr hs)
  have he : r3SmallBeta (2^k) (left β g) = left β g := by
    funext n
    unfold r3SmallBeta
    by_cases hn : left β g n = 0
    · rw [hn,zero_mul]
    have hr := hs.2.1 n hn
    have hu : (1:ℝ) ≤ r3Y (2^k) :=
      Real.one_le_rpow (by exact_mod_cast one_le_pow₀ (by decide : (1:ℕ) ≤ 2)) (by norm_num)
    rw [r3_small_mass _ hr.1,hr.factor.1,Nat.cast_one,ite_eq_left hu,mul_one]
  rw [he] at ht
  simp only [hbTest,Pi.one_apply,mul_one,← Complex.ofReal_sum,Complex.norm_real,
    Real.norm_eq_abs] at ht
  apply le_trans _ ht
  refine le_of_eq (congrArg _ (sum_congr rfl fun p hp => ?_))
  obtain ⟨⟨hx,_⟩,hy,_⟩ := pair_range hp
  simp only [left,ite_eq_left hx,ite_eq_left hy]
  ring

theorem lean_factor (hj : J ≤ K) (ha : APFactor J k ν α β)
    (hb : LeanRight (2^k) ν α β) (hc : 0 ≤ C) (htest : AnyTest K k ν G C) :
    |weightedError (highModuliAbove (49999/100000) k) (divisorConvolution α β) G| ≤
      200*(1+(k:ℝ))*((1+(k:ℝ))^2*C) := by
  obtain ⟨ht,hu,_⟩ := hb_modulus_ranges k
  let z (p : ℕ × ℕ) := α p.1 * β p.2 * G (p.1*p.2)
  have he : weightedError (highModuliAbove (49999/100000) k) (divisorConvolution α β) G =
      ∑ p ∈ r4Pairs k, z p * (if hbT k < p.1 * (p.2 * 1) then 1 else 0) := by
    change weightedError (oddInterval (hbT k) (hbD k)) _ _ = _
    rw [weightedError_convolution_pairs,pair_filter,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    simp [z,mul_ite]
  rw [he]
  have h₀ : (1:ℝ) ≤ 1+(k:ℝ) := by simp
  have he' := one_le_pow₀ h₀ (n := 2)
  refine (upper (r4Pairs k) z Prod.fst Prod.snd (fun _ => 1) (C := C) ht hu ?_ ?_).trans
    (mul_le_mul (cost_le k) (le_mul_of_one_le_left hc he') hc (by positivity))
  · intro i hi
    obtain ⟨⟨a,b⟩,c,d⟩ := pair_range hi
    exact ⟨a,b,c,d,one_pos,ht.trans hu⟩
  · intro f g b hf hg hb'
    rw [← sum_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb' 1)).trans (left_pair hj ha hb htest f g hf hg)

theorem flexible_factor (hj : J+J+1 ≤ K) (ha : APFactor J k ν α β)
    (hb : Shape (2^k) J ν β ∨ LeanRight (2^k) ν α β)
    (hc : 0 ≤ C) (htest : AnyTest K k ν G C) :
    |weightedError (highModuliAbove (49999/100000) k) (divisorConvolution α β) G| ≤
      200*(1+(k:ℝ))*((1+(k:ℝ))^2*C) := by
  rcases hb with h|h
  · exact raw_factor hj ha h hc (fun _ _ hp hs => htest _ _ hp (Or.inl hs))
  · exact lean_factor (by omega) ha h hc htest

end Trilinear

theorem FlexSplit.window {J k : ℕ} {c : ℕ → ℝ} (h : FlexSplit J k c) (hk : 200 ≤ k) :
    FlexWindow (J+J+4) k c := by
  intro ν hν hν' G C hC ht
  obtain ⟨N,b,α,β,hb,hab,hc⟩ := h ν hν hν'
  refine (abs_weightedError_le_of_factorization (fun r hr => hc r ((hb_modulus_ranges k).2.2 hr))
    hb (by positivity) (fun i => Trilinear.flexible_factor (K := J+J+4) (by omega) (hab i).1
      (hab i).2 hC ht)).trans ?_
  have hk' : (200:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (1:ℝ) ≤ 1+k := by simp
  calc
    _ ≤ (1+(k:ℝ))^J * ((1+(k:ℝ)) * (1+k) * ((1+k)^2*C)) := by gcongr; linarith
    _ = (1+(k:ℝ))^(J+4) * C := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk₀ (by omega)) hC

end WangS1

end
end
