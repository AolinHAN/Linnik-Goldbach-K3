import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part006
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Identity
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Geometry
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Windows

section

/-!
The three weight plans below use the whole right modulus, a bounded
initial segment, or no initial segment. Shared support predicates
and trimming estimates come from the original Wang geometry.
-/

noncomputable section
namespace WangS1
open Finset Filter Goldbach.Dyadic2k.HighModulus

def level565 : ℝ := 565 / 1000
def span565 (ν : ℝ) := level565 - hbSplit ν
def freq565 (ν : ℝ) := level565 + span565 ν + ν - 1

structure Plan565 (ν : ℝ) where
  u : ℝ
  w : ℝ
  t : ℝ
  u₀ : 0 ≤ u
  w₀ : 0 ≤ w
  t₀ : 0 ≤ t
  split : w + t = span565 ν
  cap : u ≤ 9 / 100
  inside : u ≤ span565 ν
  costs : u = 0 ∧ ((ν < 4348/10000 ∧ w = span565 ν) ∨
    (4348/10000 ≤ ν ∧ ν < 448/1000 ∧ 3/100 ≤ w ∧ w ≤ 9/100) ∨
    (448/1000 ≤ ν ∧ w = 0))

theorem split_le565 {ν : ℝ} (h : ν ≤ 1/2) : hbSplit ν ≤ level565 := by
  unfold hbSplit level565
  split <;> linarith

theorem span_nonneg565 {ν : ℝ} (h : ν ≤ 1/2) : 0 ≤ span565 ν :=
  sub_nonneg.mpr (split_le565 h)

end WangS1
end

end

section

noncomputable section
namespace WangS1
open Finset Filter Goldbach.Dyadic2k.HighModulus

def Shape565 (H J : ℕ) (ν : ℝ) (β : ℕ → ℝ) : Prop :=
  ∃ (p : Plan565 ν) (W T : ℕ → ℝ),
    (∀ n, |W n| ≤ (n.divisors.card : ℝ)^J ∧ |T n| ≤ (n.divisors.card : ℝ)^J) ∧
    (∀ n, W n ≠ 0 → PrimeSupport H n ∧ (n : ℝ) ≤ (H : ℝ)^p.w) ∧
    (∀ n, T n ≠ 0 → PrimeSupport H n ∧ (n : ℝ) ≤ (H : ℝ)^p.t) ∧
    (∀ a b, W a ≠ 0 → T b ≠ 0 → HasPart H p.u (span565 ν - p.u) (a*b)) ∧
    β = divisorConvolution W T

def APFactor565 (J k : ℕ) (ν : ℝ) (α β : ℕ → ℝ) : Prop :=
  let H : ℕ := 2 ^ k
  (∀ n : ℕ, |α n| ≤ (n.divisors.card : ℝ) ^ J ∧ |β n| ≤ (n.divisors.card : ℝ) ^ J) ∧
  (∀ n : ℕ, (⌊(H : ℝ) ^ hbSplit ν⌋₊ < n → α n = 0) ∧
    (⌊(H : ℝ) ^ span565 ν⌋₊ < n → β n = 0))

def DyadicShape565 (H J : ℕ) (ν : ℝ) (β : ℕ → ℝ) (A B : ℕ) : Prop :=
  ∃ (p : Plan565 ν) (W T : ℕ → ℝ),
    (∀ n, |W n| ≤ (n.divisors.card : ℝ)^J ∧ |T n| ≤ (n.divisors.card : ℝ)^J) ∧
    (∀ n, W n ≠ 0 → PrimeSupport H n ∧ (n : ℝ) ≤ (H : ℝ)^p.w) ∧
    (∀ n, T n ≠ 0 → PrimeSupport H n ∧ (n : ℝ) ≤ (H : ℝ)^p.t) ∧
    (∀ a b, W a ≠ 0 → T b ≠ 0 → HasPart H p.u (span565 ν - p.u) (a*b)) ∧
    InBox A W ∧ InBox B T ∧ β = divisorConvolution W T

def BoxShape565 (H J : ℕ) (ν : ℝ) (β : ℕ → ℝ) (R : ℕ) : Prop :=
  ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ A*B ≤ 2*R ∧ R ≤ 4*A*B ∧ DyadicShape565 H J ν β A B

def RightShape565 (H J D R : ℕ) (ν : ℝ) (ell : ℕ → ℕ → ℂ) : Prop :=
  ∃ β : ℕ → ℝ, BoxShape565 H J ν β R ∧
    ∀ d ∈ r4Ds H D, ∀ r ∈ r4Rs H R, ell d r = if d = 1 then (β r : ℂ) else 0

def Bins565 (H J : ℕ) (ν : ℝ) (β : ℕ → ℝ) : Prop :=
  ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ DyadicShape565 H J ν β A B

/-- The two outer weights have already absorbed the masks cutting out
the lower boundary of the interval of moduli. -/
def APWindow565 (J k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ ν : ℝ, 333/1000 ≤ ν → ν ≤ 1/2 →
    ∀ (G : ℕ → ℝ) (C : ℝ), 0 ≤ C →
    (∀ α β : ℕ → ℝ, APFactor565 J k ν α β → Bins565 (2^k) J ν β →
      ‖hbTest (r4Pairs565 k) (r3S (2^k)) (r3T (2^k)) G α
          (r3SmallBeta (2^k) β) 1 1‖ ≤ C) →
    |weightedError (highModuliAbove565 (49999/100000) k) c G| ≤
      (1 + (k : ℝ))^J * C

theorem ordinary_factor565 {k J : ℕ} {ν : ℝ} {α β : ℕ → ℝ}
    (h : APFactor565 J k ν α β) : FactorPair565 J k (hbSplit ν) α β := by
  exact h

theorem DyadicShape565.support {H J A B : ℕ} {ν : ℝ} {β : ℕ → ℝ}
    (h : DyadicShape565 H J ν β A B) {r : ℕ} (hr : β r ≠ 0) :
    PrimeSupport H r ∧ A*B ≤ r ∧ r < 4*A*B := by
  obtain ⟨_,W,T,_,hw,ht,_,ia,ib,rfl⟩ := h
  obtain ⟨m,hm,hn⟩ := exists_ne_zero_of_sum_ne_zero hr
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)
  have h₁ := left_ne_zero_of_mul hn
  have h₂ := right_ne_zero_of_mul hn
  have hx := (hw m h₁).1
  have hy := (ht _ h₂).1
  have ha := ia m h₁
  have hb := ib _ h₂
  have hu := Nat.mul_lt_mul_of_lt_of_lt ha.2 hb.2
  have ht' : 2*A*(2*B) = 4*A*B := by ring
  rw [he,ht'] at hu
  exact ⟨he ▸ hx.mul hy, (Nat.mul_le_mul ha.1 hb.1).trans_eq he, hu⟩

theorem DyadicShape565.unit_trim {H J A B : ℕ} {ν : ℝ} {β : ℕ → ℝ}
    (h : DyadicShape565 H J ν β A B) (L : ℕ) : DyadicShape565 H J ν (unitTrim L β) A B := by
  obtain ⟨p,W,T,hwt,hw,ht,hp,ia,ib,rfl⟩ := h
  have nz {g : ℕ → ℝ} {n : ℕ} (h : unitTrim L g n ≠ 0) : g n ≠ 0 := by
    intro he
    exact h (by simp [unitTrim,he])
  refine ⟨p, unitTrim L W, unitTrim L T, ?_, fun n hn => hw n (nz hn),
    fun n hn => ht n (nz hn), fun a b ha hb => hp a b (nz ha) (nz hb),
    fun n hn => ia n (nz hn), fun n hn => ib n (nz hn), unitTrim_convolution L W T⟩
  intro n
  by_cases hc : L.Coprime n
  · simpa only [unitTrim,ite_eq_left hc] using hwt n
  · simp only [unitTrim,ite_eq_right hc,abs_zero]
    exact ⟨by positivity,by positivity⟩

theorem BoxShape565.right {H J D R : ℕ} {ν : ℝ} {β : ℕ → ℝ}
    (h : BoxShape565 H J ν β R) (L : ℕ) :
    RightShape565 H J D R ν (fun d r => if L.Coprime r then r4Λ β 1 d r else 0) := by
  obtain ⟨A,B,ha,hb,hlo,hhi,h⟩ := h
  refine ⟨unitTrim L β,⟨A,B,ha,hb,hlo,hhi,h.unit_trim L⟩,?_⟩
  intro d hd r hr
  by_cases ho : d = 1
  · subst d
    simp only [r4Λ,unitTrim,one_mul,Pi.one_apply,mul_one,ite_true]
    split <;> simp
  have hend : β (d*r) = 0 := by
    by_contra hn
    have he := (r3_factor_unique (mem_filter.mp hd).2.2 (mem_filter.mp hr).2).1
    exact ho (he.symm.trans (h.support hn).1.factor.1)
  simp [r4Λ,hend,ho]

theorem box_of_nonzero565 {k J Q D R : ℕ} {ν : ℝ} {α β G : ℕ → ℝ}
    (h : Bins565 (2^k) J ν β) (hn : r4Sum565 k (Q,D,R) G α β 1 1 ≠ 0) :
    BoxShape565 (2^k) J ν β R ∧ (R : ℝ) ≤ ((2^k : ℕ) : ℝ) ^ span565 ν := by
  have bnd {r : ℕ} (hr : β r ≠ 0) : (r : ℝ) ≤ ((2^k : ℕ) : ℝ) ^ span565 ν := by
    obtain ⟨_,_,_,_,p,W,T,_,hw,ht,_,_,_,rfl⟩ := h
    obtain ⟨d,hd,hnz⟩ := exists_ne_zero_of_sum_ne_zero hr
    have hh := mul_le_mul (hw _ (left_ne_zero_of_mul hnz)).2
      (ht _ (right_ne_zero_of_mul hnz)).2 (by positivity) (by positivity)
    rw [← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),
      ← Real.rpow_add (by positivity),p.split] at hh
    exact hh
  unfold r4Sum565 hbTest at hn
  obtain ⟨p,hsl,hw⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨_,htag⟩ := mem_filter.mp hsl
  have hy : β p.2 ≠ 0 := by intro he; simp [r3SmallBeta,he] at hw
  obtain ⟨A,B,ha,hb,h⟩ := h
  obtain ⟨hrough,h₁,h₂⟩ := h.support hy
  simp only [r4Tag,Prod.mk.injEq,hrough.factor.2] at htag
  have ⟨_,h₃,h₄⟩ := r4_dyad_range hrough.1
  rw [htag.2.2] at h₃ h₄
  exact ⟨⟨A,B,ha,hb,h₁.trans h₄.le,h₃.trans h₂.le,h⟩,
    (Nat.cast_le.mpr h₃).trans (bnd hy)⟩

def RawSplit565 (J k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ ν : ℝ, 333/1000 ≤ ν → ν ≤ 1/2 →
    ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
      (∑ i, |b i|) ≤ (1 + (k : ℝ))^J ∧
      (∀ i, APFactor565 J k ν (α i) (β i) ∧ Shape565 (2^k) J ν (β i)) ∧
      ∀ r ∈ highModuli565 k, c r = ∑ i, b i * divisorConvolution (α i) (β i) r


end WangS1
end

end

section

/-!
Moving residue window bounds at level .565, using the existing
Fourier cutoff and the unchanged norm bounds.
-/

section

/-! Dyadic resolution of the two right-hand factors. -/
noncomputable section
namespace WangS1.Trilinear
open Finset Goldbach.Dyadic2k.HighModulus

variable {H k i j n A B J K : ℕ} {W T α β g b f : ℕ → ℝ} {ν : ℝ}

theorem clean565 (h : DyadicShape565 (2^k) J ν β A B) : r3SmallBeta (2^k) β = β := by
  funext n
  unfold r3SmallBeta
  by_cases hn : β n = 0
  · rw [hn,zero_mul]
  have hs := (h.support hn).1
  have hu : (1:ℝ) ≤ r3Y (2^k) :=
    Real.one_le_rpow (by exact_mod_cast one_le_pow₀ (by decide : (1:ℕ) ≤ 2)) (by norm_num)
  rw [r3_small_mass _ hs.1,hs.factor.1,Nat.cast_one,ite_eq_left hu,mul_one]

theorem factor_parts565 (hj : J+J+1 ≤ K) (ha : APFactor565 J k ν α β)
    (p : Plan565 ν)
    (hwt : ∀ n, |W n| ≤ (n.divisors.card : ℝ)^J ∧ |T n| ≤ (n.divisors.card : ℝ)^J)
    (hw : ∀ n, W n ≠ 0 → PrimeSupport (2^k) n ∧ (n : ℝ) ≤ ((2^k:ℕ) : ℝ)^p.w)
    (ht : ∀ n, T n ≠ 0 → PrimeSupport (2^k) n ∧ (n : ℝ) ≤ ((2^k:ℕ) : ℝ)^p.t)
    (hp : ∀ a b, W a ≠ 0 → T b ≠ 0 → HasPart (2^k) p.u (span565 ν - p.u) (a*b))
    (hf : ∀ n, |f n| ≤ 1) (hg : ∀ n, |g n| ≤ 1) (hb : ∀ n, |b n| ≤ 1) :
    APFactor565 K k ν (left α f) (divisorConvolution (part W g i) (part T b j)) ∧
    DyadicShape565 (2^k) K ν (divisorConvolution (part W g i) (part T b j)) (2^i) (2^j) := by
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

def triples565 (k : ℕ) : Finset Triple := (r4Pairs565 k).sigma fun p => p.2.divisors

theorem pair_range565 {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ r4Pairs565 k) :
    (0 < p.1 ∧ p.1 ≤ hbD565 k) ∧ 0 < p.2 ∧ p.2 ≤ hbD565 k := by
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
  exact ⟨mem_Ioc.mp ha,mem_Ioc.mp hb⟩

theorem triple_range565 {k : ℕ} {i : Triple} (hi : i ∈ triples565 k) :
    0 < i.1.1 ∧ i.1.1 ≤ hbD565 k ∧ 0 < i.2 ∧ i.2 ≤ hbD565 k ∧
      0 < i.1.2/i.2 ∧ i.1.2/i.2 ≤ hbD565 k := by
  obtain ⟨hp,hd⟩ := mem_sigma.mp hi
  obtain ⟨⟨ha,ha'⟩,hb,hb'⟩ := pair_range565 hp
  have h := Nat.dvd_of_mem_divisors hd
  exact ⟨ha,ha',Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd hb h).trans hb',
    Nat.div_pos (Nat.le_of_dvd hb h) (Nat.pos_of_mem_divisors hd),
    (Nat.div_le_self _ _).trans hb'⟩

theorem pair_filter565 (k : ℕ) :
    (((Ioc 0 (hbD565 k)).product (Ioc 0 (hbD565 k))).filter
      (fun p => p.1 * p.2 ∈ oddInterval (hbT k) (hbD565 k))) =
    (r4Pairs565 k).filter (fun p => hbT k < p.1*p.2) := by
  ext p
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    obtain ⟨hr,ho⟩ := mem_filter.mp hb
    obtain ⟨ht,hu⟩ := mem_Ioc.mp hr
    exact mem_filter.mpr ⟨r4_all_required565 _ _
      (mem_filter.mpr ⟨ha,mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_lt_of_lt ht,hu⟩,ho⟩⟩) ht,ht⟩
  · intro h
    obtain ⟨hp,ht⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hp).1
    obtain ⟨hr,ho⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨ha,mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht,(mem_Ioc.mp hr).2⟩,ho⟩⟩

theorem sliced565 (k : ℕ) (α W T G : ℕ → ℝ) :
    weightedError (highModuliAbove565 (49999/100000) k)
      (divisorConvolution α (divisorConvolution W T)) G =
    ∑ i ∈ triples565 k, z α W T G i * (if hbT k < i.1.1 * (i.2 * (i.1.2/i.2)) then 1 else 0) := by
  change weightedError (oddInterval (hbT k) (hbD565 k)) _ _ = _
  rw [weightedError_convolution_pairs, pair_filter565, sum_filter, triples565, sum_sigma]
  refine sum_congr rfl fun p hp => ?_
  by_cases ht : hbT k < p.1*p.2
  · rw [ite_eq_left ht,divisorConvolution,mul_sum,sum_mul]
    refine sum_congr rfl fun d hd => ?_
    simp only [z,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),ite_eq_left ht,mul_one]
  · rw [ite_eq_right ht]
    symm
    refine sum_eq_zero fun d hd => ?_
    simp [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),ht]

theorem triple_upper565 (k : ℕ) (α W T G : ℕ → ℝ) {C : ℝ}
    (h : ∀ f g b : ℕ → ℝ, (∀ n, |f n| ≤ 1) → (∀ n, |g n| ≤ 1) → (∀ n, |b n| ≤ 1) →
      |∑ i ∈ triples565 k, z α W T G i * f i.1.1 * g i.2 * b (i.1.2/i.2)| ≤ C) :
    |weightedError (highModuliAbove565 (49999/100000) k)
      (divisorConvolution α (divisorConvolution W T)) G| ≤ cost (hbT k) (hbD565 k) * C := by
  rw [sliced565]
  obtain ⟨ht,hu,_⟩ := hb_modulus_ranges565 k
  exact upper (triples565 k) _ (fun i => i.1.1) (fun i => i.2) (fun i => i.1.2/i.2)
    ht hu (fun _ hi => triple_range565 hi) h

theorem hbD_le565 (k : ℕ) : hbD565 k ≤ 2^k := by
  have hH : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast one_le_pow₀ (by decide : (1:ℕ) ≤ 2)
  have he := Real.rpow_le_rpow_of_exponent_le hH (by norm_num : (565/1000:ℝ) ≤ 1)
  rw [Real.rpow_one] at he
  exact (Nat.floor_mono he).trans_eq (Nat.floor_natCast _)

theorem cost_le565 (k : ℕ) : cost (hbT k) (hbD565 k) ≤ 200*(1+(k:ℝ)) := by
  let m := productCutoffModulus (hbT k) 3 (hbD565 k)
  have hm : 0 < m := by unfold m productCutoffModulus; positivity
  have hi : 1 ≤ 2^k := one_le_pow₀ (by decide)
  have hu : m ≤ 2^(8+2*k) := by
    refine (productCutoffModulus_le (hb_modulus_ranges565 k).2.1).trans ?_
    have hd : hbD565 k + 1 ≤ 2 * 2^k := by have := hbD_le565 k; omega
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

def block565 (k : ℕ) (α W T G f g b : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ p ∈ r4Pairs565 k, left α f p.1 *
    divisorConvolution (part W g i) (part T b j) p.2 * G (p.1*p.2)

theorem block_eq565 (k : ℕ) (α W T G f g b : ℕ → ℝ) :
    (∑ e ∈ triples565 k, z α W T G e * f e.1.1 * g e.2 * b (e.1.2/e.2)) =
    ∑ i ∈ range (k+1), ∑ j ∈ range (k+1), block565 k α W T G f g b i j := by
  have eq (i j : ℕ) : block565 k α W T G f g b i j =
      ∑ e ∈ triples565 k, left α f e.1.1 *
        (part W g i e.2 * part T b j (e.1.2/e.2)) * G (e.1.1*e.1.2) := by
    rw [triples565,sum_sigma]
    unfold block565
    refine sum_congr rfl fun p _ => ?_
    rw [divisorConvolution,mul_sum,sum_mul]
  simp_rw [eq]
  conv_rhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm (s := range (k+1)) (t := triples565 k)]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨hx,_,hy,hy',ht,ht'⟩ := triple_range565 he
  simp_rw [← sum_mul,← mul_sum,part_sum ht (ht'.trans (hbD_le565 k)),
    ← sum_mul,part_sum hy (hy'.trans (hbD_le565 k)),left,ite_eq_left hx,z]
  ring

def Test565 (K k : ℕ) (ν : ℝ) (G : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ α β : ℕ → ℝ, APFactor565 K k ν α β → Bins565 (2^k) K ν β →
      ‖hbTest (r4Pairs565 k) (r3S (2^k)) (r3T (2^k)) G α
        (r3SmallBeta (2^k) β) 1 1‖ ≤ C

theorem fromTest565 {k K : ℕ} {ν : ℝ} {G : ℕ → ℝ} {C : ℝ} (htest : Test565 K k ν G C)
    (α β : ℕ → ℝ) (hab : APFactor565 K k ν α β) (hb : Bins565 (2^k) K ν β) :
    |∑ p ∈ r4Pairs565 k, α p.1 * β p.2 * G (p.1*p.2)| ≤ C := by
  have h := htest α β hab hb
  obtain ⟨_,_,_,_,hs⟩ := hb
  rw [clean565 hs] at h
  simpa only [hbTest,Pi.one_apply,mul_one,← Complex.ofReal_sum,Complex.norm_real,
    Real.norm_eq_abs] using h

theorem raw_factor565 {k J K : ℕ} {ν : ℝ} {α β G : ℕ → ℝ} {C : ℝ}
    (hj : J+J+1 ≤ K) (ha : APFactor565 J k ν α β) (hβ : Shape565 (2^k) J ν β)
    (hc : 0 ≤ C) (htest : Test565 K k ν G C) :
    |weightedError (highModuliAbove565 (49999/100000) k) (divisorConvolution α β) G| ≤
      200*(1+(k:ℝ))*((1+(k:ℝ))^2*C) := by
  obtain ⟨p,W,T,hwt,hw,ht,hp,rfl⟩ := hβ
  refine (triple_upper565 k α W T G ?_).trans
    (mul_le_mul_of_nonneg_right (cost_le565 k) (by positivity))
  intro f g b hf hg hb
  rw [block_eq565]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (k+1), ∑ _j ∈ range (k+1), C := by
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      obtain ⟨hab,hbox⟩ := factor_parts565 (i := i) (j := j) hj ha p hwt hw ht hp hf hg hb
      exact fromTest565 htest _ _ hab ⟨_,_,by positivity,by positivity,hbox⟩
    _ = _ := by rw [sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]; push_cast; ring

end Trilinear

theorem RawSplit565.window {J k : ℕ} {c : ℕ → ℝ} (h : RawSplit565 J k c) (hk : 200 ≤ k) :
    APWindow565 (J+J+4) k c := by
  intro ν hν hν' G C hC ht
  obtain ⟨N,b,α,β,hb,hab,hc⟩ := h ν hν hν'
  refine (abs_weightedError_le_of_factorization (fun r hr => hc r ((hb_modulus_ranges565 k).2.2 hr))
    hb (by positivity) (fun i => Trilinear.raw_factor565 (K := J+J+4) (by omega) (hab i).1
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

end
