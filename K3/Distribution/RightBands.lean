import K3.Distribution.MovingBlocks
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Geometry

/-! # The two dyadic bands of the product rs

The r and s coefficients are separate. Their convolution counts every
factorization, without a coprimality condition between the two factors. -/

noncomputable section
open Finset Goldbach.Dyadic2k.HighModulus WangS1
open scoped Classical
namespace K3.Pair.Factors

variable {N H L A K J : ℕ} {W R S : ℝ} {X Y Z : Bag} {b c : ℕ → ℝ}

def restrictTo (X : Bag) (a : ℕ → ℝ) (n : ℕ) := if n ∈ X then a n else 0

lemma restrictTo_mem {n : ℕ} (h : restrictTo X b n ≠ 0) : n ∈ X :=
  by_contra fun hn => h (ite_eq_right hn)

lemma restrictTo_small (h : ∀ n ∈ X, |b n| ≤ 1) (n : ℕ) : |restrictTo X b n| ≤ 1 := by
  by_cases hn : n ∈ X
  · simpa only [restrictTo,ite_eq_left hn] using h _ hn
  simp [restrictTo, hn]

theorem Piece.rough (h : Piece N L W R A Y) (hw : (ablRoughPrimeBound (H:ℝ):ℝ) < W)
    {n : ℕ} (hn : n ∈ Y) : PrimeSupport H n := by
  obtain ⟨hp,_,ha,_⟩ := h.1 _ hn
  refine ⟨hp, ?_⟩
  rw [roughMask_apply]
  refine ite_eq_left ⟨hp.ne', fun p pp hd hm => ?_⟩
  exact hw.not_ge ((ha p pp hd).trans (Nat.cast_le.mpr (Nat.mem_primesLE.mp hm).1))

lemma Piece.inBox (h : Piece N L W R A Y) : InBox A (restrictTo Y b) :=
  fun _ hn => mem_Ico.mp (h.2 (restrictTo_mem hn))

theorem Piece.paired (hy : Piece N L W R A Y) (hz : Piece N L W S K Z)
    (hw : (ablRoughPrimeBound (H:ℝ):ℝ) < W) (he : Even L)
    (hak : ∃ i : ℕ, A*K = 2^i) {y z : ℕ} (iy : y ∈ Y) (iz : z ∈ Z) :
    y*z ∈ r4Rs H (A*K) ∪ r4Rs H (2*(A*K)) := by
  have hyz : PrimeSupport H (y*z) := by
    have hp := hy.rough hw iy
    have hq := hz.rough hw iz
    refine ⟨Nat.mul_pos hp.1 hq.1, ?_⟩
    rw [roughMask_apply]
    refine ite_eq_left ⟨(Nat.mul_pos hp.1 hq.1).ne', fun p pp hd hm => ?_⟩
    have h₁ : W ≤ (p:ℝ) := (pp.dvd_mul.mp hd).elim
      ((hy.1 y iy).2.2.1 p pp) ((hz.1 z iz).2.2.1 p pp)
    exact hw.not_ge (h₁.trans (Nat.cast_le.mpr (Nat.mem_primesLE.mp hm).1))
  have ho : Odd (y*z) := Nat.coprime_two_left.mp
    (((hy.1 y iy).2.1.symm.mul_right (hz.1 z iz).2.1.symm).of_dvd_left he.two_dvd)
  have h1 := mem_Ico.mp (hy.2 iy)
  have h2 := mem_Ico.mp (hz.2 iz)
  obtain ⟨i,hi⟩ := hak
  have hu : y*z < 2*(2*(A*K)) :=
    (Nat.mul_lt_mul_of_lt_of_lt h1.2 h2.2).trans_eq (by ring)
  rw [mem_union]
  rcases lt_or_ge (y*z) (2*(A*K)) with h|h
  · left
    refine mem_filter.mpr ⟨r4_mem_band ho ?_,hyz.2⟩
    have hm : 2^i ≤ y*z := hi.ge.trans (Nat.mul_le_mul h1.1 h2.1)
    rw [hi,←pow_succ'] at h
    rw [r4Dyad,Nat.log_eq_of_pow_le_of_lt_pow hm h,hi]
  · right
    refine mem_filter.mpr ⟨r4_mem_band ho ?_,hyz.2⟩
    rw [hi,←pow_succ'] at h
    rw [hi,←pow_succ',←pow_succ'] at hu
    rw [r4Dyad,Nat.log_eq_of_pow_le_of_lt_pow h hu,hi,pow_succ']

def coefficients (Y Z : Bag) (b c : ℕ → ℝ) :=
  divisorConvolution (restrictTo Y b) (restrictTo Z c)

theorem coefficients_le (hb : ∀ n ∈ Y, |b n| ≤ 1) (hc : ∀ n ∈ Z, |c n| ≤ 1) (m : ℕ) :
    |coefficients Y Z b c m| ≤ (m.divisors.card:ℝ) := by
  unfold coefficients divisorConvolution
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ m.divisors, (1:ℝ) := sum_le_sum fun n _ => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (restrictTo_small hc _)).trans (restrictTo_small hb _)
    _ = _ := by simp

lemma coefficients_coprime (hy : Piece N L W R A Y) (hz : Piece N L W S K Z)
    {m : ℕ} (hm : coefficients Y Z b c m ≠ 0) : m.Coprime L := by
  obtain ⟨n,hn,h⟩ := exists_ne_zero_of_sum_ne_zero (show
    ∑ n ∈ m.divisors, restrictTo Y b n * restrictTo Z c (m/n) ≠ 0 from hm)
  have h₁ := (hy.1 _ (restrictTo_mem (left_ne_zero_of_mul h))).2.1
  have h₂ := (hz.1 _ (restrictTo_mem (right_ne_zero_of_mul h))).2.1
  simpa only [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hn)] using h₁.mul_left h₂

theorem coefficient_fibre (hy : ∀ y ∈ Y, 0 < y) (hz : ∀ z ∈ Z, 0 < z)
    (b c : ℕ → ℝ) (m : ℕ) :
    (∑ p ∈ (Y ×ˢ Z).filter (fun p => p.1*p.2=m), b p.1 * c p.2) = coefficients Y Z b c m := by
  let pred := fun y => y ∈ Y ∧ m/y ∈ Z
  have hconv : coefficients Y Z b c m = ∑ y ∈ m.divisors.filter pred, b y*c (m/y) := by
    rw [sum_filter,coefficients,divisorConvolution]
    refine sum_congr rfl fun y _ => ?_
    simp only [restrictTo,ite_and]
    split_ifs <;> simp
  rw [hconv]
  refine sum_bij' (fun p _ => p.1) (fun y _ => (y,m/y)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨y,z⟩ hp
    obtain ⟨hm, rfl⟩ := mem_filter.mp hp
    obtain ⟨iy,iz⟩ := mem_product.mp hm
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨dvd_mul_right ..,(Nat.mul_pos (hy _ iy) (hz _ iz)).ne'⟩,iy,?_⟩
    simpa only [Nat.mul_div_cancel_left _ (hy y iy)] using iz
  · intro y hy'
    obtain ⟨hd,iy,iz⟩ := mem_filter.mp hy'
    exact mem_filter.mpr ⟨mem_product.mpr ⟨iy,iz⟩, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)⟩
  · rintro ⟨y,z⟩ hp
    obtain ⟨hm, rfl⟩ := mem_filter.mp hp
    simp [Nat.mul_div_cancel_left _ (hy _ (mem_product.mp hm).1)]
  · exact fun _ _ => rfl
  · rintro ⟨y,z⟩ hp
    obtain ⟨hm, rfl⟩ := mem_filter.mp hp
    simp [Nat.mul_div_cancel_left _ (hy _ (mem_product.mp hm).1)]

def bandSum (H A : ℕ) (Y Z : Bag) (b c : ℕ → ℝ) (f : ℕ → ℝ) (q : ℕ) : ℂ :=
  ∑ m ∈ r4Rs H A, (coefficients Y Z b c m:ℂ) * (f (q*m):ℂ)

theorem two_bands (hy : Piece N L W R A Y) (hz : Piece N L W S K Z)
    (hw : (ablRoughPrimeBound (H:ℝ):ℝ) < W) (he : Even L)
    (hak : ∃ i : ℕ, A*K = 2^i) (a : Test) (b c f : ℕ → ℝ) (q : ℕ) :
    (∑ y ∈ Y, ∑ z ∈ Z, a q*(b y:ℂ)*(c z:ℂ)*(f (q*y*z):ℂ)) =
      a q * (bandSum H (A*K) Y Z b c f q + bandSum H (2*(A*K)) Y Z b c f q) := by
  let V := r4Rs H (A*K) ∪ r4Rs H (2*(A*K))
  have hsub (p : ℕ × ℕ) (hp : p ∈ Y ×ˢ Z) : p.1*p.2 ∈ V :=
    hy.paired hz hw he hak (mem_product.mp hp).1 (mem_product.mp hp).2
  have hd : Disjoint (r4Rs H (A*K)) (r4Rs H (2*(A*K))) := by
    refine disjoint_left.mpr fun m h₁ h₂ => ?_
    exact (mem_Ico.mp (mem_filter.mp (mem_filter.mp h₁).1).1).2.not_ge
      (mem_Ico.mp (mem_filter.mp (mem_filter.mp h₂).1).1).1
  let F (p : ℕ × ℕ) := a q * (b p.1:ℂ) * (c p.2:ℂ) * (f (q*p.1*p.2):ℂ)
  have hgroup := sum_fiberwise_of_maps_to (g:=fun p : ℕ × ℕ => p.1*p.2) (t:=V) hsub F
  rw [sum_product] at hgroup
  unfold bandSum
  rw [←sum_union hd, mul_sum]
  refine hgroup.symm.trans (sum_congr rfl fun m _ => ?_)
  rw [← coefficient_fibre (fun y iy => (hy.1 _ iy).1) (fun z iz => (hz.1 _ iz).1)]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  unfold F
  rw [mul_assoc q, (mem_filter.mp hp).2]
  ring

end K3.Pair.Factors
end
