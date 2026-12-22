import Mathlib
import Conjectures.Goldbach.ContinuousParseval
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.DyadicWindow

open MeasureTheory Finset
open scoped Interval

namespace LinnikK3Outside.SteppedVariance

noncomputable section

/-- Sharp exponential sum with real coefficients on the positive integers through N. -/
def sharpSum (N : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 N, (f n : ℂ) * phase ((n : ℝ) * t)

lemma continuous_sharpSum (N : ℕ) (f : ℕ → ℝ) : Continuous (sharpSum N f) := by
  unfold sharpSum phase
  fun_prop

/-- A clipped right-closed interval with upper endpoint s and a prescribed residue. -/
def window (N d H : ℕ) (f : ℕ → ℝ) (s : ℕ) (r : ZMod d) : ℝ :=
  ∑ n ∈ Icc 1 N,
    if n ≤ s ∧ s < n + d * H ∧ (n : ZMod d) = r then f n else 0

private def coeff (N d H : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, ∑ j ∈ range H, if n + d * j = k then f n else 0

private lemma coeff_fourier (N d H : ℕ) (f : ℕ → ℝ) (t : ℝ) :
    (∑ k ∈ range (N + d * (H - 1) + 1), (coeff N d H f k : ℂ) * phase ((k : ℝ) * t)) =
      sharpSum N f t * B H ((d : ℝ) * t) := by
  classical
  unfold coeff sharpSum
  rw [B_eq_sum, sum_mul_sum]
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ j ∈ range H, ∑ k ∈ range (N + d * (H - 1) + 1),
        ((if n + d * j = k then f n else 0 : ℝ) : ℂ) * phase ((k : ℝ) * t) := by
      push_cast
      simp_rw [sum_mul]
      rw [sum_comm]
      exact sum_congr rfl (fun n _ => sum_comm)
    _ = _ := by
      refine sum_congr rfl fun n hn => sum_congr rfl fun j hj => ?_
      have hj' : j ≤ H - 1 := by have := mem_range.mp hj; omega
      have hk : n + d * j ∈ range (N + d * (H - 1) + 1) := by
        apply mem_range.mpr
        exact Nat.lt_succ_of_le (add_le_add (mem_Icc.mp hn).2 (Nat.mul_le_mul_left _ hj'))
      rw [sum_eq_single_of_mem (n + d * j) hk (fun k _ hne => by simp [Ne.symm hne])]
      simp only [ite_true, Nat.cast_add, Nat.cast_mul]
      rw [show ((n : ℝ) + (d : ℝ) * (j : ℝ)) * t =
        (n : ℝ) * t + (j : ℝ) * ((d : ℝ) * t) by ring, phase_add]
      ring

private lemma indices_eq {n d H k u : ℕ} (hd : 0 < d) (hu : u < d) :
    n ≤ k + u ∧ k + u < n + d * H ∧ (n : ZMod d) = (k : ZMod d) ↔
      ∃ j ∈ range H, n + d * j = k := by
  constructor
  · rintro ⟨h₁, h₂, hmod⟩
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub (n : ℤ) (k : ℤ) d).mp (by simpa using hmod)
    obtain ⟨j, he⟩ := h
    have hd' : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
    have hu' : (u : ℤ) < d := by exact_mod_cast hu
    have h₁' : (n : ℤ) ≤ (k : ℤ) + u := by exact_mod_cast h₁
    have h₂' : (k : ℤ) + u < (n : ℤ) + (d : ℤ) * H := by exact_mod_cast h₂
    have hj0 : 0 ≤ j := by
      by_contra! hj
      have hh : j ≤ -1 := by omega
      nlinarith only [mul_le_mul_of_nonneg_left hh hd'.le, he, h₁', hu']
    have hjH : j < (H : ℤ) := by
      by_contra! hj
      nlinarith only [mul_le_mul_of_nonneg_left hj hd'.le, he, h₂', Nat.cast_nonneg (α := ℤ) u]
    refine ⟨j.toNat, mem_range.mpr ?_, ?_⟩
    · exact_mod_cast (by simpa only [Int.toNat_of_nonneg hj0] using hjH : (j.toNat : ℤ) < H)
    · have he' : (n : ℤ) + (d : ℤ) * (j.toNat : ℤ) = k := by
        rw [Int.toNat_of_nonneg hj0]
        linarith only [he]
      exact_mod_cast he'
  · rintro ⟨j, hj, rfl⟩
    have hmul : d * (j + 1) ≤ d * H := Nat.mul_le_mul_left d (mem_range.mp hj)
    have hu' : d * j + u < d * (j + 1) := by rw [Nat.mul_succ]; omega
    exact ⟨by omega, by omega, by push_cast; simp⟩

private lemma coeff_eq_window (N d H : ℕ) (f : ℕ → ℝ) (k u : ℕ) (hd : 0 < d) (hu : u < d) :
    coeff N d H f k = window N d H f (k + u) (k : ZMod d) := by
  classical
  unfold coeff window
  refine sum_congr rfl fun n _ => ?_
  split_ifs with hn
  · obtain ⟨j, hj, he⟩ := indices_eq hd hu |>.mp hn
    rw [sum_eq_single_of_mem j hj]
    · simp [he]
    · intro b _ hbj
      refine ite_eq_right ?_
      intro hb
      apply hbj
      apply Nat.eq_of_mul_eq_mul_left hd
      omega
  · refine sum_eq_zero fun j hj => ite_eq_right ?_
    exact fun he => hn (indices_eq hd hu |>.mpr ⟨j, hj, he⟩)

/-- The normalized interval-window energy bounds the stepped Fourier energy. -/
theorem stepped_parseval_le (N d H : ℕ) [NeZero d] (f : ℕ → ℝ) (hH : 0 < H) :
    (d : ℝ) * (∫ t in (0 : ℝ)..1, ‖sharpSum N f t * B H (-(d : ℝ) * t)‖ ^ 2) ≤
      ∑ s ∈ range (N + d * H), ∑ r : ZMod d, (window N d H f s r) ^ 2 := by
  classical
  have hd : 0 < d := NeZero.pos d
  let K := N + d * (H - 1)
  have hparse :
      (∫ t in (0 : ℝ)..1, ‖sharpSum N f t * B H (-(d : ℝ) * t)‖ ^ 2) =
        ∑ k ∈ range (K + 1), (coeff N d H f k) ^ 2 := by
    refine Eq.trans (intervalIntegral.integral_congr fun t _ => ?_)
      (Conjectures.Goldbach.ContinuousParseval K (coeff N d H f))
    change ‖sharpSum N f t * B H (-(d : ℝ) * t)‖ ^ 2 =
      ‖∑ k ∈ range (K + 1), (coeff N d H f k : ℂ) * phase ((k : ℝ) * t)‖ ^ 2
    rw [show -(d : ℝ) * t = -((d : ℝ) * t) by ring, coeff_fourier, norm_mul, norm_mul, norm_B_neg]
  rw [hparse]
  let e : ℕ × ℕ → ℕ × ZMod d := fun p => (p.1 + p.2, (p.1 : ZMod d))
  have hinj : Set.InjOn e (↑(range (K + 1) ×ˢ range d) : Set (ℕ × ℕ)) := by
    intro a ha b hb he
    have ha' := (mem_range.mp (mem_product.mp (mem_coe.mp ha)).2)
    have hb' := (mem_range.mp (mem_product.mp (mem_coe.mp hb)).2)
    have hs := congrArg Prod.fst he
    have hz := congrArg Prod.snd he
    change a.1 + a.2 = b.1 + b.2 at hs
    change (a.1 : ZMod d) = (b.1 : ZMod d) at hz
    have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub (a.1 : ℤ) (b.1 : ℤ) d).mp (by simpa using hz)
    obtain ⟨j, hj⟩ := hdiv
    have hd' : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
    have ha'' : (a.2 : ℤ) < d := by exact_mod_cast ha'
    have hb'' : (b.2 : ℤ) < d := by exact_mod_cast hb'
    have hs' : (a.1 : ℤ) + a.2 = (b.1 : ℤ) + b.2 := by exact_mod_cast hs
    have hj0 : j = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hmul := mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) hd'.le
        nlinarith only [ha'', hb'', hmul, hj, hs', Nat.cast_nonneg (α := ℤ) a.2, Nat.cast_nonneg (α := ℤ) b.2]
      · have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ j by omega) hd'.le
        nlinarith only [ha'', hb'', hmul, hj, hs', Nat.cast_nonneg (α := ℤ) a.2, Nat.cast_nonneg (α := ℤ) b.2]
    rw [hj0, mul_zero] at hj
    exact Prod.ext (by omega) (by omega)
  have hmap : image e (range (K + 1) ×ˢ range d) ⊆ range (N + d * H) ×ˢ univ := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨ha1, ha2⟩ := mem_product.mp ha
    have hK : K + d = N + d * H := by
      dsimp only [K]
      rw [add_assoc, ← Nat.mul_succ]
      congr 2
      omega
    refine mem_product.mpr ⟨mem_range.mpr ?_, mem_univ _⟩
    dsimp only [e]
    have ht1 := mem_range.mp ha1
    have ht2 := mem_range.mp ha2
    omega
  have hcomp : (∑ p ∈ range (K + 1) ×ˢ range d, (coeff N d H f p.1) ^ 2) ≤
      ∑ p ∈ range (N + d * H) ×ˢ (univ : Finset (ZMod d)), (window N d H f p.1 p.2) ^ 2 := by
    refine sum_le_sum_of_injOn e hinj hmap (fun p hp => ?_) (fun _ _ _ => sq_nonneg _)
    rw [coeff_eq_window N d H f p.1 p.2 hd (mem_range.mp (mem_product.mp hp).2)]
  rw [sum_product, sum_product] at hcomp
  simpa only [sum_const, card_range, nsmul_eq_mul, ← mul_sum] using hcomp

end

end LinnikK3Outside.SteppedVariance
