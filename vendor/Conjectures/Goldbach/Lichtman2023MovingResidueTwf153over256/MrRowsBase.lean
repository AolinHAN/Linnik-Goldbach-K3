import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrCellDefs

/-!
Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 005 and 011,
and RoughSemiprimeJointTenth/MovingResidue.lean in Goldbach-Proofs, Apache-2.0.
The target of the kernel is independent of the support cutoff.
-/

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset FIGold
open Wang2.Pack (Weight)
open JointTenth.Variance (Physical Scale)
open scoped Classical

namespace MR.Row

variable {H M N Q R : ℕ} {x : Shell} {B α : Weight} {S : Finset ℕ} {w : Rows}

theorem ranges (hp : Physical H 2 M N B α) : 2*M ≤ H ∧ 2*N ≤ H := by
  have hn := hp.short
  have hm := hp.order
  exact ⟨((Nat.mul_le_mul_right M (show 2 ≤ N by omega)).trans_eq
    (Nat.mul_comm _ _)).trans hp.upper,
    (Nat.mul_le_mul_right N (show 2 ≤ M by omega)).trans hp.upper⟩

theorem rectangle (h : Rect H M N x B α) (q : ℕ) :
    centered H x.J q (α * B) = r4Rect x.J M N B α q := by
  obtain ⟨hM,hN⟩ := ranges h.phys
  have ho := h.short.odd (even_iff_two_dvd.mpr (dvd_mul_right 2 x.L))
  have hprod := h.phys.inside
  have hA := h.phys.right
  have hB := h.phys.left
  have hs : (Ioc M (2*M)).filter Odd ⊆ Ioc 0 H := by
    intro m hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hl,hu.trans hM⟩
  have ht : Ioc N (2*N) ⊆ Ioc 0 H := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hl,hu.trans hN⟩
  let W (v : ℕ) := if v < H ∧ Odd v then hbKernel x.J q v else 0
  have he : centered H x.J q (B * α) = ∑ v ∈ Ioc 0 H, (B*α) v * W v := by
    unfold centered W
    simp only [mul_ite,mul_zero,← sum_filter]
    congr 1
    ext v
    simp only [mem_filter,mem_Ico,mem_Ioc,Nat.odd_iff]
    omega
  rw [mul_comm α B,he,hb_unfold H B α W (fun n hn => by simp [W,not_lt.mpr hn.le]),
    ← sum_subset hs]
  · refine sum_congr rfl fun m hm => ?_
    rw [← sum_subset ht]
    · refine sum_congr rfl fun n _ => ?_
      by_cases ha : α n = 0
      · simp [ha]
      by_cases hb : B m = 0
      · simp [hb]
      have hmn := Nat.odd_mul.mpr ⟨(mem_filter.mp hm).2,ho n ha⟩
      simp [W,hprod n m ha hb,hmn]
    · intro n _ hn
      have ha : α n = 0 := by_contra fun h => hn (hA n h)
      simp [ha]
  · intro m _ hm
    refine sum_eq_zero fun n _ => ?_
    by_cases hb : B m = 0
    · simp [hb]
    have hmo : ¬ Odd m := fun h => hm (mem_filter.mpr ⟨hB m hb,h⟩)
    simp [W,Nat.odd_mul,hmo]

def entry (H N R : ℕ) (x : Shell) (α : Weight) (w : Rows) (z : ℕ × ℕ) : ℂ :=
  moveInner H x.J N R α (w z.1) 1 0 z.2 z.1 1

def adjusted (H N R : ℕ) (x : Shell) (α : Weight) (w : Rows) (z : ℕ × ℕ) : ℂ :=
  moveInner5 H x.J N R α (w z.1) 1 0 z.2 z.1 1

theorem expand (h : Rect H M N x B α) (w : Rows) (b R : ℕ) :
    (∑ r ∈ r4Rs H R, w b 1 r * (centered H x.J (b*r) (α*B) : ℂ)) =
      ∑ m ∈ r4MS M, (B m : ℂ) * entry H N R x α w (b,m) := by
  simp only [rectangle h, r4Rect, Complex.ofReal_sum, Complex.ofReal_mul,
    r3_hbKernel_cast, mul_sum, entry, moveInner, Nat.mod_one,
    ite_true, mul_one, r4MS]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun r _ => ?_
  rw [ite_eq_left (And.intro (Nat.coprime_one_right n) (Nat.coprime_one_right (b*r)))]
  ring

def outer (B : Weight) (z : ℕ × ℕ) := (z.1.divisors.card : ℝ)^2 * |B z.2|

theorem cauchy (h : Rect H M N x B α) (R : ℕ) (S : Finset ℕ) (w : Rows) :
    cellCost H R S w (fun q => centered H x.J q (α * B)) ^ 2 ≤
      (∑ z ∈ S ×ˢ r4MS M, outer B z ^ 2) *
      (∑ z ∈ S ×ˢ r4MS M, ‖entry H N R x α w z‖ ^ 2) := by
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq (S ×ˢ r4MS M)
    (outer B) (fun z => ‖entry H N R x α w z‖))
  unfold cellCost
  apply pow_le_pow_left₀ (sum_nonneg fun b _ => by positivity)
  rw [sum_product]
  refine sum_le_sum fun b _ => ?_
  rw [expand h w b R]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg _)).trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
  rfl

end MR.Row
end
