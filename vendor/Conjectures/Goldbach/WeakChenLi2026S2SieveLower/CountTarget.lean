import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density

/-!
Prime reflection counts.  The prime window and the logarithmic comparison are adapted from
logtrusoul, RoughSemiprimeJointTenth/CentralCount.lean, and the normalization uses
PortWangSieveS1BaseCountLowerPremise/Prefixes.lean, Goldbach-Proofs,
commit 535756d182695a46dcc52db63def774131db933d, Apache-2.0.
-/

open Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace Wang2.Count

def pool (L : ℕ) : Finset ℕ :=
  (Ioc (L / 100000) (L - 1)).filter (fun n => n.Prime ∧ L.Coprime n)

def volume (L : ℕ) : ℝ := ∑ p ∈ pool L, Real.log p

def revenue (L : ℕ) (w : ArithmeticFunction ℝ) : ℝ :=
  ∑ p ∈ pool L, Real.log p * divisorSum w (L-p)

def score (z : ℝ) (L : ℕ) : ℝ :=
  (∑ p ∈ primeInputs L, sieveSetIndicator (primeSet z L) (L-p)) / H L

def survivedAt (L m : ℕ) (z : ℝ) : Prop :=
  ∀ q ∈ allowed L, (q : ℝ) < (L : ℝ) ^ z → ¬ q ∣ m

def flag (z : ℝ) (L p : ℕ) : ℝ :=
  if p ∈ primeInputs L ∧ hasSurvived L (L-p) then
    if survivedAt L (L-p) z then 1 else 0
  else 0

def normalized (z : ℝ) (L : ℕ) : ℝ :=
  (∑ p ∈ range L, flag z L p) / H L

variable {L p : ℕ} {z C : ℝ} {w : ArithmeticFunction ℝ}

lemma mem_pool : p ∈ pool L ↔ (L < 100000*p ∧ p < L) ∧ p.Prime ∧ L.Coprime p := by
  rw [pool, mem_filter, mem_Ioc, Nat.div_lt_iff_lt_mul (by decide : 0 < (100000:ℕ)),
    Nat.mul_comm p 100000]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨h,hu⟩
    exact ⟨h, by omega⟩
  · rintro ⟨h,hu⟩
    exact ⟨h, by omega⟩

lemma pool_lt (hp : p ∈ pool L) : p < L := (mem_pool.mp hp).1.2

lemma pool_subset (L : ℕ) : pool L ⊆ primeInputs L := by
  intro p hp
  obtain ⟨⟨_,hlt⟩, hpr, hcp⟩ := mem_pool.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr hlt, hpr, hpr.coprime_iff_not_dvd.mp hcp.symm⟩

theorem revenue_le (hw : ∀ m : ℕ, m ≠ 0 →
    divisorSum w m ≤ sieveSetIndicator (primeSet z L) m) :
    revenue L w ≤ Real.log L *
      ∑ p ∈ primeInputs L, sieveSetIndicator (primeSet z L) (L-p) := by
  have h0 (p : ℕ) : 0 ≤ sieveSetIndicator (primeSet z L) (L-p) := by
    unfold sieveSetIndicator
    split <;> norm_num
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (pool_subset L)
    (fun p _ _ => mul_nonneg (Real.log_natCast_nonneg L) (h0 p)))
  refine sum_le_sum fun p hp => ?_
  have hlt := pool_lt hp
  refine (mul_le_mul_of_nonneg_left (hw _ (Nat.sub_pos_of_lt hlt).ne')
    (Real.log_natCast_nonneg p)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast (mem_pool.mp hp).2.1.pos) (Nat.cast_le.mpr hlt.le)) (h0 p)

lemma H_pos (hL : 1 < L) : 0 < H L := by
  have h := base_pos universal_half hL
  rw [base_eq hL] at h
  exact pos_of_mul_pos_right h (Real.log_natCast_nonneg _)

theorem score_lower (hL : 1 < L) (hw : ∀ m : ℕ, m ≠ 0 →
    divisorSum w m ≤ sieveSetIndicator (primeSet z L) m)
    (hc : C * base L ≤ revenue L w) : C ≤ score z L := by
  refine (le_div_iff₀ (H_pos hL)).mpr ?_
  apply le_of_mul_le_mul_left _ (Real.log_pos (show 1 < (L:ℝ) by exact_mod_cast hL))
  rw [mul_left_comm, ← base_eq hL]
  exact hc.trans (revenue_le hw)

theorem score_le (hL : 1 < L) (hz : 9/100 ≤ z) : score z L ≤ normalized z L := by
  refine div_le_div_of_nonneg_right ?_ (H_pos hL).le
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show primeInputs L ⊆ range L from filter_subset ..) ?_)
  · refine sum_le_sum fun p hp => ?_
    unfold sieveSetIndicator
    split
    · rename_i he
      have hs := primeSet_covers (N:=L) (m:=L-p) fun q hq =>
        he q (primeSet_mono hL.le hz hq)
      have ht : survivedAt L (L-p) z := by
        intro q hq hb
        obtain ⟨_,hpr,h2,hn⟩ := mem_filter.mp hq
        exact he q (primeSet_mem.mpr ⟨hpr,hpr.odd_of_ne_two (by omega),hn,hb.le⟩)
      simp [flag, hp, hs, ht]
    unfold flag
    split_ifs <;> norm_num
  · intro p _ hp
    simp [flag, hp]

theorem finish (hz : 9/100 ≤ z)
    (hf : ∀ᶠ L : ℕ in atTop, Even L → C ≤ score z L) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → C - ε ≤ normalized z N := by
  intro ε he
  refine eventually_atTop.mp ?_
  filter_upwards [hf, eventually_gt_atTop 1] with L h hL hE
  exact (sub_le_self C he.le).trans ((h hE).trans (score_le hL hz))

end Wang2.Count
