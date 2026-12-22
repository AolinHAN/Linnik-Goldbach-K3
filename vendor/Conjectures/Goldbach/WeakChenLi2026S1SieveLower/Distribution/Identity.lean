import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part006
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part010
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part012

section

/-!
Level .565 variants of the moving-residue estimates from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.
Unchanged data and estimates use the original declarations.
-/
open private Goldbach.Dyadic2k.HighModulus.r3_group_rough_lower from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part006


/- HighModulus.FiniteReduction from Part005. -/

section
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
def highModuli565 (k : ℕ) : Finset ℕ :=
  let H : ℕ := 2 ^ k
  oddInterval ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊ ⌊(H : ℝ) ^ (565/1000 : ℝ)⌋₊

def FactorPair565 (J k : ℕ) (x : ℝ) (α β : ℕ → ℝ) : Prop :=
  let H : ℕ := 2 ^ k
  (∀ n : ℕ, |α n| ≤ (n.divisors.card : ℝ) ^ J ∧ |β n| ≤ (n.divisors.card : ℝ) ^ J) ∧
  (∀ n : ℕ, (⌊(H : ℝ) ^ x⌋₊ < n → α n = 0) ∧
    (⌊(H : ℝ) ^ (565/1000 - x : ℝ)⌋₊ < n → β n = 0))

end
end Goldbach.Dyadic2k.HighModulus
end


/- InternalCutoff from Part005. -/

section
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open Finset
noncomputable def highModuliAbove565 (α : ℝ) (k : ℕ) : Finset ℕ :=
  let H : ℕ := 2 ^ k
  oddInterval ⌊(H : ℝ) ^ α⌋₊ ⌊(H : ℝ) ^ (565/1000 : ℝ)⌋₊

end
end Goldbach.Dyadic2k.HighModulus
end


/- HBRectangles from Part006. -/

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
def hbD565 (k : ℕ) := ⌊((2^k : ℕ) : ℝ) ^ (565/1000 : ℝ)⌋₊

theorem hb_modulus_ranges565 (k : ℕ) :
    1 ≤ hbT k ∧ hbT k ≤ hbD565 k ∧ highModuliAbove565 (49999/100000) k ⊆ highModuli565 k := by
  have hH : (1 : ℝ) ≤ ((2^k : ℕ) : ℝ) := by
    exact_mod_cast (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2))
  refine ⟨Nat.le_floor (by simp only [Nat.cast_one]; exact Real.one_le_rpow hH (by norm_num)),
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH (by norm_num)),?_⟩
  have hlow := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH
    (show (499/1000:ℝ) ≤ 49999/100000 by norm_num))
  intro r hr
  obtain ⟨hr,ho⟩ := mem_filter.mp hr
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hr
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlow.trans_lt h₁,h₂⟩,ho⟩

def hbCost565 (J k : ℕ) (C : ℝ) :=
  (1+(k:ℝ))^J * ((4+2*Real.log (productCutoffModulus (hbT k) 2 (hbD565 k))) * C)

end
end Goldbach.Dyadic2k.HighModulus
end


/- R3TypeDefs from Part006. -/

section
open ArithmeticFunction
open scoped ArithmeticFunction.zeta
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
def r3Cut565 (H : ℕ) : ℕ := ⌊(H : ℝ) ^ (566/1000 : ℝ)⌋₊

def r3Short565 (H : ℕ) (A : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ r3Cut565 H then A n else 0, by simp⟩

def r3Long565 (H : ℕ) (A : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ r3Cut565 H then 0 else A n, by simp⟩

theorem r3Short_add_long565 (H : ℕ) (A : ArithmeticFunction ℝ) :
    r3Short565 H A + r3Long565 H A = A := by
  ext n
  rw [ArithmeticFunction.add_apply]
  change (if n ≤ r3Cut565 H then A n else 0) + (if n ≤ r3Cut565 H then 0 else A n) = A n
  by_cases h : n ≤ r3Cut565 H <;> simp [h]

end
end Goldbach.Dyadic2k.HighModulus
end


/- R3Wall from Part006. -/

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
def r3Walls565 (H W : ℕ) : Finset ℕ :=
  r3Wall H W (r3Cut565 H) ∪ r3Wall H W (Nat.sqrt H)

theorem r3_walls_card565 (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ((r3Walls565 H (P+2)).card:ℝ) ≤ (H:ℝ)/(Real.log H)^P := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually (abl_eventually_logPower_mul_le_rpow
    (P+2) (C := 2) (by norm_num) (η := 1/2) (by norm_num)), hL.eventually_ge_atTop 6,
    ht.eventually_gt_atTop 1] with H hH h6 hH'
  change 6 ≤ Real.log H at h6
  change 2*(Real.log H)^(P+2) ≤ (H:ℝ)^(1/2:ℝ) at hH
  have h1 : 1 ≤ Real.log H := by linarith
  have h0 := zero_lt_one.trans_le h1
  have hρ : r3Rho H (P+2) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have hC (C : ℕ) (hc : (H:ℝ)^(1/2:ℝ) < C + 1) : 1 ≤ r3Rho H (P+2) * C := by
    unfold r3Rho
    rw [inv_mul_eq_div, one_le_div (by positivity)]
    linarith [one_le_pow₀ h1 (n := P+2)]
  have hc₁ := hC (r3Cut565 H) (lt_of_le_of_lt
    (Real.rpow_le_rpow_of_exponent_le hH'.le (show (1/2:ℝ) ≤ 566/1000 by norm_num))
    (Nat.lt_floor_add_one _))
  have hc₂ := hC (Nat.sqrt H) (by
    rw [← Real.sqrt_eq_rpow]
    exact Real.real_sqrt_lt_nat_sqrt_succ)
  have hu : ((r3Walls565 H (P+2)).card:ℝ) ≤
      ((r3Wall H (P+2) (r3Cut565 H)).card:ℝ) + (r3Wall H (P+2) (Nat.sqrt H)).card := by
    unfold r3Walls565
    exact_mod_cast card_union_le _ _
  refine (hu.trans (add_le_add (r3_wall_card_finite _ _ _ hρ hc₁)
    (r3_wall_card_finite _ _ _ hρ hc₂))).trans ?_
  unfold r3Rho
  rw [pow_add]
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) H)
    (show 0 ≤ (Real.log H)^2 - 32 by nlinarith)]

end
end Goldbach.Dyadic2k.HighModulus
end


/- HBSelection from Part006. -/

section
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open Finset
variable {ι : Type*} [DecidableEq ι]
theorem hbTwo_long_inner565 {s t : Finset ι} {a : ι → ℝ}
    (hc : s.card ≤ 4) (ht : t ⊆ s)
    (ha : ∀ i ∈ s, a i ≤ 566/1000)
    (hlo : 999 / 1000 ≤ ∑ i ∈ s, a i)
    (hmin : 333 / 1000 ≤ ∑ i ∈ t, a i) :
    ∃ i ∈ t, 144/1000 ≤ a i := by
  by_contra! h
  have h₀ : 0 < t.card := by
    by_contra! hh
    have : t = ∅ := card_eq_zero.mp (by omega)
    rw [this, sum_empty] at hmin
    norm_num at hmin
  have ht' : (∑ i ∈ t, a i) < (t.card : ℝ) * (144/1000) := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_lt_sum_of_nonempty (card_pos.mp h₀) h)
  have hs : (∑ i ∈ s \ t, a i) ≤ ((s \ t).card : ℝ) * (566/1000) := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := s \ t) (g := fun _ => (566/1000 : ℝ))
        (fun i hi => ha i (mem_sdiff.mp hi).1))
  have hc' : ((s \ t).card : ℝ) + (t.card : ℝ) ≤ 4 := by
    exact_mod_cast (show (s \ t).card + t.card ≤ 4 by rw [card_sdiff_add_card_eq_card ht]; exact hc)
  have ht₃ : 3 ≤ t.card := by
    by_contra! hh
    have ht₂ : (t.card : ℝ) ≤ 2 := by exact_mod_cast (show t.card ≤ 2 by omega)
    linarith only [ht₂, ht', hmin]
  have ht₃' : (3 : ℝ) ≤ t.card := by exact_mod_cast ht₃
  linarith only [ht', hs, hc', ht₃', hlo, sum_sdiff ht (f := a)]

theorem hbSplit_admissible565 {ν : ℝ} (hν : 3321 / 10000 ≤ ν) (hu : ν ≤ 1 / 2) :
    332 / 1000 ≤ hbSplit ν ∧ hbSplit ν ≤ 565/1000 ∧
    hbSplit ν + 1 / 100000 ≤ ν ∧ 49999 / 100000 - hbSplit ν ≥ 115 / 1000000 := by
  unfold hbSplit
  split <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

end
end Goldbach.Dyadic2k.HighModulus
end


/- R3Group from Part006. -/

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {ι : Type*} [DecidableEq ι]
theorem r3_select565 {s : Finset ι} {a : ι → ℝ}
    (hc : s.card ≤ 4) (ha : ∀ i ∈ s, a i ≤ 566/1000)
    (hl : 99999/100000 ≤ ∑ i ∈ s, a i) :
    ∃ t ⊆ s, (∑ i ∈ s, a i)/3 ≤ (∑ i ∈ t, a i) ∧
      (∑ i ∈ t, a i) ≤ (∑ i ∈ s \ t, a i) ∧ ∃ j ∈ t, 144/1000 ≤ a j := by
  let L := (∑ i ∈ s, a i)/3
  have hm (t : Finset ι) (ht : t ⊆ s) (h : L ≤ ∑ i ∈ t, a i) :
      ∃ j ∈ t, 144/1000 ≤ a j :=
    hbTwo_long_inner565 hc ht ha (by linarith) (by unfold L at h; linarith)
  rcases exists_balanced_blocks_or_long_slot s a (L := L) (by unfold L; linarith)
      (by unfold L; linarith) with ⟨t,ht,h,_⟩ | ⟨i,hi,h⟩
  · obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
    rcases le_total (∑ i ∈ t, a i) (∑ i ∈ s \ t, a i) with h'|h'
    · exact ⟨t,ht,h₁,h',hm t ht h₁⟩
    · exact ⟨s \ t,sdiff_subset,h₂,by rwa [Finset.sdiff_sdiff_eq_self ht],hm _ sdiff_subset h₂⟩
  · unfold L at h
    linarith [ha i hi]

theorem r3_group_finite565 {H : ℝ} (hH : 1 < H) (P : ℕ)
    (hp : 2*(Real.log H)^P ≤ H^(6/1000000:ℝ))
    {s : Finset ι} {S T : ι → ℝ} (hc : s.card ≤ 4)
    (hS : ∀ i ∈ s, 1 ≤ S i ∧ S i ≤ H^(1/1000000:ℝ))
    (hT : ∀ i ∈ s, 1 ≤ T i ∧ T i ≤ H^(566/1000:ℝ))
    (hl : H/(Real.log H)^P ≤ 2*(∏ i ∈ s, S i*T i))
    (hu : (∏ i ∈ s, S i*T i) ≤ H) :
    ∃ t ⊆ s, H^(33333/100000:ℝ) ≤ r3N₀ t T ∧ r3N₀ t T ≤ r3M₀ s t S T ∧
      r3N₀ t T ≤ H^(1/2:ℝ) ∧ ∃ j ∈ t, H^(144/1000:ℝ) ≤ T j := by
  have hH₀ := zero_lt_one.trans hH
  have hL := Real.log_pos hH
  let a := fun i => Real.log (T i) / Real.log H
  have ht (i : ι) (hi : i ∈ s) := zero_lt_one.trans_le (hT i hi).1
  have hpos (u : Finset ι) (hu : u ⊆ s) : 0 < ∏ i ∈ u, T i :=
    prod_pos (fun i hi => ht i (hu hi))
  have he (u : Finset ι) (hu : u ⊆ s) :
      (∑ i ∈ u, a i) = Real.log (∏ i ∈ u, T i) / Real.log H := by
    rw [Real.log_prod (fun i hi => (ht i (hu hi)).ne'),sum_div]
  have ha (i : ι) (hi : i ∈ s) : a i ≤ 566/1000 := by
    apply (div_le_iff₀ hL).mpr
    rw [← Real.log_rpow hH₀]
    exact Real.log_le_log (ht i hi) (hT _ hi).2
  have hr : 99999/100000 ≤ ∑ i ∈ s, a i := by
    rw [he _ Subset.rfl,le_div_iff₀ hL,← Real.log_rpow hH₀]
    exact Real.log_le_log (by positivity)
      (Goldbach.Dyadic2k.HighModulus.r3_group_rough_lower hH P hp hc hS (fun i hi => (hT i hi).1) hl)
  obtain ⟨t,hts,hlo,hbalance,j,hj,hj'⟩ := r3_select565 hc ha hr
  have hn : H^(33333/100000:ℝ) ≤ r3N₀ t T := by
    have h : 33333/100000 ≤ ∑ i ∈ t, a i := by linarith
    rw [he _ hts,le_div_iff₀ hL,← Real.log_rpow hH₀] at h
    exact (Real.log_le_log_iff (by positivity) (hpos _ hts)).mp h
  have hm : r3N₀ t T ≤ r3M₀ s t S T := by
    rw [he _ hts,he _ sdiff_subset,div_le_div_iff_of_pos_right hL] at hbalance
    have hb := (Real.log_le_log_iff (hpos _ hts) (hpos _ sdiff_subset)).mp hbalance
    exact hb.trans (le_mul_of_one_le_left (hpos _ sdiff_subset).le
      (one_le_prod₀ (fun i hi => (hS _ hi).1)))
  have hn' : r3N₀ t T ≤ H^(1/2:ℝ) := by
    rw [r3N₀, ← Real.sqrt_eq_rpow, Real.le_sqrt (hpos _ hts).le hH₀.le, pow_two]
    exact (mul_le_mul_of_nonneg_right hm (hpos _ hts).le).trans
      ((r3_group_product hts S T).trans_le hu)
  refine ⟨t,hts,hn,hm,hn',j,hj,?_⟩
  unfold a at hj'
  rw [le_div_iff₀ hL, ← Real.log_rpow hH₀] at hj'
  exact (Real.log_le_log_iff (by positivity) (ht _ (hts hj))).mp hj'

theorem r3_group565 (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (s : Finset ι) (S T : ι → ℝ), s.card ≤ 4 →
    (∀ i ∈ s, 1 ≤ S i ∧ S i ≤ (H:ℝ)^(1/1000000:ℝ)) →
    (∀ i ∈ s, 1 ≤ T i ∧ T i ≤ (H:ℝ)^(566/1000:ℝ)) →
    (H:ℝ)/(Real.log H)^P ≤ 2*(∏ i ∈ s, S i*T i) → (∏ i ∈ s, S i*T i) ≤ (H:ℝ) →
    ∃ t ⊆ s, (H:ℝ)^(33333/100000:ℝ) ≤ r3N₀ t T ∧ r3N₀ t T ≤ r3M₀ s t S T ∧
      r3N₀ t T ≤ (H:ℝ)^(1/2:ℝ) ∧ ∃ j ∈ t, (H:ℝ)^(144/1000:ℝ) ≤ T j := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_gt_atTop 1, ht.eventually
      (abl_eventually_logPower_mul_le_rpow P (C := 2) (by norm_num)
        (η := 6/1000000) (by norm_num))] with H hH hp s S T
  exact r3_group_finite565 hH P hp

end
end Goldbach.Dyadic2k.HighModulus
end


/- R3GroupRound from Part006. -/

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r3_grid_large_fiber565 (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ i : ℕ, (H:ℝ)^(144/1000:ℝ) ≤ r3Base H (P+2) i →
      let B := r3Left (r3Base H (P+2) i)
      let Y := r3Right H (P+2) i
      r3Fiber H (P+2) i = Ioc B Y ∧ (H:ℝ)^(1/8:ℝ) ≤ B ∧
        Y ≤ 2*B ∧ Y ≤ H := by
  filter_upwards [r3_grid_ratio P, eventually_gt_atTop 1, r3_rounded_exp
    (β := 1/8) (α := 144/1000) (by norm_num) (by norm_num)] with H hr hH he i hi
  have hb := he _ hi
  refine ⟨r3_fiber_Ioc hH _ _,hb.lower,?_,min_le_left _ _⟩
  let Y := r3Right H (P+2) i
  have hu : (Y:ℝ) < r3Base H (P+2) (i+1) :=
    lt_of_le_of_lt (by exact_mod_cast (show Y ≤ r3Left (r3Base H (P+2) (i+1))
      from min_le_right _ _)) (r3_left_lt (zero_lt_one.trans_le (r3_base_ge _ _ _)))
  have heq : r3Base H (P+2) (i+1) = (1+r3Rho H (P+2))^1 * r3Base H (P+2) i := by
    rw [pow_one]
    exact pow_succ' _ _
  have hp := zero_le_one.trans (r3_base_ge H (P+2) i)
  have ht : (Y:ℝ) ≤ 2*(r3Left (r3Base H (P+2) i):ℝ) := by
    rw [heq] at hu
    exact (hu.le.trans (mul_le_mul_of_nonneg_right (hr 1 (by decide)) hp)).trans
      (by linarith [hb.upper])
  exact_mod_cast ht

end
end Goldbach.Dyadic2k.HighModulus
end

end

section

/-!
Level .565 variants of the moving-residue estimates from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.
Unchanged data and estimates use the original declarations.
-/
open private Goldbach.Dyadic2k.HighModulus.r3_cells_mul from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part009


/- R3Clean from Part008. -/

section
open ArithmeticFunction Finset Filter
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
def r3L565 (H : ℕ) := r3Short565 H log

def r3Z565 (H : ℕ) := r3Short565 H (ζ : ArithmeticFunction ℝ)

def r3Pair565 (H : ℕ) := r3L565 H * r3M H

def r3Quad565 (H : ℕ) := r3Pair565 H * (r3Z565 H * r3M H)

def r3PairClean565 (H : ℕ) := r3Clean H (r3L565 H) * r3Clean H (r3M H)

def r3QuadClean565 (H : ℕ) := r3PairClean565 H * (r3Clean H (r3Z565 H) * r3Clean H (r3M H))

theorem r3_pair_near565 {H : ℕ} (hh : 0 < H) :
    r3Near H (Real.log H) 1 (r3Pair565 H) (r3PairClean565 H) := by
  have h₀ := Real.log_nonneg (show (1:ℝ) ≤ H by exact_mod_cast hh)
  have h : r3Near H (Real.log H) 0 (r3L565 H) (r3Clean H (r3L565 H)) := by
    apply r3_clean_near h₀
    intro n hn
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hn
    change |if n ≤ r3Cut565 H then Real.log n else 0| ≤ Real.log H
    split
    · rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp))]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hu)
    · rwa [abs_zero]
  simpa only [mul_one,r3Pair565,r3PairClean565] using h.mul (r3_m_near H)

theorem r3_quad_near565 {H : ℕ} (hh : 0 < H) :
    r3Near H (Real.log H) 3 (r3Quad565 H) (r3QuadClean565 H) := by
  have h : r3Near H 1 0 (r3Z565 H) (r3Clean H (r3Z565 H)) := by
    apply r3_clean_near zero_le_one
    intro n hn
    have hn' := (mem_Ioc.mp hn).1.ne'
    by_cases hn₀ : n ≤ r3Cut565 H <;> simp [r3Z565,r3Short565,hn₀,hn']
  simpa only [mul_one,r3Quad565,r3QuadClean565] using (r3_pair_near565 hh).mul (h.mul (r3_m_near H))

end
end Goldbach.Dyadic2k.HighModulus
end


/- R3TypeAbel from Part008. -/

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r3_long_increasing565 (H : ℕ) {A : ArithmeticFunction ℝ} (ha : R3Increasing A) :
    Monotone (r3Long565 H A) := by
  intro m n h
  change (if m ≤ r3Cut565 H then 0 else A m) ≤ (if n ≤ r3Cut565 H then 0 else A n)
  have hn := ha.1 (Nat.zero_le n)
  simp only [ArithmeticFunction.map_zero] at hn
  split <;> split
  · exact le_rfl
  · exact hn
  · omega
  · exact ha.1 h

theorem r3_long_interval565 {H r : ℕ} (hH : Even H) (hr : Odd r) (hc : H.Coprime r)
    (hpos : 0 < H) {u : ℕ} (hu : 0 < u)
    {A : ArithmeticFunction ℝ} (ha : R3Increasing A) :
    |∑ x ∈ Ioc 0 H, r3Long565 H A x * hbMask H r (u*x)| ≤ 4 * (1 + Real.log H) := by
  let B := (H-1) / u
  have hB : B ≤ H := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hm : Monotone (r3Long565 H A) := r3_long_increasing565 H ha
  have hl : r3Long565 H A B ≤ 1 + Real.log H := by
    refine (hm hB).trans ?_
    change (if H ≤ r3Cut565 H then 0 else A H) ≤ _
    split
    · linarith [Real.log_natCast_nonneg H]
    · exact ha.2 H
  have he : (∑ x ∈ Ioc 0 H, r3Long565 H A x * hbMask H r (u*x)) =
      (∑ x ∈ range (B+1), r3Long565 H A x * r3OddKernel H r (u*x)) := by
    have hs : Ioc 0 B ⊆ Ioc 0 H := Ioc_subset_Ioc_right hB
    have ht : Ioc 0 B ⊆ range (B+1) := fun x hx =>
      mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hx).2)
    have hxB (x : ℕ) : x ≤ B ↔ u*x < H := by
      unfold B
      rw [Nat.le_div_iff_mul_le hu, Nat.mul_comm]
      omega
    rw [← sum_subset hs, ← sum_subset ht]
    · apply sum_congr rfl
      intro x hx
      simp [hbMask, (hxB x).1 (mem_Ioc.mp hx).2, r3OddKernel]
    · intro x hx hx'
      have h0 : x = 0 := by
        simp only [mem_Ioc, mem_range] at hx hx'
        omega
      simp [h0]
    · intro x hx hx'
      have h : ¬ u*x < H := fun h => hx' (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1,(hxB x).2 h⟩)
      simp [hbMask,h]
  rw [he]
  exact (r3_abel_bound _ (fun x => r3OddKernel H r (u*x)) hm ArithmeticFunction.map_zero
    (fun N => r3_odd_kernel_prefix hH hr hc N u) B).trans
      (mul_le_mul_of_nonneg_left hl (by norm_num))

end
end Goldbach.Dyadic2k.HighModulus
end


/- R3TypeCofactor from Part009. -/

section
open Finset ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
def r3Complement565 (H : ℕ) := ⌊(H:ℝ)^(434/1000 : ℝ)⌋₊

theorem r3_long_vanish565 {H u : ℕ} (hH : 0 < H) (hu : r3Complement565 H < u)
    (r x : ℕ) (A : ArithmeticFunction ℝ) : r3Long565 H A x * hbMask H r (u*x) = 0 := by
  change (if x ≤ r3Cut565 H then 0 else A x) * _ = 0
  split
  · exact zero_mul _
  next h =>
    have h₁ : (H:ℝ)^(434/1000 : ℝ) < u := Nat.lt_of_floor_lt hu
    have h₂ : (H:ℝ)^(566/1000 : ℝ) < x := Nat.lt_of_floor_lt (lt_of_not_ge h)
    have ht := (mul_le_mul_of_nonneg_right h₁.le (Real.rpow_nonneg (Nat.cast_nonneg H) _)).trans_lt
      (mul_lt_mul_of_pos_left h₂ (lt_trans (by positivity) h₁))
    rw [← Real.rpow_add (by positivity), show (434/1000 + 566/1000:ℝ) = 1 by norm_num,
      Real.rpow_one] at ht
    have hx : H < u*x := by exact_mod_cast ht
    simp [hbMask, not_lt.mpr hx.le]

theorem r3_typeI_pointwise565 {H r : ℕ} (hH : Even H) (hr : Odd r)
    (hc : H.Coprime r) (hpos : 0 < H)
    {A B : ArithmeticFunction ℝ} (ha : R3Increasing A) (hb : R3Cofactor H B 2) :
    |hbCentered H r (B * r3Long565 H A)| ≤
      4 * (H:ℝ)^(434/1000 : ℝ) * (1+Real.log H)^5 := by
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hpos
  have hE : r3Complement565 H ≤ H := by
    have h := Nat.floor_mono (Real.rpow_le_self_of_one_le hH' (show (434/1000:ℝ) ≤ 1 by norm_num))
    simpa [r3Complement565] using h
  have hs : Ioc 0 (r3Complement565 H) ⊆ Ioc 0 H := Ioc_subset_Ioc_right hE
  rw [hb_masked_pair, ← sum_subset hs]
  · have hL := Real.log_natCast_nonneg H
    have ht (u : ℕ) (hu : u ∈ Ioc 0 (r3Complement565 H)) :
        |∑ x ∈ Ioc 0 H, B u * r3Long565 H A x * hbMask H r (u*x)| ≤
          (u.divisors.card : ℝ)^2 * (4 * (1 + Real.log H)^2) := by
      obtain ⟨hu,hu'⟩ := mem_Ioc.mp hu
      simp only [mul_assoc, ← mul_sum]
      rw [abs_mul]
      refine (mul_le_mul (hb _ hu (hu'.trans hE))
        (r3_long_interval565 hH hr hc hpos hu ha) (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ht).trans ?_)
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right
      (r3_divisor_moment hpos 2 (ρ := 434/1000) (by norm_num) (by norm_num))
      (by positivity)).trans_eq ?_
    norm_num
    ring
  · intro u hu hu'
    have h : r3Complement565 H < u :=
      lt_of_not_ge fun h => hu' (mem_Ioc.mpr ⟨(mem_Ioc.mp hu).1, h⟩)
    refine sum_eq_zero fun x _ => ?_
    rw [mul_assoc, r3_long_vanish565 hpos h, mul_zero]

end
end Goldbach.Dyadic2k.HighModulus
end


/- R3TypeSaving from Part009. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
def R3Pointwise565 (k : ℕ) (F : ℕ → ℝ) : Prop :=
  let H : ℕ := 2^k
  ∀ r : ℕ, Odd r → |F r| ≤ 4 * (H:ℝ)^(434/1000 : ℝ) * (1 + Real.log H)^5

theorem r3_typeI_mass565 (J k : ℕ) {F : ℕ → ℝ} (hf : R3Pointwise565 k F)
    (S : Finset ℕ) (hs : S ⊆ oddInterval 0 (hbD565 k)) (c : ℕ → ℝ)
    (hc : ∀ r ∈ S, |c r| ≤ (J+1:ℝ) * (r.divisors.card : ℝ)^J) :
    (∑ r ∈ S, |c r| * |F r|) ≤ r3TypeBound J ((2^k : ℕ) : ℝ) := by
  let H : ℕ := 2^k
  let C := 4 * (H:ℝ)^(434/1000 : ℝ) * (1 + Real.log H)^5
  have hH : 0 < H := by unfold H; positivity
  have hL := Real.log_natCast_nonneg H
  have hC : 0 ≤ C := by unfold C; positivity
  have ht (r : ℕ) (hr : r ∈ S) :
      |c r| * |F r| ≤ (r.divisors.card : ℝ)^J * ((J+1:ℝ)*C) := by
    refine (mul_le_mul (hc r hr) (hf r (mem_filter.mp (hs hr)).2)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    change (J+1:ℝ)*_ * C = _
    ring
  refine (sum_le_sum ht).trans ?_
  rw [← sum_mul]
  have hs' : S ⊆ Ioc 0 (hbD565 k) := hs.trans (filter_subset _ _)
  have hm := (sum_le_sum_of_subset_of_nonneg hs'
    (f := fun n => (n.divisors.card : ℝ)^J) (fun _ _ _ => by positivity)).trans
      (r3_divisor_moment hH J (ρ := 565/1000) (by norm_num) (by norm_num))
  refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq ?_
  change _ = r3TypeBound J (H:ℝ)
  unfold r3TypeBound C
  rw [show (999/1000 : ℝ) = 565/1000 + 434/1000 by norm_num,
    Real.rpow_add (by positivity), pow_add]
  ring

theorem r3_typeI_power565 (J k : ℕ) {F : ℕ → ℝ} (hf : R3Pointwise565 k F)
    (S : Finset ℕ) (hs : S ⊆ oddInterval 0 (hbD565 k)) (c : ℕ → ℝ)
    (hc : ∀ r ∈ S, |c r| ≤ (J+1:ℝ) * (r.divisors.card : ℝ)^J) :
    |weightedError S c F| ≤ r3TypeBound J ((2^k : ℕ) : ℝ) := by
  unfold weightedError
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  exact r3_typeI_mass565 J k hf S hs c hc

theorem r3_typeI_log_saving565 (J A : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ F : ℕ → ℝ, R3Pointwise565 k F →
      ∀ S : Finset ℕ, S ⊆ oddInterval 0 (hbD565 k) → ∀ c : ℕ → ℝ,
      (∀ r ∈ S, |c r| ≤ (J+1:ℝ) * (r.divisors.card : ℝ)^J) →
      |weightedError S c F| ≤ ε * (((2^k : ℕ):ℝ) / (Real.log ((2^k : ℕ):ℝ))^A) := by
  have ht : Tendsto (fun k : ℕ => ((2^k : ℕ):ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  filter_upwards [ht.eventually (r3_power_to_log ((2^J-1)+5) A (C := 4*(J+1:ℝ))
    (by positivity) he)] with k hk F hf S hs c hc
  exact (r3_typeI_power565 J k hf S hs c hc).trans hk

end
end Goldbach.Dyadic2k.HighModulus
end


/- R3Transfer from Part009. -/

section
open ArithmeticFunction Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r3_moduli_le565 (k : ℕ) :
    highModuliAbove565 (49999/100000) k ⊆ Ioc 0 (2^k) := by
  have h₀ : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast (one_le_pow₀ (by decide : (1:ℕ) ≤ 2))
  have hd : hbD565 k ≤ 2^k := by
    simpa only [hbD565,Real.rpow_one,Nat.floor_natCast] using Nat.floor_mono
      (Real.rpow_le_rpow_of_exponent_le h₀ (show (565/1000:ℝ) ≤ 1 by norm_num))
  intro r hr
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hr).1
  exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt h₁,h₂.trans hd⟩

end
end Goldbach.Dyadic2k.HighModulus
end


/- R3Tiles from Part009. -/

section
open ArithmeticFunction Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {α β : Type}
structure R3Cover565 (H W b d : ℕ) (M : ℝ) (A : ArithmeticFunction ℝ) (x : R3Tiles α) : Prop where
  pos : 0 ≤ M
  mass : ∀ n ∈ Ico 1 H, ∑ i ∈ x.cells, |x.wt i n| ≤ M*(n.divisors.card:ℝ)^b
  agree : ∀ n ∈ Ico 1 H, n ∉ r3Walls565 H W → ∑ i ∈ x.cells, x.wt i n = A n
  band : ∀ i ∈ x.cells, ∀ n : ℕ, x.wt i n ≠ 0 → 1 ≤ x.base i ∧ x.base i ≤ n ∧
    (n:ℝ) ≤ (1+r3Rho H W)^d * x.base i

theorem r3_not_walls_dvd565 {H W n a : ℕ} (hn : n ∈ Ico 1 H)
    (hd : a ∣ n) (h : n ∉ r3Walls565 H W) : a ∉ r3Walls565 H W := by
  have hh (C : ℕ) (ha : a ∈ r3Wall H W C) : n ∈ r3Wall H W C := by
    obtain ⟨_,d,h₁,h₂⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hn,d,Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_divisors h₁).trans hd, by have := mem_Ico.mp hn; omega⟩,h₂⟩
  intro ha
  exact h (mem_union.mpr ((mem_union.mp ha).imp (hh _) (hh _)))

theorem R3Cover565.join {H W i j a b : ℕ} {M N : ℝ} {A B : ArithmeticFunction ℝ}
    {x : R3Tiles α} {y : R3Tiles β}
    (hx : R3Cover565 H W i a M A x) (hy : R3Cover565 H W j b N B y) :
    R3Cover565 H W (i+j+1) (a+b) (M*N) (A*B) (x.join y) := by
  have hm := hx.pos
  have hk := hy.pos
  have hρ : 0 ≤ r3Rho H W := by
    have := Real.log_natCast_nonneg H
    unfold r3Rho; positivity
  refine ⟨mul_nonneg hm hk, ?_, ?_, ?_⟩
  · intro n hn
    simp only [R3Tiles.join,ArithmeticFunction.mul_apply]
    apply (sum_le_sum fun p _ => abs_sum_le_sum_abs _ _).trans
    rw [Goldbach.Dyadic2k.HighModulus.r3_cells_mul x y n (fun a => |a|) abs_mul]
    calc
      _ ≤ ∑ _ ∈ n.divisorsAntidiagonal, M*(n.divisors.card:ℝ)^i * (N*(n.divisors.card:ℝ)^j) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨h₁,h₂,h₃,h₄⟩ := r3_tile_factors hn hp
        have ht (u k : ℕ) (hu : u ∣ n) : (u.divisors.card:ℝ)^k ≤ (n.divisors.card:ℝ)^k := by
          apply pow_le_pow_left₀ (by positivity)
          exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (by have := mem_Ico.mp hn; omega : n ≠ 0) hu)
        exact mul_le_mul ((hx.mass _ h₃).trans (mul_le_mul_of_nonneg_left (ht _ i h₁) hm))
          ((hy.mass _ h₄).trans (mul_le_mul_of_nonneg_left (ht _ j h₂) hk))
          (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = _ := by
        rw [Nat.sum_divisorsAntidiagonal (fun _ _ => M*(n.divisors.card:ℝ)^i * (N*(n.divisors.card:ℝ)^j)),
          sum_const,nsmul_eq_mul,pow_succ,pow_add]
        ring
  · intro n hn hn'
    simp only [R3Tiles.join,ArithmeticFunction.mul_apply]
    refine (Goldbach.Dyadic2k.HighModulus.r3_cells_mul x y n id (fun _ _ => rfl)).trans ?_
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨h₁,h₂,h₃,h₄⟩ := r3_tile_factors hn hp
    exact congrArg₂ (· * ·) (hx.agree _ h₃ (r3_not_walls_dvd565 hn h₁ hn'))
      (hy.agree _ h₄ (r3_not_walls_dvd565 hn h₂ hn'))
  · intro p hp n hn
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    simp only [R3Tiles.join, ArithmeticFunction.mul_apply] at hn
    obtain ⟨t,ht,hw⟩ := exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨ha,hb,hc⟩ := hx.band _ hp₁ _ (left_ne_zero_of_mul hw)
    obtain ⟨hd,he,hf⟩ := hy.band _ hp₂ _ (right_ne_zero_of_mul hw)
    have ha₀ := zero_lt_one.trans_le ha
    have hd₀ := zero_lt_one.trans_le hd
    simp only [R3Tiles.join, ← (Nat.mem_divisorsAntidiagonal.mp ht).1,Nat.cast_mul]
    refine ⟨one_le_mul_of_one_le_of_one_le ha hd,
      mul_le_mul hb he (by positivity) (by positivity),?_⟩
    exact (mul_le_mul hc hf (by positivity) (by positivity)).trans_eq (by rw [pow_add]; ring)

end
end Goldbach.Dyadic2k.HighModulus
end


/- R3Keep from Part009. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {α : Type}
theorem r3_individual_mass565 {H W b d : ℕ} {x : R3Tiles α} {B : ArithmeticFunction ℝ}
    (hc : R3Cover565 H W b d (Real.log H) B x) {i : α} (hi : i ∈ x.cells)
    {n : ℕ} (hn : n ∈ Ico 1 H) :
    |x.wt i n| ≤ Real.log H * (n.divisors.card:ℝ)^b :=
  (single_le_sum (f := fun j => |x.wt j n|) (fun _ _ => abs_nonneg _) hi).trans (hc.mass n hn)

end
end Goldbach.Dyadic2k.HighModulus
end


/- R3Covered from Part009. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r3_slot_cover565 {H W C : ℕ} (hH : 1 < H)
    (hc : C = r3Cut565 H ∨ C = Nat.sqrt H) {A : ArithmeticFunction ℝ} {M : ℝ}
    (hm : r3Near H M 0 A (r3Clean H A)) (ha : ∀ n : ℕ, C < n → A n = 0) :
    R3Cover565 H W 0 2 M (r3Clean H A) (r3Slot H W C A) := by
  let x := r3Slot H W C A
  have hw (n : ℕ) (hn : n ≤ H) (p : ℕ × ℕ) :
      x.wt p n = if p = r3Key H W n then r3Clean H A n else 0 := by
    simp [x,r3Slot,hn,eq_comm]
  refine ⟨hm.1,?_,?_,?_⟩
  · intro n hn
    obtain ⟨h₀,h₁⟩ := mem_Ico.mp hn
    have ht := (hm.2 n (mem_Ioc.mpr ⟨h₀,h₁.le⟩)).2.1
    change (∑ p ∈ x.cells, |x.wt p n|) ≤ _
    simp only [hw n h₁.le,apply_ite abs,abs_zero,sum_ite_eq']
    split
    · exact ht
    · exact (abs_nonneg _).trans ht
  · intro n hn hv
    obtain ⟨h₀,h₁⟩ := mem_Ico.mp hn
    obtain ⟨hk,_,hl,_⟩ := r3_key_bound hH W (mem_Ioc.mpr ⟨h₀,h₁.le⟩)
    change (∑ p ∈ x.cells, x.wt p n) = _
    simp only [hw n h₁.le,sum_ite_eq']
    split
    · rfl
    next h =>
      by_cases hu : C < n
      · simp [r3Clean,ha n hu]
      have hh : (C:ℝ) < (1+r3Rho H W)^2 * r3Size H W (r3Key H W n) :=
        lt_of_not_ge (fun h' => h (mem_filter.mpr ⟨hk,h'⟩))
      have hρ := r3_rho_nonneg H W
      have hv' : n ∈ r3Wall H W C := by
        refine mem_filter.mpr ⟨hn,n,Nat.mem_divisors_self n (by omega),?_,by omega⟩
        rw [div_lt_iff₀ (by positivity),mul_comm]
        exact hh.trans_le (mul_le_mul_of_nonneg_left hl (by positivity))
      apply False.elim
      apply hv
      rcases hc with rfl|rfl
      · exact mem_union_left _ hv'
      · exact mem_union_right _ hv'
  · intro p _ n hne
    have hn : 0 < n := Nat.pos_of_ne_zero (by intro he; simp [he] at hne)
    have hkey : n ≤ H ∧ r3Key H W n = p := by
      by_contra h
      simp [r3Slot,h] at hne
    rw [← hkey.2]
    exact (r3_key_bound hH W (mem_Ioc.mpr ⟨hn,hkey.1⟩)).2

def r3LogTiles565 (H W : ℕ) := r3Slot H W (r3Cut565 H) (r3L565 H)

def r3OneTiles565 (H W : ℕ) := r3Slot H W (r3Cut565 H) (r3Z565 H)

def r3TwoTiles565 (H W : ℕ) := (r3LogTiles565 H W).join (r3MobTiles H W)

def r3FourTiles565 (H W : ℕ) := (r3TwoTiles565 H W).join ((r3OneTiles565 H W).join (r3MobTiles H W))

theorem r3_mob_cover565 {H : ℕ} (hh : 1 < H) (W : ℕ) :
    R3Cover565 H W 0 2 1 (r3Clean H (r3M H)) (r3MobTiles H W) :=
  r3_slot_cover565 hh (.inr rfl) (r3_m_near H) (fun n hn => by simp [r3M,truncatedMoebius,hn.not_ge])

theorem r3_two_cover565 {H : ℕ} (hh : 1 < H) (W : ℕ) :
    R3Cover565 H W 1 4 (Real.log H) (r3PairClean565 H) (r3TwoTiles565 H W) := by
  have h₀ := Real.log_natCast_nonneg H
  have h : r3Near H (Real.log H) 0 (r3L565 H) (r3Clean H (r3L565 H)) := by
    apply r3_clean_near h₀
    intro n hn
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hn
    change |if n ≤ r3Cut565 H then Real.log n else 0| ≤ Real.log H
    split
    · rw [abs_of_nonneg (Real.log_natCast_nonneg n)]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hu)
    · rwa [abs_zero]
  have hl := r3_slot_cover565 (W := W) hh (.inl rfl) h
    (fun n hn => by simp [r3L565,r3Short565,hn.not_ge])
  have ht := hl.join (r3_mob_cover565 hh W)
  rw [mul_one] at ht
  exact ht

theorem r3_four_cover565 {H : ℕ} (hh : 1 < H) (W : ℕ) :
    R3Cover565 H W 3 8 (Real.log H) (r3QuadClean565 H) (r3FourTiles565 H W) := by
  have h : r3Near H 1 0 (r3Z565 H) (r3Clean H (r3Z565 H)) := by
    apply r3_clean_near zero_le_one
    intro n hn
    have hn' := (mem_Ioc.mp hn).1.ne'
    by_cases hn₀ : n ≤ r3Cut565 H <;> simp [r3Z565,r3Short565,hn₀,hn']
  have hz := r3_slot_cover565 (W := W) hh (.inl rfl) h
    (fun n hn => by simp [r3Z565,r3Short565,hn.not_ge])
  have ht := (r3_two_cover565 hh W).join (hz.join (r3_mob_cover565 hh W))
  rw [mul_one,mul_one] at ht
  exact ht

theorem r3_two_card565 (H W : ℕ) : (r3TwoTiles565 H W).cells.card ≤ (r3Count H W)^4 := by
  simp only [r3TwoTiles565,R3Tiles.join,card_product]
  exact (Nat.mul_le_mul (r3_slot_card _ _ _ _) (r3_slot_card _ _ _ _)).trans_eq (by ring)

theorem r3_four_card565 (H W : ℕ) : (r3FourTiles565 H W).cells.card ≤ (r3Count H W)^8 := by
  simp only [r3FourTiles565,R3Tiles.join,card_product]
  exact (Nat.mul_le_mul (r3_two_card565 H W)
    (Nat.mul_le_mul (r3_slot_card _ _ _ _) (r3_slot_card _ _ _ _))).trans_eq (by ring)

end
end Goldbach.Dyadic2k.HighModulus
end


/- R3Beta from Part010. -/

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r3_hbD_le565 (k : ℕ) : hbD565 k ≤ 2^k := by
  have hH : (1 : ℝ) ≤ ((2^k : ℕ) : ℝ) := by
    exact_mod_cast (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2))
  exact (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH
    (show (565/1000 : ℝ) ≤ 1 by norm_num))).trans_eq (by rw [Real.rpow_one, Nat.floor_natCast])

end
end Goldbach.Dyadic2k.HighModulus
end


/- R3BetaBudget from Part010. -/

section
open Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r3_beta_budget_explicit565 (J B : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
                       let L := Real.log (H : ℝ)
                       L^B * (hbCost565 J k ((H : ℝ)/L^(B+J+3)) +
                         (1+(k:ℝ))^J * ((H : ℝ)/L^(B+J+3))) ≤ ε * scale k := by
  let d := 1 + (Real.log 2)⁻¹
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < d := by unfold d; positivity
  have ht : Tendsto (fun k : ℕ => ((2^k : ℕ):ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually_gt_atTop 1, hlog.eventually_ge_atTop 1,
    hlog.eventually_ge_atTop (61*d^J/ε)] with k hk hL hsize
  let H : ℕ := 2^k
  let L := Real.log (H : ℝ)
  change 1 ≤ L at hL
  change 61*d^J/ε ≤ L at hsize
  have hl := zero_lt_one.trans_le hL
  have hb : 1 + (k:ℝ) ≤ d * L := by
    have hll : L = (k : ℝ) * Real.log 2 := by
      simp only [L, H, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hi : (Real.log 2)⁻¹ * L = k := by rw [hll]; field_simp
    rw [show d = 1 + (Real.log 2)⁻¹ by rfl, add_mul, one_mul, hi]
    exact add_le_add_left hL _
  have hm := abl_quarter_modulusCutoff_log hk hL (hb_modulus_ranges565 k).2.1
    (Nat.cast_le.mpr (r3_hbD_le565 k))
  have hmul : 4 + 2*Real.log (productCutoffModulus (hbT k) 2 (hbD565 k)) + 1 ≤ 61 * L := by
    change 4 + 2*Real.log (productCutoffModulus (hbT k) 2 (hbD565 k)) ≤ 60 * L at hm
    linarith only [hm, hL]
  let z := (H:ℝ)/L^(B+J+3)
  change L^B * (hbCost565 J k z + (1+(k:ℝ))^J * z) ≤ ε * ((H:ℝ)/L)
  unfold hbCost565
  rw [← mul_add, ← add_one_mul]
  calc
    _ ≤ L^B * ((1+(k:ℝ))^J * (61 * L * z)) := by
      have hz : 0 ≤ z := by unfold z; positivity
      gcongr
    _ ≤ L^B * ((d*L)^J * (61 * L * z)) := by
      have hz : 0 ≤ z := by unfold z; positivity
      gcongr
    _ = (61*d^J/L) * ((H:ℝ)/L) := by
      unfold z
      rw [pow_add, pow_add, mul_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hl).mpr ((div_le_iff₀ he).mp hsize |>.trans_eq (mul_comm _ _))) (by positivity)

end
end Goldbach.Dyadic2k.HighModulus
end


/- R3GroupBand from Part010. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {ι : Type*}
variable [DecidableEq ι]
structure R3Grouping565 (H P : ℕ) (s : Finset ι) (p : ι → ℕ × ℕ) (t : Finset ι) (j : ι) : Prop where
  sub : t ⊆ s
  card : s.card ≤ 4
  member : j ∈ t
  large : (H:ℝ)^(144/1000:ℝ) ≤ r3TBase H (P+2) p j
  fiber : r3Fiber H (P+2) (p j).2 =
    Ioc (r3Left (r3TBase H (P+2) p j)) (r3Right H (P+2) (p j).2)
  bmin : (H:ℝ)^(1/8:ℝ) ≤ r3Left (r3TBase H (P+2) p j)
  ymax : r3Right H (P+2) (p j).2 ≤ 2*r3Left (r3TBase H (P+2) p j)
  ycap : r3Right H (P+2) (p j).2 ≤ H
  ratio : ∀ d : ℕ, d ≤ 8 → (1+r3Rho H (P+2))^d ≤ 3/2
  box : R3DyadicBox H P (r3N₀ t (r3TBase H (P+2) p))
    (r3M₀ s t (r3SBase H (P+2) p) (r3TBase H (P+2) p))
  inside : (1+r3Rho H (P+2))^(2*s.card) * (∏ i ∈ s, r3Size H (P+2) (p i)) < H

theorem r3_grouping565 (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (s : Finset ι) (p : ι → ℕ × ℕ), s.card ≤ 4 →
    (∀ i ∈ s, r3SBase H (P+2) p i ≤ r3Y H ∧
      r3TBase H (P+2) p i ≤ (H:ℝ)^(566/1000:ℝ)) →
    (H:ℝ)/(Real.log H)^P ≤ 2*(∏ i ∈ s, r3Size H (P+2) (p i)) →
    (1+r3Rho H (P+2))^(2*s.card) * (∏ i ∈ s, r3Size H (P+2) (p i)) < H →
    ∃ t j, R3Grouping565 H P s p t j := by
  filter_upwards [r3_group565 (ι := ι) P, r3_dyadic_box P,r3_grid_large_fiber565 P,r3_grid_ratio P]
    with H hg hd hf hr s p hc hp hl hu
  let S := r3SBase H (P+2) p
  let T := r3TBase H (P+2) p
  have hS (i : ι) (_ : i ∈ s) : 1 ≤ S i := r3_base_ge _ _ _
  have hT (i : ι) (_ : i ∈ s) : 1 ≤ T i := r3_base_ge _ _ _
  have hh : (∏ i ∈ s, S i * T i) ≤ (H:ℝ) := by
    refine le_trans (le_mul_of_one_le_left ?_ (one_le_pow₀
      (le_add_of_nonneg_right (r3_rho_nonneg H (P+2))) (n := 2*s.card))) hu.le
    exact zero_le_one.trans (one_le_prod₀ fun i hi =>
      one_le_mul_of_one_le_of_one_le (hS i hi) (hT i hi))
  obtain ⟨t,ht,h1,h2,h3,j,hj,hj'⟩ := hg s S T hc
    (fun i hi => ⟨hS i hi,(hp i hi).1⟩) (fun i hi => ⟨hT i hi,(hp i hi).2⟩) hl hh
  obtain ⟨h4,h5,h6,h7⟩ := hf _ hj'
  exact ⟨t,j,ht,hc,hj,hj',h4,h5,h6,h7,hr,
    hd _ _ h1 h2 h3 (by rw [r3_group_product ht]; exact hl)
      (by rw [r3_group_product ht]; exact hh),hu⟩

theorem R3Grouping565.support {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
    (hg : R3Grouping565 H P s p t j) {A B : ι → ArithmeticFunction ℝ}
    (ha : ∀ i ∈ s, R3Band H (P+2) 1 (r3SBase H (P+2) p i) (A i))
    (hb : ∀ i ∈ s, R3Band H (P+2) 1 (r3TBase H (P+2) p i) (B i)) :
    let F := ∏ i ∈ t, B i
    let G := (∏ i ∈ s, A i)*(∏ i ∈ s \ t, B i)
    (∀ n, F n ≠ 0 → n ∈ Ioc (r3N H P p t) (2*r3N H P p t)) ∧
    (∀ m, G m ≠ 0 → m ∈ Ioc (r3MSize H P p s t) (2*r3MSize H P p s t)) ∧
    (∀ n m, F n ≠ 0 → G m ≠ 0 → m*n < H) := by
  have hn := r3_band_prod t (fun i hi => hb i (hg.sub hi))
  have hm := (r3_band_prod s ha).mul (r3_band_prod (s \ t)
    (fun i hi => hb i (mem_sdiff.mp hi).1))
  have hc := hg.card
  have ht := card_le_card hg.sub
  have hd : (s \ t).card ≤ s.card := card_le_card sdiff_subset
  refine ⟨fun n h => hg.box.short.band (hg.ratio t.card (by omega))
    (hn.2 _ h).1 (hn.2 _ h).2,fun m h => hg.box.long.band
      (hg.ratio (s.card+(s \ t).card) (by omega)) (hm.2 _ h).1 (hm.2 _ h).2,?_⟩
  intro n m h₁ h₂
  have hn' := (hn.2 _ h₁).2
  have hm' := (hm.2 _ h₂).2
  have hc' : s.card + (s \ t).card + t.card = 2*s.card := by
    rw [Nat.add_assoc,card_sdiff_add_card_eq_card hg.sub,two_mul]
  have hmn : (m:ℝ)*n < H := by
    refine (mul_le_mul hm' hn' (by positivity) ((Nat.cast_nonneg _).trans hm')).trans_lt ?_
    rw [mul_mul_mul_comm, ← pow_add,hc']
    have he := r3_group_product hg.sub (r3SBase H (P+2) p) (r3TBase H (P+2) p)
    unfold r3N₀ r3M₀ at he
    rw [he]
    exact hg.inside
  exact_mod_cast hmn

end
end Goldbach.Dyadic2k.HighModulus
end


/- R3SeparatedSlots from Part010. -/

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r3_one_separated565 {H W : ℕ} (hh : 1 < H)
    {p : ℕ × ℕ} (hp : p ∈ (r3OneTiles565 H W).cells) {n : ℕ} (hn : n ∈ Ioc 0 H) :
    (r3OneTiles565 H W).wt p n = r3Sep H W p r3U r3U n := by
  rw [r3_sep_eval _ _ _ _ _ hn]
  apply r3_slot_eval (C := r3Cut565 H) (A := r3Z565 H) (F := fun s t => r3U s * r3U t) hh _ hp hn
  intro m hm h
  simp [r3Z565,r3Short565,h,(mem_Ioc.mp hm).1.ne',r3U]

theorem r3_log_separated565 {H W : ℕ} (hh : 1 < H)
    {p : ℕ × ℕ} (hp : p ∈ (r3LogTiles565 H W).cells) {n : ℕ} (hn : n ∈ Ioc 0 H) :
    (r3LogTiles565 H W).wt p n =
      r3Sep H W p r3Log r3U n + r3Sep H W p r3U r3Log n := by
  rw [r3_sep_eval _ _ _ _ _ hn,r3_sep_eval _ _ _ _ _ hn]
  simp only [r3U,mul_one,one_mul,ite_add_ite,add_zero]
  apply r3_slot_eval (C := r3Cut565 H) (A := r3L565 H) (F := fun s t => r3Log s + r3Log t) hh _ hp hn
  intro m hm h
  obtain ⟨_,hs,ht,he,_⟩ := r3_factors H (mem_Ioc.mp hm).1
  have hlog := Real.log_mul (show (r3S H m:ℝ) ≠ 0 by positivity)
    (show (r3T H m:ℝ) ≠ 0 by positivity)
  rw [← Nat.cast_mul, he] at hlog
  simpa [r3L565,r3Short565,h,r3Log] using hlog

end
end Goldbach.Dyadic2k.HighModulus
end


/- R4Joint from Part010. -/

section
open Finset ArithmeticFunction Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
def r4Pairs565 (k : ℕ) :=
  (hbPairs (hbD565 k)).filter fun p => hbT k < 8*r4Triple (2^k) p.1 p.2

theorem r4_all_required565 (k : ℕ) (p : ℕ × ℕ)
    (hp : p ∈ hbPairs (hbD565 k)) (ht : hbT k < p.1*p.2) : p ∈ r4Pairs565 k := by
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨_,hs,hw,he,_⟩ := r3_factors (2^k) (mem_Ioc.mp hb).1
  have h₁ := (r4_dyad_range (mem_Ioc.mp ha).1).2.2
  have h₂ := (r4_dyad_range hs).2.2
  have h₃ := (r4_dyad_range hw).2.2
  refine mem_filter.mpr ⟨hp,ht.trans_le ?_⟩
  calc
    _ = p.1 * (r3S (2^k) p.2 * r3T (2^k) p.2) := by rw [he]
    _ ≤ 2*r4Dyad p.1 * ((2*r4Dyad (r3S (2^k) p.2))*(2*r4Dyad (r3T (2^k) p.2))) :=
      Nat.mul_le_mul h₁.le (Nat.mul_le_mul h₂.le h₃.le)
    _ = _ := by unfold r4Triple; ring

end
end Goldbach.Dyadic2k.HighModulus
end

end

section

/-!
Level .565 variants of the moving-residue estimates from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.
Unchanged data and estimates use the original declarations.
-/


/- R3GroupTiles from Part011. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r3_slot_base_bounds565 {H W C n : ℕ} (hH : 1 < H)
    (hc : C = r3Cut565 H ∨ C = Nat.sqrt H) {A : ArithmeticFunction ℝ} {p : ℕ × ℕ}
    (hp : p ∈ (r3Slot H W C A).cells) (hn : (r3Slot H W C A).wt p n ≠ 0) :
    r3Base H W p.1 ≤ r3Y H ∧ r3Base H W p.2 ≤ (H:ℝ)^(566/1000:ℝ) := by
  have hn₀ : 0 < n := Nat.pos_of_ne_zero (by intro he; simp [he] at hn)
  change (if n ≤ H ∧ r3Key H W n = p then A n * ablSmallSmoothFactorMass
    (r3Primes H : Set ℕ) (r3Y H) n else 0) ≠ 0 at hn
  rw [r3_small_mass _ hn₀] at hn
  have hkey : n ≤ H ∧ r3Key H W n = p := by
    by_contra h
    simp [h] at hn
  have hs : (r3S H n:ℝ) ≤ r3Y H := by
    by_contra h
    simp [h] at hn
  constructor
  · obtain ⟨hd,h₀,_⟩ := r3_factors H hn₀
    have hh := mem_Ioc.mpr ⟨h₀,(Nat.le_of_dvd hn₀ hd).trans hkey.1⟩
    rw [← hkey.2]
    exact (r3_grid_point hH W _ hh).2.2.1.trans hs
  · have h₁ := r3_base_ge H W p.1
    have h₂ := zero_le_one.trans (r3_base_ge H W p.2)
    have h₃ : r3Base H W p.2 ≤ r3Size H W p := le_mul_of_one_le_left h₂ h₁
    have hρ := one_le_pow₀ (le_add_of_nonneg_right (r3_rho_nonneg H W)) (n := 2)
    have hu : r3Base H W p.2 ≤ (C:ℝ) :=
      h₃.trans ((le_mul_of_one_le_left (h₂.trans h₃) hρ).trans (mem_filter.mp hp).2)
    refine hu.trans ?_
    rcases hc with rfl|rfl
    · exact Nat.floor_le (by positivity)
    · refine Real.nat_sqrt_le_real_sqrt.trans ?_
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH.le) (by norm_num)

theorem r3_two_grouping565 (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ i ∈ r3Keep H P 4 (r3TwoTiles565 H (P+2)),
      (∃ n ∈ (Ico 1 H).filter Odd, (r3TwoTiles565 H (P+2)).wt i n ≠ 0) →
      ∃ t j, R3Grouping565 H P univ (r3TwoKeys i) t j := by
  filter_upwards [eventually_gt_atTop 1,r3_grouping565 (ι := Fin 2) P] with H hH hg i hi hn
  obtain ⟨n,_,hne⟩ := hn
  obtain ⟨hi,hl,hu⟩ := mem_filter.mp hi
  obtain ⟨h₁,h₂⟩ := mem_product.mp hi
  change ((r3LogTiles565 H (P+2)).wt i.1 * (r3MobTiles H (P+2)).wt i.2) n ≠ 0 at hne
  obtain ⟨a,b,_,ha,hb⟩ := r3_mul_ne hne
  have he : (∏ k, r3Size H (P+2) (r3TwoKeys i k)) = (r3TwoTiles565 H (P+2)).base i := by
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
    rfl
  refine hg _ _ (by simp) ?_ (by rw [he]; exact hl) ?_
  · intro k _
    fin_cases k
    · exact r3_slot_base_bounds565 hH (.inl rfl) h₁ ha
    · exact r3_slot_base_bounds565 hH (.inr rfl) h₂ hb
  · rw [he,card_univ,Fintype.card_fin]
    exact hu

theorem r3_four_grouping565 (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ i ∈ r3Keep H P 8 (r3FourTiles565 H (P+2)),
      (∃ n ∈ (Ico 1 H).filter Odd, (r3FourTiles565 H (P+2)).wt i n ≠ 0) →
      ∃ t j, R3Grouping565 H P univ (r3FourKeys i) t j := by
  filter_upwards [eventually_gt_atTop 1,r3_grouping565 (ι := Fin 4) P] with H hH hg i hi hn
  obtain ⟨n,_,hne⟩ := hn
  obtain ⟨hi,hl,hu⟩ := mem_filter.mp hi
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
  obtain ⟨h₁,h₂⟩ := mem_product.mp hi₁
  obtain ⟨h₃,h₄⟩ := mem_product.mp hi₂
  let W := P+2
  change (((r3LogTiles565 H W).wt i.1.1 * (r3MobTiles H W).wt i.1.2) *
    ((r3OneTiles565 H W).wt i.2.1 * (r3MobTiles H W).wt i.2.2)) n ≠ 0 at hne
  obtain ⟨a,b,_,ha,hb⟩ := r3_mul_ne hne
  obtain ⟨x,y,_,hx,hy⟩ := r3_mul_ne ha
  obtain ⟨z,w,_,hz,hw⟩ := r3_mul_ne hb
  have he : (∏ k, r3Size H (P+2) (r3FourKeys i k)) = (r3FourTiles565 H (P+2)).base i := by
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
    rw [← mul_assoc]
    rfl
  refine hg _ _ (by simp) ?_ (by rw [he]; exact hl) ?_
  · intro k _
    fin_cases k
    · exact r3_slot_base_bounds565 hH (.inl rfl) h₁ hx
    · exact r3_slot_base_bounds565 hH (.inr rfl) h₂ hy
    · exact r3_slot_base_bounds565 hH (.inl rfl) h₃ hz
    · exact r3_slot_base_bounds565 hH (.inr rfl) h₄ hw
  · rw [he,card_univ,Fintype.card_fin]
    exact hu

variable {ι : Type*} [DecidableEq ι]
theorem R3Grouping565.realized {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
    (hg : R3Grouping565 H P s p t j) (hH : 1 < H) (f g : ι → ℕ → ℝ) :
    let F := r3ShortSide H (P+2) p t g
    let G := r3LongSide H (P+2) p s t f g
    (∀ n, F n ≠ 0 → n ∈ Ioc (r3N H P p t) (2*r3N H P p t)) ∧
    (∀ m, G m ≠ 0 → m ∈ Ioc (r3MSize H P p s t) (2*r3MSize H P p s t)) ∧
    (∀ n m, F n ≠ 0 → G m ≠ 0 → m*n < H) :=
  hg.support (A := fun i => r3Smooth H (P+2) (p i).1 (f i))
    (B := fun i => r3Rough H (P+2) (p i).2 (g i))
    (fun i _ => r3_smooth_band hH _ _ _) (fun i _ => r3_rough_band hH _ _ _)

end
end Goldbach.Dyadic2k.HighModulus
end


/- R4Slots from Part011. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r4_two_sep565 {H W : ℕ} (hH : 1 < H)
    {i : (ℕ × ℕ) × (ℕ × ℕ)} (hi : i ∈ (r3TwoTiles565 H W).cells) :
    R4Eq H ((r3TwoTiles565 H W).wt i)
      (r4Terms H W (r3TwoKeys i) (r4w₂ r3Log) (r4w₂ r3U) +
       r4Terms H W (r3TwoKeys i) (r4w₂ r3U) (r4w₂ r3Log)) := by
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
  have hl : R4Eq H ((r3LogTiles565 H W).wt i.1)
      (r3Sep H W i.1 r3Log r3U + r3Sep H W i.1 r3U r3Log) :=
    fun _ hn => r3_log_separated565 hH hi₁ hn
  have hm : R4Eq H ((r3MobTiles H W).wt i.2) (r3Sep H W i.2 r3Mu r3Mu) :=
    fun _ hn => r3_mob_separated hH hi₂ hn
  have h := hl.mul hm
  rw [add_mul] at h
  simp only [r4Terms,Fin.prod_univ_two]
  exact h

theorem r4_four_sep565 {H W : ℕ} (hH : 1 < H)
    {i : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))} (hi : i ∈ (r3FourTiles565 H W).cells) :
    R4Eq H ((r3FourTiles565 H W).wt i)
      (r4Terms H W (r3FourKeys i) (r4w₄ r3Log) (r4w₄ r3U) +
       r4Terms H W (r3FourKeys i) (r4w₄ r3U) (r4w₄ r3Log)) := by
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
  obtain ⟨hi₃,hi₄⟩ := mem_product.mp hi₂
  have hz : R4Eq H ((r3OneTiles565 H W).wt i.2.1) (r3Sep H W i.2.1 r3U r3U) :=
    fun _ hn => r3_one_separated565 hH hi₃ hn
  have hm : R4Eq H ((r3MobTiles H W).wt i.2.2) (r3Sep H W i.2.2 r3Mu r3Mu) :=
    fun _ hn => r3_mob_separated hH hi₄ hn
  have h := (r4_two_sep565 hH hi₁).mul (hz.mul hm)
  rw [add_mul] at h
  simp only [r4Terms,Fin.prod_univ_two] at h
  simp only [r4Terms,Fin.prod_univ_four,mul_assoc]
  simp only [mul_assoc] at h
  exact h

end
end Goldbach.Dyadic2k.HighModulus
end


/- R4Dyads from Part011. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
def r4Slice565 (k : ℕ) (t : ℕ × ℕ × ℕ) := (r4Pairs565 k).filter fun p => r4Tag (2^k) p = t

def r4Sum565 (k : ℕ) (t : ℕ × ℕ × ℕ) (piece α β : ℕ → ℝ) (u v : ℕ → ℂ) :=
  hbTest (r4Slice565 k t) (r3S (2^k)) (r3T (2^k)) piece α (r3SmallBeta (2^k) β) u v

theorem r4_tag_range565 (k : ℕ) (p : ℕ × ℕ) (hp : p ∈ r4Pairs565 k) :
    r4Tag (2^k) p ∈ r4Tags k := by
  have h₀ : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast (one_le_pow₀ (by decide : (1:ℕ) ≤ 2))
  have hd : hbD565 k ≤ 2^k := by
    simpa only [hbD565,Real.rpow_one,Nat.floor_natCast] using Nat.floor_mono
      (Real.rpow_le_rpow_of_exponent_le h₀ (show (565/1000:ℝ) ≤ 1 by norm_num))
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
  obtain ⟨ht,hb⟩ := mem_Ioc.mp hb
  have hm (x : ℕ) (hx : x ≤ hbD565 k) :
      r4Dyad x ∈ (range (k+1)).image (fun i => (2:ℕ)^i) := by
    have hu := Nat.log_mono_right (b := 2) (hx.trans hd)
    rw [Nat.log_pow (by decide)] at hu
    exact mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hu),rfl⟩
  have hf := (r3_factors (2^k) ht).1
  exact mem_product.mpr ⟨hm _ (mem_Ioc.mp ha).2,mem_product.mpr
    ⟨hm _ ((Nat.le_of_dvd ht hf).trans hb),hm _ ((Nat.le_of_dvd ht (Nat.div_dvd_of_dvd hf)).trans hb)⟩⟩

theorem r4_split565 (k : ℕ) (piece α β : ℕ → ℝ) (u v : ℕ → ℂ) :
    hbTest (r4Pairs565 k) (r3S (2^k)) (r3T (2^k)) piece α (r3SmallBeta (2^k) β) u v =
      ∑ t ∈ r4Tags k, r4Sum565 k t piece α β u v := by
  unfold hbTest
  exact (sum_fiberwise_of_maps_to (r4_tag_range565 k) _).symm

structure R4Scale565 (H : ℕ) (x : ℝ) (Q D R : ℕ) : Prop where
  qpos : 0 < Q
  dpos : 0 < D
  rpos : 0 < R
  qmax : (Q:ℝ) ≤ (H:ℝ)^x
  dmax : (D:ℝ) ≤ r3Y H
  rmax : (R:ℝ) ≤ (H:ℝ)^(565/1000-x)
  lower : (H:ℝ)^(49999/100000:ℝ) < 8*(Q:ℝ)*D*R

theorem r4_scale_of_ne565 {k J : ℕ} {x : ℝ} {α β piece : ℕ → ℝ} {u v : ℕ → ℂ}
    {Q D R : ℕ} (h : FactorPair565 J k x α β) (hn : r4Sum565 k (Q,D,R) piece α β u v ≠ 0) :
    R4Scale565 (2^k) x Q D R := by
  unfold r4Sum565 hbTest at hn
  obtain ⟨p,hsl,hw⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hp,htag⟩ := mem_filter.mp hsl
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hq := (mem_Ioc.mp ha).1
  have hh := (mem_Ioc.mp hb).1
  have hx : α p.1 ≠ 0 := by intro he; simp [he] at hw
  have hy : β p.2 ≠ 0 := by intro he; simp [r3SmallBeta,he] at hw
  have hs : (r3S (2^k) p.2:ℝ) ≤ r3Y (2^k) := by
    by_contra h
    simp [r3SmallBeta,r3_small_mass (2^k) hh,h] at hw
  obtain ⟨hd,hs₀,ht,_,_⟩ := r3_factors (2^k) hh
  obtain ⟨h₁,h₂,_⟩ := r4_dyad_range hq
  obtain ⟨h₃,h₄,_⟩ := r4_dyad_range hs₀
  obtain ⟨h₅,h₆,_⟩ := r4_dyad_range ht
  simp only [r4Tag,Prod.mk.injEq] at htag
  obtain ⟨rfl,rfl,rfl⟩ := htag
  have hk : ((2^k:ℕ):ℝ)^(49999/100000:ℝ) < ((8*r4Triple (2^k) p.1 p.2 : ℕ) : ℝ) := Nat.lt_of_floor_lt (mem_filter.mp hp).2
  have h₀ : 0 < ((2^k:ℕ):ℝ) := by positivity
  refine ⟨h₁,h₃,h₅,?_,(Nat.cast_le.mpr h₄).trans hs,?_,?_⟩
  · exact (Nat.cast_le.mpr (h₂.trans (le_of_not_gt (mt (h.2 _).1 hx)))).trans (Nat.floor_le (by positivity))
  · exact (Nat.cast_le.mpr ((h₆.trans (Nat.le_of_dvd hh (Nat.div_dvd_of_dvd hd))).trans
      (le_of_not_gt (mt (h.2 _).2 hy)))).trans (Nat.floor_le (by positivity))
  · exact hk.trans_eq (by simp only [r4Triple,Nat.cast_mul,Nat.cast_ofNat]; ring)

end
end Goldbach.Dyadic2k.HighModulus
end


/- R4Triples from Part011. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r4_product_le565 {J k : ℕ} {x : ℝ} {α β : ℕ → ℝ}
    (h : FactorPair565 J k x α β) {q b : ℕ} (ha : α q ≠ 0) (hb : β b ≠ 0) :
    q*b ≤ hbD565 k := by
  have h₁ : (q:ℝ) ≤ ((2^k:ℕ):ℝ)^x :=
    (Nat.cast_le.mpr (le_of_not_gt (mt (h.2 _).1 ha))).trans (Nat.floor_le (by positivity))
  have h₂ : (b:ℝ) ≤ ((2^k:ℕ):ℝ)^(565/1000-x) :=
    (Nat.cast_le.mpr (le_of_not_gt (mt (h.2 _).2 hb))).trans (Nat.floor_le (by positivity))
  unfold hbD565
  apply Nat.le_floor
  rw [Nat.cast_mul]
  apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq
  rw [← Real.rpow_add (by positivity),add_sub_cancel]

theorem r4_lift_mem565 {k Q D R : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ r4Slice565 k (Q,D,R)) (hy : (r3S (2^k) p.2:ℝ) ≤ r3Y (2^k)) :
    r4Lift (2^k) p ∈ r4Moduli (2^k) Q D R := by
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  have ho := (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).2).2
  obtain ⟨hq,hb⟩ := Nat.odd_mul.mp ho
  obtain ⟨_,_,_,hf,hs,ht⟩ := r3_factors (2^k) (hb.pos)
  have ho' := Nat.odd_mul.mp (show Odd (r3S (2^k) p.2*r3T (2^k) p.2) by rwa [hf])
  simp only [r4Tag,Prod.mk.injEq] at he
  exact mem_product.mpr ⟨r4_mem_band hq he.1,mem_product.mpr
    ⟨mem_filter.mpr ⟨r4_mem_band ho'.1 he.2.1,hy,hs⟩,
     mem_filter.mpr ⟨r4_mem_band ho'.2 he.2.2,ht⟩⟩⟩

theorem r4_down_mem565 {k Q D R : ℕ} {x : ℝ} (h : R4Scale565 (2^k) x Q D R)
    {w : ℕ × ℕ × ℕ} (hw : w ∈ r4Moduli (2^k) Q D R)
    (hd : w.1*(w.2.1*w.2.2) ≤ hbD565 k) :
    r4Down w ∈ r4Slice565 k (Q,D,R) ∧
      (r3S (2^k) (r4Down w).2:ℝ) ≤ r3Y (2^k) ∧ r4Lift (2^k) (r4Down w) = w := by
  rcases w with ⟨q,d,r⟩
  obtain ⟨hq,hm⟩ := mem_product.mp hw
  obtain ⟨hd',hr⟩ := mem_product.mp hm
  obtain ⟨hd',hy,hs⟩ := mem_filter.mp hd'
  obtain ⟨hr,ht⟩ := mem_filter.mp hr
  obtain ⟨_,hq₁,hq₂⟩ := mem_filter.mp hq
  obtain ⟨_,hd₁,hd₂⟩ := mem_filter.mp hd'
  obtain ⟨_,hr₁,hr₂⟩ := mem_filter.mp hr
  obtain ⟨h₁,h₂⟩ := r3_factor_unique hs ht
  have hq₀ := hq₁.pos
  have hb := Nat.odd_mul.mpr ⟨hd₁,hr₁⟩
  have hb₀ := hb.pos
  change q*(d*r) ≤ hbD565 k at hd
  have hm : (q,d*r) ∈ hbPairs (hbD565 k) := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hq₀,(Nat.le_mul_of_pos_right _ hb₀).trans hd⟩,
    mem_Ioc.mpr ⟨hb₀,(Nat.le_mul_of_pos_left _ hq₀).trans hd⟩⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hq₀ hb₀,hd⟩,Nat.odd_mul.mpr ⟨hq₁,hb⟩⟩⟩
  have hl : hbT k < 8*(Q*D*R) := by
    apply Nat.floor_lt (by positivity) |>.mpr
    exact h.lower.trans_eq (by simp only [Nat.cast_mul,Nat.cast_ofNat]; ring)
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hm,?_⟩,?_⟩,?_,?_⟩
  · simpa only [r4Down,r4Triple,h₁,h₂,hq₂,hd₂,hr₂] using hl
  · simp only [r4Tag,r4Down,h₁,h₂,hq₂,hd₂,hr₂]
  · simpa only [r4Down,h₁] using hy
  · simp only [r4Lift,r4Down,h₁,h₂]

end
end Goldbach.Dyadic2k.HighModulus
end


/- R4Modulus from Part011. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r4_form_eq565 {k J : ℕ} {x : ℝ} {α β : ℕ → ℝ} {Q D R : ℕ}
    (hf : FactorPair565 J k x α β) (h : R4Scale565 (2^k) x Q D R)
    (piece : ℕ → ℝ) (u v : ℕ → ℂ) :
    r4Sum565 k (Q,D,R) piece α β u v =
      r4Form (2^k) Q D R (r4Γ α u) (r4Λ β v) piece := by
  let H : ℕ := 2^k
  let I := r4Slice565 k (Q,D,R)
  let S := I.filter fun p => (r3S H p.2:ℝ) ≤ r3Y H
  let T := (r4Moduli H Q D R).filter fun w => w.1*(w.2.1*w.2.2) ≤ hbD565 k
  let F := r4Row H piece α β u v
  let G := r4Row3 piece α β u v
  have ha : r4Sum565 k (Q,D,R) piece α β u v = ∑ p ∈ S, F p := by
    change (∑ p ∈ I, F p) = _
    symm
    refine sum_subset (filter_subset _ _) fun p hp hn => ?_
    have hh := (mem_Ioc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp
      (mem_filter.mp hp).1).1).1).2).1
    have hs : ¬ (r3S H p.2:ℝ) ≤ r3Y H := fun hx => hn (mem_filter.mpr ⟨hp,hx⟩)
    simp [F,r4Row,r3SmallBeta,r3_small_mass H hh,hs]
  have hb : (∑ w ∈ T, G w) = r4Form H Q D R (r4Γ α u) (r4Λ β v) piece := by
    have hw : (∑ w ∈ r4Moduli H Q D R, G w) =
        r4Form H Q D R (r4Γ α u) (r4Λ β v) piece := by
      simp only [r4Moduli,sum_product,G,r4Row3,r4Form]
    rw [← hw]
    refine sum_subset (filter_subset _ _) fun w hw hn => ?_
    by_cases hx : α w.1 = 0
    · simp [G,r4Row3,r4Γ,hx]
    have hy : β (w.2.1*w.2.2) = 0 := by
      by_contra hne
      exact hn (mem_filter.mpr ⟨hw,r4_product_le565 hf hx hne⟩)
    simp [G,r4Row3,r4Λ,hy]
  have hp (p : ℕ × ℕ) (hp : p ∈ S) : 0 < p.2 ∧ p.1*p.2 ≤ hbD565 k := by
    have hm : p ∈ hbPairs (hbD565 k) :=
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    exact ⟨(mem_Ioc.mp (mem_product.mp (mem_filter.mp hm).1).2).1,
      (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hm).2).1).2⟩
  have hw (w : ℕ × ℕ × ℕ) (hw : w ∈ T) :=
    r4_down_mem565 h (mem_filter.mp hw).1 (mem_filter.mp hw).2
  refine ha.trans (Eq.trans ?_ hb)
  refine sum_bij' (fun p _ => r4Lift H p) (fun w _ => r4Down w) ?_ ?_ ?_ ?_ ?_
  · intro p h'
    obtain ⟨hh,hd⟩ := hp p h'
    exact mem_filter.mpr ⟨r4_lift_mem565 (mem_filter.mp h').1 (mem_filter.mp h').2,
      by simpa only [r4Lift,(r3_factors H hh).2.2.2.1] using hd⟩
  · intro w h'
    exact mem_filter.mpr ⟨(hw w h').1,(hw w h').2.1⟩
  · intro p h'
    simp only [r4Down,r4Lift,(r3_factors H (hp p h').1).2.2.2.1]
  · exact fun w h' => (hw w h').2.2
  · intro p h'
    have hh := (hp p h').1
    have hs : (r3S H p.2:ℝ) ≤ r3Y H := (mem_filter.mp h').2
    simp only [F,G,r4Row,r4Row3,r4Lift,r4Γ,r4Λ,r3SmallBeta,r3_small_mass H hh,
      if_pos hs,(r3_factors H hh).2.2.2.1,mul_one,Complex.ofReal_mul]
    ring

theorem r4_coefficients565 {k J D R : ℕ} {x : ℝ} {α β : ℕ → ℝ} {u v : ℕ → ℂ}
    (hf : FactorPair565 J k x α β) (hu : ∀ n, ‖u n‖ ≤ 1) (hv : ∀ n, ‖v n‖ ≤ 1) :
    (∀ q d : ℕ, ‖r4Γ α u q d‖ ≤ (q.divisors.card:ℝ)^J) ∧
    (∀ d ∈ r4Ds (2^k) D, ∀ r ∈ r4Rs (2^k) R, ‖r4Λ β v d r‖ ≤
      (d.divisors.card:ℝ)^J * (r.divisors.card:ℝ)^J) := by
  constructor
  · intro q d
    rw [r4Γ,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu _)).trans (hf.1 q).1
  · intro d hd r hr
    have hs := (mem_filter.mp hd).2.2
    have ht := (mem_filter.mp hr).2
    obtain ⟨ha,hb⟩ := r3_factor_unique hs ht
    have hc := r3_factor_coprime (2^k) (Nat.mul_pos
      (mem_filter.mp (mem_filter.mp hd).1).2.1.pos (mem_filter.mp (mem_filter.mp hr).1).2.1.pos)
    rw [ha,hb] at hc
    rw [r4Λ,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hv _)).trans
      ((hf.1 (d*r)).2.trans_eq (by rw [hc.card_divisors_mul,Nat.cast_mul,mul_pow]))

end
end Goldbach.Dyadic2k.HighModulus
end


/- R4ShortMass from Part011. -/

section
open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {ι : Type*} [DecidableEq ι]
variable {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
theorem R3Grouping565.outer_support (hg : R3Grouping565 H P s p t j) (hH : 1 < H)
    (f : ι → ℕ → ℝ) (n : ℕ) (hn : r3ShortSide H (P+2) p (t.erase j) f n ≠ 0) :
    n ∈ Ioc 0 (2*r3N H P p t) := by
  have hu := card_le_card ((erase_subset j t).trans hg.sub)
  have hc := hg.card
  have hr := hg.ratio (t.erase j).card (by omega)
  have hp := r3_base_ge H (P+2) (p j).2
  have ha := r3_band_prod (x := r3TBase H (P+2) p)
    (A := fun i => r3Rough H (P+2) (p i).2 (f i)) (t.erase j)
    (fun i _ => r3_rough_band hH _ _ _)
  have hm : r3N₀ (t.erase j) (r3TBase H (P+2) p) ≤ r3N₀ t (r3TBase H (P+2) p) := by
    unfold r3N₀
    exact (le_mul_of_one_le_right (zero_le_one.trans ha.1) hp).trans_eq
      (prod_erase_mul _ _ hg.member)
  have h₁ := (ha.2 n hn).1
  have h₂ := (ha.2 n hn).2
  have h₃ : (n:ℝ) ≤ 2*(r3N H P p t:ℝ) := by
    refine (h₂.trans (mul_le_mul hr hm (zero_le_one.trans ha.1) (by norm_num))).trans ?_
    unfold r3N
    linarith [hg.box.short.upper]
  exact mem_Ioc.mpr ⟨by exact_mod_cast zero_lt_one.trans_le (ha.1.trans h₁),
    by exact_mod_cast h₃⟩

theorem R3Grouping565.outer_mass (hg : R3Grouping565 H P s p t j) (hH : 1 < H)
    (hL : 1 ≤ Real.log H) (X : ℕ)
    {f : ι → ℕ → ℝ} (hf : ∀ i ∈ t, R4Kind (f i)) :
    (r3Right H (P+2) (p j).2:ℝ) *
      (∑ n ∈ Ioc 0 X, |r3ShortSide H (P+2) p (t.erase j) f n|) ≤
        4*(r3N H P p t:ℝ)*(Real.log H)^4 := by
  let T := r3TBase H (P+2) p
  let D := r3N₀ (t.erase j) T
  have hD : 0 ≤ D := zero_le_one.trans (one_le_prod₀ fun i _ => r3_base_ge H (P+2) (p i).2)
  have hT := zero_lt_one.trans_le (show 1 ≤ T j from r3_base_ge _ _ _)
  have hL₀ := zero_le_one.trans hL
  have hu := card_le_card ((erase_subset j t).trans hg.sub)
  have hc := hg.card
  have hr := hg.ratio (t.erase j).card (by omega)
  have hY : (r3Right H (P+2) (p j).2:ℝ) ≤ 2*T j :=
    le_trans (by exact_mod_cast hg.ymax)
      (mul_le_mul_of_nonneg_left (r3_left_lt hT).le (by norm_num))
  have hm := r4_short_l1 (P := P) hH hL X p (t.erase j)
    (fun i hi => hf i (mem_of_mem_erase hi))
  have hm' : (∑ n ∈ Ioc 0 X, |r3ShortSide H (P+2) p (t.erase j) f n|) ≤
      3/2 * D * (Real.log H)^4 :=
    hm.trans (mul_le_mul (mul_le_mul_of_nonneg_right hr hD) (pow_le_pow_right₀ hL (by omega))
      (by positivity) (by positivity))
  have he : D*T j = r3N₀ t T := prod_erase_mul _ _ hg.member
  refine (mul_le_mul hY hm' (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = 3*(D*T j)*(Real.log H)^4 := by ring
    _ ≤ _ := by
      rw [he]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold r3N
      exact (mul_le_mul_of_nonneg_left hg.box.short.upper (by norm_num : (0:ℝ) ≤ 3)).trans_eq
        (by ring)

end
end Goldbach.Dyadic2k.HighModulus
end


/- R4ShortBox from Part011. -/

section
open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {ι : Type*} [DecidableEq ι]
variable {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
theorem R3Grouping565.short_exact (hg : R3Grouping565 H P s p t j) (hH : 1 < H)
    (f : ι → ℕ → ℝ) :
    (fun n => (r3ShortSide H (P+2) p t f n : ℂ)) =
    ablBoxWeight (Ioc 0 (2*r3N H P p t))
      (Ioc (r3Left (r3TBase H (P+2) p j)) (r3Right H (P+2) (p j).2))
      (fun x => (r3ShortSide H (P+2) p (t.erase j) f x : ℂ))
      (r4RoughCoefficient H (f j)) := by
  let A := r3ShortSide H (P+2) p (t.erase j) f
  let B := r3Rough H (P+2) (p j).2 (f j)
  have he : r3ShortSide H (P+2) p t f = A*B := (prod_erase_mul _ _ hg.member).symm
  rw [he,← hg.fiber]
  refine r4_convolution_box (fun _ h => (mem_Ioc.mp h).1)
    (fun _ h => (mem_Ioc.mp (mem_filter.mp h).1).1) (hg.outer_support hH f) ?_ ?_
  · intro y hy
    change y ∈ r3Fiber H (P+2) (p j).2
    by_contra h
    simp [B,r3Rough_eval,h] at hy
  · intro y hy
    change y ∈ r3Fiber H (P+2) (p j).2 at hy
    simp only [B,r3Rough_eval,ite_eq_left hy,r4RoughCoefficient]

theorem R3Grouping565.short_box (hg : R3Grouping565 H P s p t j) (hH : 1 < H)
    (hL : 1 ≤ Real.log H) {f : ι → ℕ → ℝ} (hf : ∀ i ∈ t, R4Kind (f i)) :
    ∃ (I : Finset ℕ) (B Y : ℕ) (F g : ℕ → ℂ),
      (fun n => (r3ShortSide H (P+2) p t f n:ℂ)) = ablBoxWeight I (Ioc B Y) F g ∧
      (∀ x ∈ I, 0 < x) ∧ (H:ℝ)^(1/8:ℝ) ≤ B ∧ Y ≤ 2*B ∧ Y ≤ H ∧
      (g = ablRoughMobiusCoefficient H ∨ g = ablRoughPlainCoefficient H ∨
        g = ablRoughLogCoefficient H) ∧
      (Y:ℝ)*(∑ x ∈ I, ‖F x‖) ≤ 4*(r3N H P p t:ℝ)*(Real.log H)^4 := by
  refine ⟨_,_,_,_,_,hg.short_exact hH f,fun _ hx => (mem_Ioc.mp hx).1,hg.bmin,hg.ymax,
    hg.ycap,(hf j hg.member).rough H,?_⟩
  simp only [Complex.norm_real,Real.norm_eq_abs]
  exact hg.outer_mass hH hL _ hf

end
end Goldbach.Dyadic2k.HighModulus
end


/- R4ShortSW from Part011. -/

section
open Finset Filter
open scoped Classical
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
universe v
theorem r4_short_sw565 (hgrh : DirichletGRH) (u G J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (ι : Type v) [DecidableEq ι] (P : ℕ)
      (s t : Finset ι) (p : ι → ℕ × ℕ) (j : ι), R3Grouping565 H P s p t j →
      ∀ f : ι → ℕ → ℝ, (∀ i ∈ t, R4Kind (f i)) →
      R4ShortAt H (r3N H P p t) u G J (fun n => (r3ShortSide H (P+2) p t f n:ℂ)) := by
  obtain ⟨C,hC,h⟩ := grh_abl_groupedRoughMasked_interval_uniform hgrh
    (η := 1/8) (by norm_num) u (G+1) (J+5)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually h, hlog.eventually_ge_atTop (4*C),
    hlog.eventually_ge_atTop 1, eventually_gt_atTop 1] with H h hc hl hH
  intro ι _ P s t p j hg f hf q _ χ hχ hq b A X hb hb'
  change 4*C ≤ Real.log H at hc
  change 1 ≤ Real.log H at hl
  have hL := zero_lt_one.trans_le hl
  have hH' : 1 ≤ (H:ℝ) := by exact_mod_cast hH.le
  obtain ⟨I,B,Y,F,g,he,hi,hB,_,hY,hg',hm⟩ := hg.short_box hH hl hf
  have hb'' := hb'.trans (pow_le_pow_right₀ hH' (Nat.le_succ G))
  have hY' : (Y:ℝ) ≤ (H:ℝ)^(G+1) := le_trans
    (by exact_mod_cast hY) (le_self_pow₀ hH' (by omega))
  rw [he]
  refine (h q χ hχ hq b A X B Y hb hb'' hB hY' I F g hi hg').trans ?_
  rw [div_mul_eq_mul_div,mul_assoc]
  let N := r3N H P p t
  calc
    _ ≤ C * (4*(N:ℝ)*(Real.log H)^4)/(Real.log H)^(J+5) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hC.le) (by positivity)
    _ = (4*C)*(N:ℝ)*(Real.log H)^4 / (Real.log H)^(J+5) := by ring
    _ ≤ Real.log H * N * (Real.log H)^4 / (Real.log H)^(J+5) := by gcongr
    _ = (N:ℝ)/(Real.log H)^J := by
      rw [pow_add]
      field_simp

end
end Goldbach.Dyadic2k.HighModulus
end


/- R4ShortWeights from Part011. -/

section
open Filter Finset ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {ι : Type*} {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
variable [DecidableEq ι]
theorem R3Grouping565.short_weight (hg : R3Grouping565 H P s p t j) (hL : 1 ≤ Real.log H)
    {g : ι → ℕ → ℝ} (h : ∀ i ∈ t, R4Kind (g i)) :
    R4Envelope H 4 (r3ShortSide H (P+2) p t g) :=
  (r4_short_envelope hL _ _ _ h).mono hL ((card_le_card hg.sub).trans hg.card)

theorem R3Grouping565.long_weight (hg : R3Grouping565 H P s p t j) (hL : 1 ≤ Real.log H)
    {f g : ι → ℕ → ℝ} (hf : ∀ i ∈ s, R4Kind (f i)) (h : ∀ i ∈ s, R4Kind (g i)) :
    R4Envelope H 7 (r3LongSide H (P+2) p s t f g) := by
  have he := r4_short_envelope hL (P+2) p (s \ t) (fun i hi => h i (mem_sdiff.mp hi).1)
  have ht := r4_prod_envelope (A := fun i => r3Smooth H (P+2) (p i).1 (f i)) s he
    (fun i hi => r4_smooth_weight hL _ _ (hf i hi))
  have hc := hg.card
  have hc' := card_sdiff_add_card_eq_card hg.sub
  have ht' : 0 < t.card := card_pos.mpr ⟨j,hg.member⟩
  exact ht.mono hL (by omega)

end
end Goldbach.Dyadic2k.HighModulus
end


/- R4ShortRect from Part011. -/

section
open Filter Finset ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {ι : Type*} [DecidableEq ι] {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
theorem R3Grouping565.ranges (hg : R3Grouping565 H P s p t j) :
    2 * r3MSize H P p s t ≤ H ∧ 2 * r3N H P p t ≤ H := by
  have hm : 4 ≤ r3MSize H P p s t := hg.box.long.size
  have hn : 4 ≤ r3N H P p t := hg.box.short.size
  have hp : r3MSize H P p s t * r3N H P p t ≤ H := hg.box.product
  exact ⟨(Nat.mul_le_mul_right _ (show 2 ≤ r3N H P p t by omega)).trans
    ((Nat.mul_comm _ _).trans_le hp), (Nat.mul_le_mul_right _
      (show 2 ≤ r3MSize H P p s t by omega)).trans hp⟩

theorem R3Grouping565.rect (hg : R3Grouping565 H P s p t j) (hH : 1 < H)
    (h₂ : 2 ∈ r3Primes H) (f g : ι → ℕ → ℝ) (h : ℕ) :
    hbCentered H h (r3LongSide H (P+2) p s t f g * r3ShortSide H (P+2) p t g) =
    r4Rect H (r3MSize H P p s t) (r3N H P p t)
      (r3LongSide H (P+2) p s t f g) (r3ShortSide H (P+2) p t g) h := by
  obtain ⟨ha,hb,hp⟩ := hg.realized hH f g
  exact r4_rect_eq hg.ranges.1 hg.ranges.2 ha hb (fun _ h => r4_short_odd h₂ _ _ _ _ h) hp h

end
end Goldbach.Dyadic2k.HighModulus
end


/- R4Reduction from Part011. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
def R4Available565 (Good : R4Condition) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ d P : ℕ, ∀ (p : Fin d → ℕ × ℕ) (t : Finset (Fin d)) (j : Fin d),
    R3Grouping565 H P univ p t j → ∀ g : Fin d → ℕ → ℝ, (∀ i, R4Kind (g i)) →
    Good H (r3N H P p t) (r3ShortSide H (P+2) p t g)

theorem R3Grouping565.physical {d H P : ℕ} {p : Fin d → ℕ × ℕ} {t : Finset (Fin d)} {j : Fin d}
    (hg : R3Grouping565 H P univ p t j) (hh : 1 < H) (hl : 1 ≤ Real.log H)
    {f g : Fin d → ℕ → ℝ} (hf : ∀ i, R4Kind (f i)) (hw : ∀ i, R4Kind (g i)) :
    R4Physical H P (r3MSize H P p univ t) (r3N H P p t)
      (r3LongSide H (P+2) p univ t f g) (r3ShortSide H (P+2) p t g) := by
  obtain ⟨ha,hb,hc⟩ := hg.realized hh f g
  exact ⟨hg.box.short.size,hg.box.order,hg.box.mass,hg.box.product,hg.box.exponent,
    hg.box.half,hb,ha,hc,fun _ ht _ hp => r4_short_rough _ _ _ _ _ ht hp,
    hg.long_weight hl (fun i _ => hf i) (fun i _ => hw i),hg.short_weight hl (fun i _ => hw i)⟩

theorem r4_sw_available565 (h : DirichletGRH) (u Z : ℕ) : R4Available565 (r4SW u Z) := by
  filter_upwards [r4_short_sw565.{0} h u 4 Z] with H hh d P p t j hg g hkind
  exact hh (Fin d) P univ t p j hg g (fun i _ => hkind i)

end
end Goldbach.Dyadic2k.HighModulus
end


/- R4Rows from Part011. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r4_moduli_mem565 :
    ∀ᶠ H : ℕ in atTop, ∀ (x : ℝ) (Q D R : ℕ), R4Scale565 H x Q D R →
      ∀ t ∈ r4Moduli H Q D R, ablTripleModulus t ∈ Ioc 0 H := by
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (abl_eventually_logPower_mul_le_rpow 0 (C := 8) (by norm_num)
      (η := 434999/1000000) (by norm_num))] with H hH h₈ x Q D R h t ht
  rw [pow_zero,mul_one] at h₈
  obtain ⟨ha,hb⟩ := mem_product.mp ht
  obtain ⟨hd,hr⟩ := mem_product.mp hb
  have ht' (m L : ℕ) (hm : m ∈ r4Band L) : 0 < m ∧ (m:ℝ) ≤ 2*L :=
    ⟨(mem_filter.mp hm).2.1.pos,by exact_mod_cast (mem_Ico.mp (mem_filter.mp hm).1).2.le⟩
  obtain ⟨ha₀,ha'⟩ := ht' _ _ ha
  obtain ⟨hd₀,hd'⟩ := ht' _ _ (mem_filter.mp hd).1
  obtain ⟨hr₀,hr'⟩ := ht' _ _ (mem_filter.mp hr).1
  refine mem_Ioc.mpr ⟨Nat.mul_pos (Nat.mul_pos ha₀ hd₀) hr₀,?_⟩
  have hx : 0 < (H:ℝ) := by positivity
  have hd'₁ := h.dmax
  unfold r3Y at hd'₁
  have hq₁ := h.qmax
  have hr₁ := h.rmax
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [ablTripleModulus,Nat.cast_mul]
  calc
    _ ≤ (2*(Q:ℝ))*(2*(D:ℝ))*(2*(R:ℝ)) := by gcongr
    _ = 8*(Q:ℝ)*D*R := by ring
    _ ≤ (H:ℝ)^(434999/1000000:ℝ)*(H:ℝ)^x*(H:ℝ)^(1/1000000:ℝ)*(H:ℝ)^(565/1000-x) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx,
        show (434999/1000000:ℝ)+x+1/1000000+(565/1000-x)=1 by ring,Real.rpow_one]

end
end Goldbach.Dyadic2k.HighModulus
end


/- R4ShortEnergy from Part011. -/

section
open Filter Finset MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem R3Grouping565.short_energy {ι : Type*} [DecidableEq ι]
    {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
    (hg : R3Grouping565 H P s p t j) (hL : 2 ≤ Real.log H)
    {g : ι → ℕ → ℝ} (h : ∀ i ∈ t, R4Kind (g i)) (r : ℕ) :
    let N := r3N H P p t
    let a := fun n => (r3ShortSide H (P+2) p t g n:ℂ)
    (∑ n ∈ Ioc N (2*N), ‖hbMasked r a n‖^2) ≤ (N:ℝ)*(Real.log H)^527 := by
  have hn : 4 ≤ r3N H P p t := hg.box.short.size
  exact (hg.short_weight (by linarith) h).dyadic_energy (by omega) hg.ranges.2 hL r

end
end Goldbach.Dyadic2k.HighModulus
end


/- R4ShortBDH from Part011. -/

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
universe v
theorem r4_short_bdh565 (hgrh : DirichletGRH) (K B A : ℕ) (hK : 0 < K)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ H : ℕ in atTop, ∀ (ι : Type v) [DecidableEq ι] (P : ℕ)
      (s t : Finset ι) (p : ι → ℕ × ℕ) (j : ι), R3Grouping565 H P s p t j →
      ∀ f : ι → ℕ → ℝ, (∀ i ∈ t, R4Kind (f i)) →
      R4BDHAt H (r3N H P p t) K B A η (fun n => (r3ShortSide H (P+2) p t f n:ℂ)) := by
  let T := r4BdhCut B A
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [r4_short_sw565.{v} hgrh T 2 T,hlog.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop (3*(K:ℝ)),
    hlog.eventually_ge_atTop (2*((K:ℝ)^2+4*(1+(2*Real.pi)^2))),
    ht.eventually ((tendsto_rpow_atTop hη).eventually_ge_atTop (K:ℝ)),
    ht.eventually (abl_eventually_logPower_mul_le_rpow T (C := 1) (by norm_num) hη)]
    with H hsw hl hk hc hk' ht'
  intro ι _ P s t p j hg f hf
  have hn : 4 ≤ r3N H P p t := hg.box.short.size
  have hh := hg.ranges.2
  exact (hsw ι P s t p j hg f hf).bdh (by omega) (by omega) hK
    (hg.short_energy hl hf) hl hk hc hk' (by simpa only [one_mul] using ht')

end
end Goldbach.Dyadic2k.HighModulus
end


/- R4Variance from Part012. -/

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r4_outer_bound565 (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ) (γ : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → R4Scale565 H (r4X H N) Q D R → R4Gamma J Q D H γ →
      r4OuterCost H M N Q D B γ ≤ (M:ℝ)*Q*D*(Real.log H)^r4CostPow J := by
  filter_upwards [r4_aux_cost, (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2, eventually_gt_atTop 1,
    tendsto_natCast_atTop_atTop.eventually
      (abl_eventually_logPower_mul_le_rpow 0 (C := 2) (by norm_num)
        (η := 435/1000) (by norm_num))] with H haux hl hh h₂ P M N Q D R B A γ hp hs hg
  have hl' : 2 ≤ Real.log H := hl
  have hl₀ : 0 < Real.log H := by linarith
  have hqH : 2*Q ≤ H := by
    obtain ⟨hx,hy⟩ := hp.exponent
    have hx' : r4X H N ≤ 565/1000 := (hbSplit_admissible565 (by linarith) hy).2.1
    have hu := hs.qmax.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh.le) hx')
    rw [pow_zero,mul_one] at h₂
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul h₂ hu (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [← Real.rpow_add (by positivity), show (435/1000:ℝ)+565/1000 = 1 by norm_num, Real.rpow_one])
  have hm := hp.short.trans hp.order
  have hM : 2*M ≤ H :=
    ((Nat.mul_le_mul_right M (show 2 ≤ N by have := hp.short; omega)).trans_eq
      (Nat.mul_comm _ _)).trans hp.upper
  have hms : r4MS M ⊆ Ioc 0 (2*M) :=
    (filter_subset _ _).trans (Ioc_subset_Ioc_left (Nat.zero_le _))
  have hm' := r4_L2 (j := 7) (by omega : 0 < M) hM hms hl' (fun m => |B m|)
    (fun m _ => hp.longWeight m) (fun _ _ => abs_nonneg _)
  rw [r4_outer_eq]
  apply (mul_le_mul (mul_le_mul (haux N) hm' (sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg _)) (r4_Gamma_energy hg hs.qpos hqH hl')
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
  unfold r4CostPow
  rw [pow_add,pow_add]
  ring

end
end Goldbach.Dyadic2k.HighModulus
end


/- R4ShortZeroScale from Part012. -/

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r4_zero_scales565 :
    ∀ᶠ H : ℕ in atTop, ∀ N Q D R : ℕ, 0 < N →
    (333/1000 ≤ Real.log N / Real.log H ∧ Real.log N / Real.log H ≤ 1/2) →
    R4Scale565 H (r4X H N) Q D R →
    ((Q*D*r4ZeroE H N:ℕ):ℝ)*(H:ℝ)^(1/1000000:ℝ) ≤ (N:ℝ) ∧ 2*R ≤ H := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_gt_atTop 1,
    ht.eventually ((tendsto_rpow_atTop (show 0 < (1/1000000:ℝ) by norm_num)).eventually_ge_atTop 2)]
    with H hH hu N Q D R hn hν h
  change 1 < (H:ℝ) at hH
  change 2 ≤ (H:ℝ)^(1/1000000:ℝ) at hu
  have h₀ := zero_lt_one.trans hH
  let ν := Real.log N / Real.log H
  let x := r4X H N
  have hν' : 333/1000 ≤ ν := hν.1
  obtain ⟨hlo,hhi,hx,_⟩ := hbSplit_admissible565 (ν := ν) (by linarith) hν.2
  have he : (r4ZeroE H N:ℝ) ≤ (H:ℝ)^(5/1000000:ℝ) := by
    unfold r4ZeroE
    split
    · simpa only [Nat.cast_one] using Real.one_le_rpow hH.le (show 0 ≤ (5/1000000:ℝ) by norm_num)
    · have h₁ := Real.one_le_rpow hH.le (show 0 ≤ (4/1000000:ℝ) by norm_num)
      have h₂ := Nat.ceil_lt_add_one (zero_le_one.trans h₁)
      refine h₂.le.trans ?_
      calc
        _ ≤ 2*(H:ℝ)^(4/1000000:ℝ) := by linarith
        _ ≤ (H:ℝ)^(1/1000000:ℝ)*(H:ℝ)^(4/1000000:ℝ) := by gcongr
        _ = _ := by
          rw [← Real.rpow_add h₀,show (1/1000000+4/1000000:ℝ) = 5/1000000 by norm_num]
  have hd := h.dmax
  unfold r3Y at hd
  constructor
  · rw [Nat.cast_mul,Nat.cast_mul]
    calc
      _ ≤ (H:ℝ)^x * (H:ℝ)^(1/1000000:ℝ) * (H:ℝ)^(5/1000000:ℝ) *
          (H:ℝ)^(1/1000000:ℝ) := by have hq := h.qmax; gcongr
      _ ≤ (H:ℝ)^ν := by
        repeat rw [← Real.rpow_add h₀]
        apply Real.rpow_le_rpow_of_exponent_le hH.le
        change x + 1/100000 ≤ ν at hx
        linarith
      _ = N := Real.rpow_logb h₀ hH.ne' (by positivity)
  · have hr : (2:ℝ)*R ≤ (H:ℝ) := by
      calc
        _ ≤ (H:ℝ)^(1/1000000:ℝ)*(H:ℝ)^(565/1000-x) :=
          mul_le_mul hu h.rmax (by positivity) (by positivity)
        _ ≤ _ := by
          rw [← Real.rpow_add h₀]
          apply Real.rpow_le_self_of_one_le hH.le
          change 332/1000 ≤ x at hlo
          linarith
    exact_mod_cast hr

end
end Goldbach.Dyadic2k.HighModulus
end


/- R4ShortZero from Part012. -/

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r4_zero_sum565 :
    ∀ᶠ H : ℕ in atTop, ∀ (J A P M N Q D R : ℕ) (B F : ℕ → ℝ),
      R4Physical H P M N B F → R4Scale565 H (r4X H N) Q D R →
      ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell →
      ∀ a : ℕ → ℂ, R4BDHAt H N 8 (2*J+2) (r4ZeroBudget J A) (1/1000000) a →
      r4ZeroSum H N Q D R ell a ≤ (N:ℝ)^2 / ((Q:ℝ)*D*(Real.log H)^A) := by
  filter_upwards [r4_zero_scales565,(Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2] with H hs hl J A P M N Q D R B F hp hx ell hℓ a hb
  have hn := hp.short
  obtain ⟨hy,hr⟩ := hs N Q D R (by omega) hp.exponent hx
  exact r4_zero_sum_finite hl hx.qpos hx.dpos hℓ hx.rpos hr hy hb

end
end Goldbach.Dyadic2k.HighModulus
end


/- R5Row from Part012. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r5_control565 (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → R4Scale565 H (r4X H N) Q D R → R4Lambda J D R H ell →
      r5VarianceError H M N Q D R A ell ≤
      (∑ w ∈ r4Outer H M N Q D, ((w.2.2.2.divisors.card:ℝ)^J /
        ((w.2.2.1*w.2.2.2).totient:ℝ) * r5RowMass N A w.1.1 w.1.2)^2)
      * ((Real.log H)^a)⁻¹ := by
  filter_upwards [r5_loss_le J a,r4_zero_scales565] with H hh h0 P M N Q D R B A ell hp hs he
  have hN := hp.short
  have hM : 2*M ≤ H :=
    ((Nat.mul_le_mul_right M (show 2 ≤ N by omega)).trans_eq (Nat.mul_comm _ _)).trans hp.upper
  have hR := (h0 N Q D R (by omega) hp.exponent hs).2
  rw [r5VarianceError,sum_mul]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨_,hmd⟩ := mem_product.mp hw
  obtain ⟨hm,hqd⟩ := mem_product.mp hmd
  obtain ⟨hq,hd⟩ := mem_product.mp hqd
  have hl := Nat.mul_pos (mem_filter.mp hq).2.1.pos (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  have h := hh _ _ _ _ _ _ he hd hs.rpos hR hl (mem_filter.mp hm).2.pos
    ((mem_Ioc.mp (mem_filter.mp hm).1).2.trans hM)
  refine (pow_le_pow_left₀ (norm_nonneg _) (r5_row_error H N R A ell w.1.1 w.1.2 w.2.1 _ _ hl) 2).trans ?_
  rw [div_pow,mul_pow]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  ring

end
end Goldbach.Dyadic2k.HighModulus
end


/- R5Energy from Part012. -/

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r5_energy_ranges565 :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ),
      R4Physical H P M N B A → R4Scale565 H (r4X H N) Q D R →
      2*r4ZeroE H N ≤ N ∧ 4*(Q*D) ≤ H := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [r4_zero_scales565,eventually_gt_atTop 0,
    ht.eventually ((tendsto_rpow_atTop (show 0 < (1/1000000:ℝ) by norm_num)).eventually_ge_atTop 4)]
    with H hs hH hu P M N Q D R B A hp h
  change 4 ≤ (H:ℝ)^(1/1000000:ℝ) at hu
  have hn := hp.short
  have h₀ := (hs N Q D R (by omega) hp.exponent h).1
  have h₁ : Q*D*r4ZeroE H N*4 ≤ N :=
    by exact_mod_cast (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans h₀
  have h₂ := Nat.le_mul_of_pos_left (r4ZeroE H N) (Nat.mul_pos h.qpos h.dpos)
  have h₃ := Nat.le_mul_of_pos_right (Q*D) (r4_zero_e_pos hH N)
  have h₄ := (Nat.le_mul_of_pos_left N (by have := hp.order; omega : 0 < M)).trans hp.upper
  constructor <;> omega

theorem r5_outer_energy565 :
    ∀ᶠ H : ℕ in atTop, ∀ (J P M N Q D R : ℕ) (B A : ℕ → ℝ),
      R4Physical H P M N B A → R4Scale565 H (r4X H N) Q D R →
      (∑ w ∈ r4Outer H M N Q D,
        ((w.2.2.2.divisors.card:ℝ)^J / ((w.2.2.1*w.2.2.2).totient:ℝ) *
          r5RowMass N A w.1.1 w.1.2)^2) ≤
        (M:ℝ)*N^2/((Q:ℝ)*D)*(Real.log H)^r5EnergyPow J := by
  filter_upwards [r5_energy_ranges565,eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2]
    with H hh hH hl J P M N Q D R B A hp hs
  have hl' : 2 ≤ Real.log H := hl
  have hl₀ := Real.log_natCast_nonneg H
  obtain ⟨he,hqd⟩ := hh P M N Q D R B A hp hs
  have hm : ((r4MS M).card:ℝ) ≤ (M:ℝ) := by
    have hc : (r4MS M).card ≤ M := (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    exact_mod_cast hc
  rw [r5_outer_factor H M N Q D (fun q d => (d.divisors.card:ℝ)^J / ((q*d).totient:ℝ))
    (r5RowMass N A)]
  refine (mul_le_mul (mul_le_mul hm (r5_mod_energy J hs.qpos hs.dpos hqd hl')
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      (r5_aux_row_energy hp hH hl' he) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)).trans_eq ?_
  have hpow : r5EnergyPow J = (2+2*(2^(2*(J+1)+1)-1))+530 := by unfold r5EnergyPow; omega
  rw [hpow,pow_add (Real.log H) _ 530]
  ring

end
end Goldbach.Dyadic2k.HighModulus
end


/- R5Closure from Part012. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r5_replacement565 (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → R4Scale565 H (r4X H N) Q D R → R4Lambda J D R H ell →
      r5VarianceError H M N Q D R A ell ≤ r4V0 H M N Q D a := by
  filter_upwards [r5_control565 J (a+r5EnergyPow J),r5_outer_energy565] with
    H hh hu P M N Q D R B A ell hp hs he
  have hl := Real.log_natCast_nonneg H
  refine (hh _ _ _ _ _ _ _ _ _ hp hs he).trans ?_
  refine (mul_le_mul_of_nonneg_right (hu J _ _ _ _ _ _ _ _ hp hs) (by positivity)).trans ?_
  have h₀ : 1 < H := calc
    1 < M*N := by have := hp.short; have := hp.order; nlinarith
    _ ≤ H := hp.upper
  have hL := Real.log_pos (by exact_mod_cast h₀ : (1:ℝ) < H)
  have hq := hs.qpos
  have hd := hs.dpos
  rw [r4V0,pow_add]
  exact le_of_eq (by field_simp)

def R5Bound565 (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℕ → ℂ) → ℝ) : Prop :=
  ∀ J P a : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
    ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A →
    ∀ Q D R : ℕ, R4Scale565 H (r4X H N) Q D R →
    ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell →
    f H M N Q D R A ell ≤ r4V0 H M N Q D a

end
end Goldbach.Dyadic2k.HighModulus
end

end
