import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMeshCore
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrTailMoment

/- Local change for Appendix A. Use the unrestricted action for the sparse-set bound. -/

/-!
The proof follows the divisor estimates of R3Sparse and the kernel identity
in Dyadic2kLitHighModulusGhClosure.Part007 (Goldbach-Proofs, Apache-2.0).
The signed residue is allowed on either side of the interval. We separate
the one possible zero of the difference before applying the shifted moment.
-/

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Wang2.Pack (Weight save)
open BB.Blocks (Tame)
open scoped Classical
namespace MR.MeshSparse

variable {H n a : ℕ} {x : Shell} {ε : ℝ}

private def K (H : ℕ) (x : Shell) (n : ℕ) : ℝ :=
  ∑ q ∈ mods H x, x.lam q * hbKernel x.J q n

private theorem kernel_bound (h : Site ε H x) (n : ℕ) :
    |K H x n| ≤ (if n = x.L then (H:ℝ)^(0.598:ℝ) else 0) +
      ((((n:ℤ)-x.a).natAbs.divisors.card:ℝ) + (1+Real.log H)^2) := by
  let S := (mods H x).filter fun q => n % q = x.J % q
  have hH : 1 ≤ H := le_trans (by decide) h.big
  have hD : ⌊x.D⌋₊ ≤ H := Nat.floor_le_of_le h.le
  have hmods : mods H x ⊆ Ioc 0 H := by
    intro q hq
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hq).1
    exact mem_Ioc.mpr ⟨Nat.zero_le _ |>.trans_lt hl, hu.trans hD⟩
  have hid : (S.card:ℝ) ≤ (if n = x.L then (H:ℝ)^(0.598:ℝ) else 0) +
      (((n:ℤ)-x.a).natAbs.divisors.card:ℝ) := by
    split_ifs with hn
    · have hd : S ⊆ Ioc 0 ⌊x.D⌋₊ := by
        intro q hq
        obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1
        exact mem_Ioc.mpr ⟨Nat.zero_le _ |>.trans_lt hl, hu⟩
      have hcard := card_le_card hd
      rw [Nat.card_Ioc, Nat.sub_zero] at hcard
      exact ((Nat.cast_le.mpr hcard).trans ((Nat.floor_le (zero_le_one.trans h.level)).trans
        h.cap)).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    · rw [zero_add]
      refine Nat.cast_le.mpr (card_le_card ?_)
      intro q hq
      obtain ⟨hq, hres⟩ := mem_filter.mp hq
      obtain ⟨hpos, hu⟩ := mem_Ioc.mp (hmods hq)
      have hrep := h.rep q hpos (hu.trans (Nat.le_self_pow (by decide) _))
      have hm : (n:ℤ) ≡ x.a [ZMOD (q:ℤ)] :=
        (Int.natCast_modEq_iff.mpr (show n ≡ x.J [MOD q] from hres)).trans hrep
      have hd : (q:ℤ) ∣ (n:ℤ) - x.a := hm.symm.dvd
      refine Nat.mem_divisors.mpr ⟨?_, ?_⟩
      · simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
      · intro he
        have he' := sub_eq_zero.mp (Int.natAbs_eq_zero.mp he)
        exact hn (by rw [Shell.L, ← he', Int.natAbs_natCast])
  have hpr : (∑ q ∈ mods H x, (q.totient : ℝ)⁻¹) ≤ (1+Real.log H)^2 := by
    have ht := sum_fouvryTau_div_totient_le_real 1 (show 1 ≤ (H:ℝ) by exact_mod_cast hH)
    rw [Nat.floor_natCast] at ht
    refine (sum_le_sum_of_subset_of_nonneg hmods (fun _ _ _ => by positivity)).trans ?_
    refine le_trans ?_ ht
    exact sum_le_sum fun q hq => by
      rw [fouvryTau_order_one (mem_Ioc.mp hq).1.ne', Nat.cast_one, one_div]
  unfold K
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ mods H x, ((if n % q = x.J % q then (1:ℝ) else 0) +
        (q.totient:ℝ)⁻¹) := by
      refine sum_le_sum fun q _ => ?_
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (h.bound q).1).trans ?_
      unfold hbKernel
      refine (abs_sub _ _).trans ?_
      split_ifs <;> simp [abs_of_nonneg, inv_nonneg]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← add_assoc]
      exact add_le_add hid hpr

private theorem dom {L u v : ℝ} (hL : 16 ≤ L) (hu : 1 ≤ u) (hv : 0 ≤ v) :
    (2*L^7*u^6)*(v+(1+L)^2) ≤ L^11*(u^7+v^7) := by
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hl : 0 ≤ L := by linarith
  have hm : u^6*v ≤ u^7+v^7 := by
    rcases le_total v u with h | h
    · exact ((mul_le_mul_of_nonneg_left h (pow_nonneg hu0 6)).trans_eq
        (pow_succ u 6).symm).trans (le_add_of_nonneg_right (by positivity))
    · exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0 h 6) hv).trans_eq
        (pow_succ v 6).symm).trans (le_add_of_nonneg_left (by positivity))
  have hmu : u^6 ≤ u^7 + v^7 :=
    (pow_le_pow_right₀ hu (by decide : 6 ≤ 7)).trans (le_add_of_nonneg_right (by positivity))
  have hs : 2 * (1 + (1+L)^2) ≤ L^4 := by
    have hsq : 16 ≤ L^2 := by nlinarith
    nlinarith [sq_nonneg (L^2 - 8)]
  calc
    _ = (2*L^7)*(u^6*v + u^6*(1+L)^2) := by ring
    _ ≤ (2*L^7)*((u^7+v^7) + (u^7+v^7)*(1+L)^2) := by gcongr
    _ = L^7 * (2 * (1 + (1+L)^2)) * (u^7 + v^7) := by ring
    _ ≤ L^7 * L^4 * (u^7 + v^7) := by gcongr
    _ = _ := by ring

open private Goldbach.Dyadic2k.HighModulus.divisor_envelope from
  Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part008

private theorem singleton_save (a : ℕ) : ∀ᶠ H : ℕ in atTop, ∀ n ∈ Ico 1 H,
    2 * Real.log H ^ 7 * (n.divisors.card:ℝ)^6 * (H:ℝ)^(0.598:ℝ) ≤ save H (a+1) := by
  obtain ⟨C, hC, hdiv⟩ := Goldbach.Dyadic2k.HighModulus.divisor_envelope 6 (η := 0.2) (by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℕ), tendsto_natCast_atTop_atTop.eventually
    (abl_eventually_logPower_mul_le_rpow (7+(a+1)) (C := 2*C) (η := 0.202)
      (by positivity) (by norm_num))] with H hH hsmall n hn
  have h1 : 1 < (H:ℝ) := by exact_mod_cast hH
  have h0 := zero_lt_one.trans h1
  have hl := Real.log_pos h1
  obtain ⟨hpos,hlt⟩ := mem_Ico.mp hn
  have hd : (n.divisors.card:ℝ)^6 ≤ C * (H:ℝ)^(0.2:ℝ) :=
    (le_mul_of_one_le_left (by positivity) (by norm_num : 1 ≤ (↑(6:ℕ)+1:ℝ))).trans
      (hdiv H h1.le n hpos (by exact_mod_cast hlt.le))
  rw [save, le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2 * Real.log H ^ 7 * (C * (H:ℝ)^(0.2:ℝ)) * (H:ℝ)^(0.598:ℝ) *
        Real.log H ^ (a+1) := by gcongr
    _ = (2*C*Real.log H ^ (7+(a+1))) * (H:ℝ)^(0.2:ℝ) * (H:ℝ)^(0.598:ℝ) := by
      rw [pow_add]
      ring
    _ ≤ (H:ℝ)^(0.202:ℝ) * (H:ℝ)^(0.2:ℝ) * (H:ℝ)^(0.598:ℝ) := by gcongr
    _ = _ := by rw [← Real.rpow_add h0, ← Real.rpow_add h0]; norm_num

private theorem shifted_sum {L v : ℝ} {Z : Finset ℕ} {f : ℕ → ℝ}
    (hL : 16 ≤ L) (hv : 0 ≤ v)
    (hz : (Z.card : ℝ) ≤ v / L ^ thinPower a)
    (hm : ∑ n ∈ Z, f n ^ 14 ≤ v * L ^ shiftLoss 14) :
    ∑ n ∈ Z, f n ^ 7 ≤ v / L ^ (16+a) := by
  have hl : 0 < L := by linarith
  have hs := sum_mul_sq_le_sq_mul_sq Z (fun _ => (1:ℝ)) (fun n => f n ^ 7)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,← pow_mul] at hs
  apply le_of_sq_le_sq _ (by positivity)
  refine hs.trans ?_
  calc
    _ ≤ (v / L ^ thinPower a) * (v * L ^ shiftLoss 14) :=
      mul_le_mul hz hm (sum_nonneg fun n _ => by positivity) (by positivity)
    _ ≤ (v / L ^ thinPower a) * (v * L ^ (2*shiftLoss 14)) := by
      have : 1 ≤ L := by linarith
      gcongr
      omega
    _ = _ := by
      rw [thinPower, mul_add, pow_add, pow_mul L 2, pow_right_comm]
      field_simp

private theorem price {L v : ℝ} (hL : 16 ≤ L) (hv : 0 ≤ v) (a : ℕ) :
    L^11 * (v/L^(16+a) + v/L^(16+a)) ≤ v/L^(a+1) := by
  have hl : 0 < L := by linarith
  have ht : 2 ≤ L^4 :=
    (show 2 ≤ L^1 by rw [pow_one]; linarith).trans
      (pow_le_pow_right₀ (by linarith) (by decide))
  rw [← two_mul]
  calc
    _ ≤ L^11 * (L^4 * (v / L^(16+a))) := by gcongr
    _ = _ := by rw [pow_add, pow_add]; field_simp

private theorem sum_exchange {F G : Weight} (H : ℕ) (x : Shell) (V : Finset ℕ)
    (he : ∀ n ∈ Ico 1 H, n ∉ V → F n = G n) :
    rawAction H x F - rawAction H x G =
      ∑ n ∈ ((Ico 1 H).filter Odd).filter (· ∈ V), (F-G) n * K H x n := by
  rw [← rawAction_sub]
  unfold rawAction centered K
  simp only [mul_sum]
  rw [sum_comm]
  symm
  refine sum_congr (rfl : ((Ico 1 H).filter Odd).filter (· ∈ V) = _) (fun n _ =>
    sum_congr rfl (fun q _ => mul_left_comm _ _ _)) |>.trans ?_
  refine sum_subset (filter_subset _ _) (fun n hn hnot => ?_)
  have hv : n ∉ V := fun e => hnot (mem_filter.mpr ⟨hn,e⟩)
  simp only [sub_apply, he n (mem_filter.mp hn).1 hv, sub_self, zero_mul, mul_zero,
    sum_const_zero]

private theorem sparse_action (h : Site ε H x) (hl : 16 ≤ Real.log H)
    (hshift : ∀ c : ℤ, c.natAbs ≤ H^2 →
      (∑ n ∈ Icc 1 (6*H), (((n:ℤ)-c).natAbs.divisors.card:ℝ)^14) ≤
        (H:ℝ) * Real.log H ^ shiftLoss 14)
    (hsmall : ∀ n ∈ Ico 1 H, 2 * Real.log H ^ 7 * (n.divisors.card:ℝ)^6 *
      (H:ℝ)^(0.598:ℝ) ≤ save H (a+1))
    {F G : Weight} (hF : Tame H 7 6 F) (hG : Tame H 7 6 G)
    (V : Finset ℕ) (hv : (V.card:ℝ) ≤ save H (thinPower a))
    (he : ∀ n ∈ Ico 1 H, n ∉ V → F n = G n) :
    |rawAction H x F - rawAction H x G| ≤ save H a := by
  let U := ((Ico 1 H).filter Odd).filter (· ∈ V)
  have hu : U ⊆ Ico 1 H := (filter_subset _ _).trans (filter_subset _ _)
  have hu' : U ⊆ Icc 1 (6*H) := fun n hn => by
    obtain ⟨h1,h2⟩ := mem_Ico.mp (hu hn)
    exact mem_Icc.mpr ⟨h1,by omega⟩
  have hv' : (U.card:ℝ) ≤ save H (thinPower a) :=
    (Nat.cast_le.mpr (card_le_card (show U ⊆ V from fun _ hn => (mem_filter.mp hn).2))).trans hv
  have hcs (c : ℤ) (hc : c.natAbs ≤ H^2) :
      ∑ n ∈ U, (((n:ℤ)-c).natAbs.divisors.card:ℝ)^7 ≤ (H:ℝ)/Real.log H^(16+a) := by
    refine shifted_sum (f := fun n => (((n:ℤ)-c).natAbs.divisors.card:ℝ))
      hl (Nat.cast_nonneg H) hv' ?_
    exact (sum_le_sum_of_subset_of_nonneg hu' (fun _ _ _ => by positivity)).trans (hshift c hc)
  have hcs₀ : ∑ n ∈ U, (n.divisors.card:ℝ)^7 ≤ (H:ℝ)/Real.log H^(16+a) := by
    simpa using hcs 0 (by simp)
  have hcs₁ := hcs x.a (by have := h.gate; unfold Shell.W Shell.L at this; omega)
  have hsg : (∑ n ∈ U, if n = x.L then save H (a+1) else 0) ≤ save H (a+1) := by
    rw [sum_ite_eq']
    split
    · exact le_rfl
    · exact BB.Blocks.save_nonneg _ _
  rw [sum_exchange H x V he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ U, ((if n = x.L then save H (a+1) else 0) +
        Real.log H^11 * ((n.divisors.card:ℝ)^7 + (((n:ℤ)-x.a).natAbs.divisors.card:ℝ)^7)) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨h1,h2⟩ := mem_Ico.mp (hu hn)
      have hnt : n ∈ Ioc 0 H := mem_Ioc.mpr ⟨h1,h2.le⟩
      have hl' : 0 ≤ Real.log H := by linarith
      have hf : |(F-G) n| ≤ 2 * Real.log H ^ 7 * (n.divisors.card : ℝ) ^ 6 := by
        rw [sub_apply]
        exact (abs_sub _ _).trans ((add_le_add (hF n hnt) (hG n hnt)).trans_eq (by ring))
      rw [abs_mul]
      refine (mul_le_mul hf (kernel_bound h n) (abs_nonneg _) (by positivity)).trans ?_
      rw [mul_add, mul_ite, mul_zero]
      refine add_le_add ?_ (dom hl (r3_tau_one h1) (Nat.cast_nonneg _))
      split
      · exact hsmall n (hu hn)
      · exact le_rfl
    _ ≤ save H (a+1) + save H (a+1) := by
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib]
      have hl' : 0 ≤ Real.log H := by linarith
      exact add_le_add hsg ((mul_le_mul_of_nonneg_left (add_le_add hcs₀ hcs₁)
        (by positivity)).trans (price hl (Nat.cast_nonneg H) a))
    _ ≤ _ := BB.Blocks.save_join (by linarith) a

end MR.MeshSparse

namespace MR
open MeshSparse

theorem sparse (a : ℕ) : ∀ᶠ k : ℕ in atTop, SparseAt k a := by
  filter_upwards [BB.Blocks.logs.eventually_ge_atTop 16,
    BB.Blocks.dyadic.eventually (shift_bound 14 (by decide)),
    BB.Blocks.dyadic.eventually (singleton_save a)] with k hl hm hs
  intro ε x h F G hF hG V hv he
  exact sparse_action h hl hm hs hF hG V hv he

end MR
end
