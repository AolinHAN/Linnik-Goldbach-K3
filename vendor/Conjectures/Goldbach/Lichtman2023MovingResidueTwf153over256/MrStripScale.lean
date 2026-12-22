import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrWindowDefs

/-!
The zero strip is counted before grouping the rows. A divisor bound with
a small enough exponent absorbs the multiplicity of all three moduli.
The counting and divisor estimates use the arguments of
Dyadic2kLitHighModulusGhClosure Part018 (R5BadZFiber, R5MixScale),
logtrusoul, goldbach-proofs, Apache-2.0.
-/
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Wang2.Pack (Weight)
open scoped Classical
namespace MR.Strip

variable {H M N Q R A K b n : ℕ} {ε T : ℝ} {x : Shell} {B α : Weight}

def price (H M N Q : ℕ) (T : ℝ) : ℝ :=
  rho H * (Real.log H)^2 * T^5 * ((M:ℝ) * N^2 / Q)

structure Small (H : ℕ) (T : ℝ) : Prop where
  large : 12 ≤ H
  one : 1 ≤ T
  tau : ∀ d : ℕ, 0 < d → d ≤ H^2 → (d.divisors.card:ℝ) ≤ T

theorem rho_nonneg (H : ℕ) : 0 ≤ rho H := by
  unfold rho
  positivity

theorem small_eventually (p : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∃ T : ℝ, Small H T ∧
    ∀ M N Q : ℕ, 0 < Q → 6000000800 * price H M N Q T ≤ r4V0 H M N Q 1 p := by
  let a : ℝ := 1/10^19
  have ha : 0 < a := by norm_num [a]
  obtain ⟨C,hC,hτ⟩ := divisors_completion_loss (by positivity : 0 < a/4)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop 12,
    ht.eventually ((tendsto_rpow_atTop (by positivity : 0 < a/2)).eventually_ge_atTop C),
    ht.eventually (abl_eventually_logPower_mul_le_rpow (p+2) (C := 6000000800)
      (by norm_num) (η := 5*a) (by positivity))]
    with H hH hc hp
  have hh : 1 < (H:ℝ) := by exact_mod_cast (show 1 < H by omega)
  have h₀ := zero_lt_one.trans hh
  change C ≤ (H:ℝ)^(a/2) at hc
  change 6000000800 * (Real.log H)^(p+2) ≤ (H:ℝ)^(5*a) at hp
  refine ⟨(H:ℝ)^a, ⟨hH,Real.one_le_rpow hh.le ha.le,?_⟩,?_⟩
  · intro d hd hdH
    have hl := Real.log_natCast_nonneg d
    refine (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) _)
      (by linarith : 1 ≤ 3 + 2*Real.log d)).trans ((hτ d hd).trans ?_)
    refine (mul_le_mul hc (Real.rpow_le_rpow (by positivity)
      (show (d:ℝ) ≤ (H:ℝ)^2 by exact_mod_cast hdH)
      (by positivity : 0 ≤ a/4)) (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_add h₀]
    congr 1
    push_cast
    ring
  · intro M N Q hQ
    have hl := Real.log_pos hh
    have hpay : (6000000800 * (Real.log H)^(p+2)) * (rho H * ((H:ℝ)^a)^5) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right hp
        (mul_nonneg (rho_nonneg H) (by positivity))).trans_eq ?_
      rw [rho, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add h₀,
        ← Real.rpow_add h₀]
      norm_num [a]
    unfold r4V0 price
    rw [Nat.cast_one, mul_one, ← div_div, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left
      (by positivity : 0 ≤ (M:ℝ) * N^2 / Q) hpay)
    rw [pow_add]
    ring

theorem bounded {ι : Type*} {s : Finset ι} {f : ι → ℝ} {u v : ℝ}
    (hu : (s.card:ℝ) ≤ u) (hv : 0 ≤ v) (hf : ∀ i ∈ s, f i ≤ v) :
    ∑ i ∈ s, f i ≤ u*v := by
  refine (sum_le_card_nsmul _ _ _ hf).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hu hv

theorem supported {ι : Type*} {s : Finset ι} {f : ι → ℝ} {u v : ℝ}
    (p : ι → Prop) [DecidablePred p] (hu : ((s.filter p).card:ℝ) ≤ u)
    (hv : 0 ≤ v) (hz : ∀ i ∈ s, ¬p i → f i = 0) (hf : ∀ i ∈ s, p i → f i ≤ v) :
    ∑ i ∈ s, f i ≤ u*v := by
  rw [← sum_filter_of_ne (p:=p) (fun i hi h => by_contra fun hn => h (hz i hi hn))]
  exact bounded hu hv (fun i hi => hf i (mem_filter.mp hi).1 (mem_filter.mp hi).2)

theorem near_card {s : Finset ℕ} (hs : s ⊆ Ioc N (2*N))
    (hq : 0 < Q) (hqn : Q ≤ N) (hb : Q ≤ b) (n : ℕ) :
    ((s.filter (fun v => v ≡ n [MOD b])).card:ℝ) ≤ 2*N/(Q:ℝ) := by
  refine le_trans ?_ (r5_bad_floor hq hb hqn)
  exact_mod_cast abl_card_modEq_fiber_interval_le (c := b) _
    ((filter_subset _ _).trans (hs.trans (r5_bad_interval N)))
    (fun _ hu _ hv => Nat.ModEq.trans (mem_filter.mp hu).2 (Nat.ModEq.symm (mem_filter.mp hv).2))

theorem band_card {S : Finset ℕ} {w : Rows} (hw : Family H Q R x S w) :
    (S.card:ℝ) ≤ Q := by
  have h := card_le_card (show S ⊆ Ico Q (2*Q) from fun b hb => hw.band b hb)
  rw [Nat.card_Ico] at h
  exact_mod_cast (show S.card ≤ Q by omega)

theorem short_card (N : ℕ) : ((Ioc N (2*N)).card:ℝ) = N := by
  rw [Nat.card_Ioc,show 2*N - N = N by omega]

theorem diameter {s : Finset ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ i ∈ s, ∀ j ∈ s, (j:ℝ) - i ≤ D) : (s.card:ℝ) ≤ D + 1 := by
  by_cases h : s.Nonempty
  · have hs : s ⊆ Icc (s.min' h) (s.max' h) :=
      fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
    have hl := min'_le s _ (max'_mem s h)
    have hc := card_le_card hs
    rw [Nat.card_Icc] at hc
    refine (Nat.cast_le (α:=ℝ) |>.mpr hc).trans ?_
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    linarith only [hd _ (min'_mem s h) _ (max'_mem s h)]
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    positivity

theorem long_enough (hx : Site ε H x) (hr : Rect H M N x B α) :
    1 ≤ 10000000 * rho H * M := by
  have hH : 1 ≤ (H:ℝ) := by
    have := hx.big
    exact_mod_cast (show 1 ≤ H by omega)
  have h₀ := zero_lt_one.trans_le hH
  have hρ := rho_nonneg H
  have hmn : (H:ℝ) ≤ 10000000*M*N := by exact_mod_cast hr.ml
  have hρn : (N:ℝ) ≤ rho H * H := by
    refine hr.phys.half.trans ?_
    rw [rho, ← Real.rpow_add_one h₀.ne']
    exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  have hN : 0 < (N:ℝ) := by
    have := hr.phys.short
    exact_mod_cast (show 0 < N by omega)
  apply le_of_mul_le_mul_right _ hN
  rw [one_mul]
  refine hρn.trans ((mul_le_mul_of_nonneg_left hmn hρ).trans_eq ?_)
  ring

private theorem separation {u v n a m h t : ℝ} (hn : 0 < n)
    (h₁ : h ≤ 10000000*m*n) (ht : 0 ≤ t)
    (hu : |u*n-a| ≤ 100*t*h) (hv : |v*n-a| ≤ 100*t*h) :
    v - u ≤ 2000000000 * t * m := by
  apply le_of_mul_le_mul_right _ hn
  calc
    _ ≤ 200 * t * h := by linarith only [(abs_le.mp hu).1,(abs_le.mp hv).2]
    _ ≤ 200 * t * (10000000 * m * n) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by ring

private theorem strip_width {m t : ℝ} (h : 1 ≤ 10000000 * t * m) :
    2000000000 * t * m + 1 ≤ 3000000000 * t * m := by
  linarith only [h]

theorem thin_card (hx : Site ε H x) (hr : Rect H M N x B α)
    (hn : n ∈ Ioc N (2*N)) (s : Finset ℕ)
    (hs : ∀ i ∈ s, |(i:ℝ)*n - x.a| ≤ 100 * rho H * H) :
    (s.card:ℝ) ≤ 3000000000 * rho H * M := by
  have hρ := rho_nonneg H
  have hone := long_enough hx hr
  have hn' := (mem_Ioc.mp hn).1
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmn : (H:ℝ) ≤ 10000000*(M:ℝ)*(N:ℝ) := by exact_mod_cast hr.ml
  have hnn : (N:ℝ) ≤ n := by exact_mod_cast hn'.le
  refine (diameter (s:=s) (D := 2000000000 * rho H * M) (by positivity) ?_).trans (strip_width hone)
  intro i hi j hj
  exact separation hn₀ (hmn.trans (mul_le_mul_of_nonneg_left hnn (by positivity)))
    hρ (hs i hi) (hs j hj)

end MR.Strip
end
