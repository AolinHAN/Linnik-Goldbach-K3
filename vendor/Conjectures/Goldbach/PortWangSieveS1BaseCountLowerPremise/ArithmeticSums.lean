import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part005
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part009
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part006
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part011
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part010
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part012

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/HighDefs.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# The range of moduli in the upper sieve

An even target L is bracketed by one dyadic block. The classes in the
progression errors are always reduced. The larger set of moduli in
the splitting condition serves only to index the sum.
-/

noncomputable section
namespace FIGold
open Filter Goldbach.Dyadic2k.HighModulus

def smallMods (k L : ℕ) := ((Finset.Ioc 0 (lowCutoff k)).filter Odd).filter
  (fun r : ℕ => Nat.Coprime L r)

def largeMods (k L : ℕ) := (highModuli k).filter (fun r : ℕ => Nat.Coprime L r)

def APSplit (J k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ x : ℝ, 332 / 1000 ≤ x → x ≤ 53 / 100 →
    ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
      (∑ i, |b i|) ≤ (1 + (k : ℝ)) ^ J ∧
      (∀ (i : Fin N) (n : ℕ), |α i n| ≤ (n.divisors.card : ℝ) ^ J ∧
        |β i n| ≤ (n.divisors.card : ℝ) ^ J) ∧
      (∀ (i : Fin N) (n : ℕ),
        (⌊((2 ^ k : ℕ) : ℝ) ^ x⌋₊ < n → α i n = 0) ∧
        (⌊((2 ^ k : ℕ) : ℝ) ^ (53 / 100 - x : ℝ)⌋₊ < n → β i n = 0)) ∧
      ∀ r ∈ highModuli k, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

def HighStatement : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∀ c : ℕ → ℝ,
      (∀ r ∈ highModuli k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
        APSplit J k c →
      |weightedError (largeMods k L) c (progressionError L)| ≤ ε * scale k

def LowStatement : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∀ c : ℕ → ℝ,
      (∀ r ∈ smallMods k L, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) →
      |weightedError (smallMods k L) c (progressionError L)| ≤ ε * scale k

def sing (L : ℕ) : ℝ :=
  let P : ℕ := max 3 (Nat.floor (Real.log (L : ℝ)))
  2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
    (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ L),
      (((p : ℝ) - 1) / ((p : ℝ) - 2)))

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/APDefs.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# A moving reduced residue in a dyadic block

The Heath-Brown decomposition uses the dyadic upper endpoint for its
truncation, while the convolution is evaluated only up to the even target.
Adapted from logtrusoul, Dyadic2kLitHighModulusGhClosure, Parts 005-009
(Apache-2.0).
-/

noncomputable section
namespace FIGold
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open scoped ArithmeticFunction.zeta

def APFactor (J k : ℕ) (x : ℝ) (α β : ℕ → ℝ) : Prop :=
  let H : ℕ := 2 ^ k
  (∀ n : ℕ, |α n| ≤ (n.divisors.card : ℝ) ^ J ∧ |β n| ≤ (n.divisors.card : ℝ) ^ J) ∧
  (∀ n : ℕ, (⌊(H : ℝ) ^ x⌋₊ < n → α n = 0) ∧
    (⌊(H : ℝ) ^ (53 / 100 - x : ℝ)⌋₊ < n → β n = 0))

def apKernel (L r n : ℕ) : ℝ :=
  if Nat.Coprime L r then hbKernel L r n else 0

def apCentered (L r : ℕ) (F : ArithmeticFunction ℝ) : ℝ :=
  ∑ n ∈ (Ico 1 L).filter Odd, F n * apKernel L r n

def apSum (L : ℕ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ n ∈ (Ico 1 L).filter Odd, f n * apKernel L r n

def APSaving (F : ℕ → ℕ → ℕ → ℝ) : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∀ c : ℕ → ℝ,
      ((∀ r ∈ highModuli k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
        APSplit J k c) →
      |weightedError (highModuliAbove (49999/100000) k) c (F (2 ^ k) L)| ≤ ε * scale k

def APValid (H L P b : ℕ) (B : ArithmeticFunction ℝ) (f : ℕ → ℝ) : Prop :=
  (∀ n ∈ Ico 1 H, |f n| ≤ Real.log H * (n.divisors.card:ℝ)^b) ∧
  ∃ E : Finset ℕ, (E.card:ℝ) ≤ (H:ℝ) / (Real.log H)^P ∧
    ∀ n ∈ Ico 1 L, Odd n → r3Core H P n → (H:ℝ) / (Real.log H)^P < ((L-n:ℕ):ℝ) →
      n ∉ E → f n = B n

def APReduced (b : ℕ) (B : ℕ → ArithmeticFunction ℝ) : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∃ f : ℕ → ℝ, APValid (2^k) L (r3Power J b) b (B (2^k)) f ∧
      ∀ c : ℕ → ℝ, APSplit J k c →
        |weightedError (highModuliAbove (49999/100000) k) c (apSum L f)| ≤ ε * scale k

def apPair (H L r : ℕ) : ℝ :=
  apCentered L r (log * truncatedMoebius (Nat.sqrt H))

def apQuad (H L r : ℕ) : ℝ :=
  let M := truncatedMoebius (Nat.sqrt H)
  apCentered L r ((log * M) * ((ζ : ArithmeticFunction ℝ) * M))

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/SmallModuli.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Weighted progression errors below the square root

The divisor and dyadic normalization arguments follow logtrusoul's
Dyadic2kLitHighModulusGhClosure.Part005, revision
ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
The target L may be any even number in the given dyadic block.
The coprimality restriction makes the doubled residue class reduced.
-/

noncomputable section
namespace FIGold
open Goldbach.Dyadic2k.HighModulus Filter Finset

private theorem grh_even_progression (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H L d : ℕ}, 2 ≤ L → L ≤ H → Even L → 0 < d → Odd d →
      Nat.Coprime L d → d ≤ H →
      |progressionError L d| ≤ C * Real.sqrt H * (Real.log H)^2 := by
  obtain ⟨A, hA, hrow⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨16 * A, by positivity, ?_⟩
  intro H L d hL hLH he hd ho hc hdH
  rw [progressionError_doubled_modulus he ho]
  apply (hrow (2 * d) (L + d) L (by positivity) (coprime_doubled_modulus he ho hc) hL).trans
  have hH' : 2 ≤ (H : ℝ) := by exact_mod_cast hL.trans hLH
  have hL' : 2 ≤ (L : ℝ) := by exact_mod_cast hL
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hdH' : (d : ℝ) ≤ H := by exact_mod_cast hdH
  have hLH' : (L : ℝ) ≤ H := by exact_mod_cast hLH
  have hlog : Real.log (2 * ((2 * d : ℕ) : ℝ) * L) ≤ 4 * Real.log H := by
    rw [← show Real.log ((H : ℝ)^4) = 4 * Real.log H by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    push_cast
    calc
      _ ≤ (H : ℝ) * (H * (H : ℝ)) * H := by gcongr
      _ = _ := by ring
  have hl0 : 0 ≤ Real.log (2 * ((2 * d : ℕ) : ℝ) * L) := by
    apply Real.log_nonneg
    push_cast
    calc
      _ ≤ 2 * (2 * (1 : ℝ)) * 2 := by norm_num
      _ ≤ _ := by gcongr
  calc
    _ ≤ A * Real.sqrt H * (4 * Real.log H)^2 := by gcongr
    _ = _ := by ring

/-- Any fixed power of the divisor bound costs arbitrarily little in the exponent. -/
private theorem divisor_weight_cap (J : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ {H d : ℕ}, 0 < d → d ≤ H →
      (J + 1 : ℝ) * (d.divisors.card : ℝ)^J ≤ M * (H : ℝ)^η := by
  obtain ⟨B, hB'⟩ := exists_nat_gt ((J : ℝ) / η)
  have hB : 0 < B := by
    exact_mod_cast (div_nonneg (Nat.cast_nonneg J) hη.le).trans_lt hB'
  let M : ℝ := (J + 1 : ℝ) * ((B : ℝ) ^ (2 ^ B : ℕ)) ^ J
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M, hM, ?_⟩
  intro H d hd hdH
  have hH : 1 ≤ (H : ℝ) := by exact_mod_cast hd.trans_le hdH
  have hdH' : (d : ℝ) ≤ H := by exact_mod_cast hdH
  have hJ : 1 / (B : ℝ) * (J : ℝ) ≤ η := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < B), mul_comm]
    exact ((div_lt_iff₀ hη).mp hB').le
  calc
    _ ≤ (J + 1 : ℝ) * ((B : ℝ) ^ (2 ^ B : ℕ) * (H : ℝ) ^ (1 / (B : ℝ))) ^ J := by
      gcongr
      exact (card_divisors_le_rpow B d hB hd.ne').trans (by gcongr)
    _ = M * (H : ℝ) ^ (1 / (B : ℝ) * (J : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((H : ℝ) ^ (1 / (B : ℝ))),
        ← Real.rpow_mul (Nat.cast_nonneg _), ← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH hJ) hM.le

private theorem dyadic_power_log_small (C : ℝ) {α : ℝ} (hα : α < 1) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      C * ((2 ^ k : ℕ) : ℝ)^α * (Real.log (2 ^ k : ℕ)) ^ m ≤ ε * scale k := by
  have h := ((isLittleO_log_rpow_rpow_atTop ((m + 1 : ℕ) : ℝ)
    (sub_pos.mpr hα)).const_mul_left C).bound hε
  have h2 : Tendsto (fun k : ℕ => 2 ^ k : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h2.eventually (tendsto_natCast_atTop_atTop.eventually h),
    eventually_gt_atTop 0] with k hX hk
  let H : ℝ := (2 ^ k : ℕ)
  have hH : 1 < H := by
    dsimp only [H]
    exact_mod_cast Nat.one_lt_pow hk.ne' (by decide : 1 < 2)
  have h0 := zero_lt_one.trans hH
  have hl := Real.log_pos hH
  change ‖C * Real.log H ^ ((m + 1 : ℕ) : ℝ)‖ ≤ ε * ‖H ^ (1 - α)‖ at hX
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos h0 (1 - α))] at hX
  change C * H ^ α * Real.log H ^ m ≤ ε * (H / Real.log H)
  rw [← mul_div_assoc, le_div_iff₀ hl]
  calc
    _ = C * Real.log H ^ (m + 1) * H ^ α := by rw [pow_succ]; ring
    _ ≤ ε * H ^ (1 - α) * H ^ α :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hX) (Real.rpow_nonneg h0.le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add h0, sub_add_cancel, Real.rpow_one]

/-- A single bound covers the small moduli and the transition range up to hbT. -/
theorem small_error : DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
      ∀ (S : Finset ℕ) (c : ℕ → ℝ),
        (∀ r ∈ S, 0 < r ∧ Odd r ∧ Nat.Coprime L r ∧ r ≤ hbT k) →
        (∀ r ∈ S, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) →
        |weightedError S c (progressionError L)| ≤ ε * scale k := by
  intro hGRH J ε hε
  let σ : ℝ := 49999 / 100000
  let η : ℝ := 1 / 200000
  have hη : 0 < η := by norm_num [η]
  have hexp : σ + η + 1 / 2 < 1 := by norm_num [σ, η]
  obtain ⟨A, hA, hrow⟩ := grh_even_progression hGRH
  obtain ⟨M, hM, hweight⟩ := divisor_weight_cap J hη
  filter_upwards [dyadic_power_log_small (M * A) hexp 2 hε, eventually_gt_atTop 0]
    with k hsmall hk
  intro L he hLo hHi S c hr hc
  let H : ℕ := 2 ^ k
  have hH : 2 ≤ H := Nat.one_lt_pow hk.ne' (by decide)
  have hL : 2 ≤ L := by
    have hev := Nat.even_iff.mp he
    change H ≤ 2 * L at hLo
    omega
  have hH' : 1 < (H : ℝ) := by exact_mod_cast hH
  have hH0 := zero_lt_one.trans hH'
  have hT : (hbT k : ℝ) ≤ (H : ℝ)^σ := Nat.floor_le (Real.rpow_nonneg hH0.le _)
  have hcard : (S.card : ℝ) ≤ (H : ℝ)^σ := by
    have hs : S ⊆ Ioc 0 (hbT k) := fun d hd =>
      mem_Ioc.mpr ⟨(hr d hd).1, (hr d hd).2.2.2⟩
    have h := card_le_card hs
    rw [Nat.card_Ioc, Nat.sub_zero] at h
    exact (Nat.cast_le.mpr h).trans hT
  have hterm (d : ℕ) (hd : d ∈ S) :
      |c d * progressionError L d| ≤ M * (H : ℝ)^η * (A * Real.sqrt H * (Real.log H)^2) := by
    obtain ⟨hd', ho, hcop, hle⟩ := hr d hd
    have hcap : d ≤ H := by
      have h := Real.rpow_le_rpow_of_exponent_le hH'.le (by norm_num [σ] : σ ≤ 1)
      exact Nat.cast_le.mp (((Nat.cast_le.mpr hle).trans hT).trans (h.trans_eq (Real.rpow_one _)))
    rw [abs_mul]
    exact mul_le_mul ((hc d hd).trans (hweight hd' hcap)) (hrow hL hHi he hd' ho hcop hcap)
      (abs_nonneg _) (by positivity)
  unfold weightedError
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ S, M * (H : ℝ)^η * (A * Real.sqrt H * (Real.log H)^2) :=
      sum_le_sum hterm
    _ ≤ (H : ℝ)^σ * (M * (H : ℝ)^η * (A * Real.sqrt H * (Real.log H)^2)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = M * A * (H : ℝ)^(σ + η + 1/2) * (Real.log H)^2 := by
      rw [Real.rpow_add hH0, Real.rpow_add hH0, Real.sqrt_eq_rpow]
      ring
    _ ≤ _ := hsmall

theorem low_estimate : LowStatement := by
  intro hGRH J ε hε
  filter_upwards [small_error hGRH J ε hε] with k hk
  intro L he hl hu c hc
  refine hk L he hl hu (smallMods k L) c ?_ hc
  intro r hr
  obtain ⟨hO, hcop⟩ := mem_filter.mp hr
  obtain ⟨hI, ho⟩ := mem_filter.mp hO
  obtain ⟨hr0, hlo⟩ := mem_Ioc.mp hI
  refine ⟨hr0, ho, hcop, hlo.trans ?_⟩
  have hH : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2))
  exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH (by norm_num))

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/APClosure.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Closure of the progression estimate in a moving dyadic block

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 005 and
006, revision ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).

The principal term and the progression both refer to the actual target L.
The Heath-Brown truncation and the estimates for weighted sums use a single
upper endpoint H throughout the dyadic block.
-/

noncomputable section
namespace FIGold
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

private lemma mass_saving (hg : DirichletGRH) (J : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ≤ L → L ≤ 2 ^ k →
    ∀ (S : Finset ℕ) (c : ℕ → ℝ), S ⊆ Ioc 0 L →
      (∀ r ∈ S, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) →
      |weightedError S c (hbMass L)| ≤ ε * scale k := by
  obtain ⟨C, hC, hstep⟩ := hbNumer_bound hg
  filter_upwards [dyadic_divisor_bounded_conductor_component_saving J hC
    (η := 1/2) (by norm_num) he] with k hk L hL h₂ hLH S c hs hc
  let H : ℝ := (2 ^ k : ℕ)
  have h₁ : 1 ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hLH' : (L : ℝ) ≤ H := by dsimp [H]; exact_mod_cast hLH
  let w := fun r => if r ∈ S then c r else 0
  have hw (r : ℕ) (_hr : r ∈ Ioc 0 L) : |w r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J := by
    unfold w
    split
    · exact hc _ (by assumption)
    · rw [abs_zero]; positivity
  have ht (r : ℕ) (hr : r ∈ Ioc 0 L) :
      |hbNumer L r| ≤ C * Real.sqrt H * Real.log H ^ 2 * conductorMass 1 r := by
    obtain ⟨hp, hu⟩ := mem_Ioc.mp hr
    have hm : conductorMass 1 r = 1 := by
      have hh : r.divisors.filter (fun d => d ≤ 1) = {1} := by
        ext d
        rw [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hd, hd'⟩
          exact le_antisymm hd' (Nat.pos_of_mem_divisors hd)
        · rintro rfl
          exact ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hp.ne'⟩, le_rfl⟩
      simp [conductorMass, hh]
    rw [hm, mul_one]
    apply (hstep h₂ hL hp hu).trans
    have hlog := Real.log_nonneg h₁
    gcongr
  have hv := hk L 1 w (hbNumer L) (by omega) (by norm_num) hw ht
  have hf : (Ioc 0 L).filter (fun r => r ∈ S) = S := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr hs]
  simp only [w, ite_mul, zero_mul, ite_div, zero_div, ← sum_filter, hf] at hv
  simpa only [weightedError, hbMass, hbNumer, mul_div_assoc] using hv

private lemma progression_eq_tuples {H L r : ℕ} (hLH : L ≤ H) (hr : Nat.Coprime L r) :
    progressionError L r = 2 * apPair H L r - apQuad H L r + hbMass L r := by
  have he : progressionError L r = apCentered L r vonMangoldt + hbMass L r := by
    unfold progressionError apCentered apKernel hbKernel hbMass
    simp only [ite_eq_left hr, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero,
      ← sum_filter, filter_filter, ← sum_mul, div_eq_mul_inv]
    ring
  rw [he]
  congr 1
  unfold apPair apQuad apCentered
  dsimp only
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hnH := (mem_Ico.mp (mem_filter.mp hn).1).2.le.trans hLH
  rw [vonMangoldt_eq_hbTwo_sqrt hnH]
  simp only [hbTwo, sub_apply, add_apply]
  ring

private lemma center_zero {L r : ℕ} {F : ArithmeticFunction ℝ} (hr : ¬ Nat.Coprime L r) :
    apCentered L r F = 0 := by
  unfold apCentered
  refine sum_eq_zero fun n _ => ?_
  rw [apKernel, ite_eq_right hr, mul_zero]

private lemma weighted_eq_tuples {H L : ℕ} (hLH : L ≤ H) (T : Finset ℕ) (c : ℕ → ℝ) :
    weightedError (T.filter (fun r => Nat.Coprime L r)) c (progressionError L) =
      2 * weightedError T c (apPair H L) - weightedError T c (apQuad H L) +
        weightedError (T.filter (fun r => Nat.Coprime L r)) c (hbMass L) := by
  unfold weightedError
  rw [sum_filter, sum_filter, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : Nat.Coprime L r
  · rw [ite_eq_left h, ite_eq_left h, progression_eq_tuples hLH h]
    ring
  · have hp : apPair H L r = 0 := center_zero h
    have hq : apQuad H L r = 0 := center_zero h
    rw [ite_eq_right h, ite_eq_right h, hp, hq]
    ring

private lemma block_large {k : ℕ} (hk : 4 ≤ k) : 16 ≤ (2 : ℕ)^k :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hk

private lemma hbD_le_target {k L : ℕ} (hk : 4 ≤ k) (hl : 2 ^ k ≤ 2 * L) : hbD k ≤ L := by
  let H : ℝ := (2 ^ k : ℕ)
  have h₁₆ : 16 ≤ H := by dsimp [H]; exact_mod_cast block_large hk
  have h₁ : 1 ≤ H := by linarith
  have hH := zero_lt_one.trans_le h₁
  have hroot : 2 ≤ H ^ (1/4 : ℝ) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by norm_num) hH.le (by norm_num)]
    norm_num
    exact h₁₆
  have hd : (hbD k : ℝ) ≤ H ^ (3/4 : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg hH.le (14/25))).trans
      (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num))
  have hprod : 2 * (hbD k : ℝ) ≤ H := by
    calc
      _ ≤ H ^ (1/4 : ℝ) * H ^ (3/4 : ℝ) := mul_le_mul hroot hd (by positivity) (by positivity)
      _ = H := by rw [← Real.rpow_add hH, show (1/4 : ℝ) + 3/4 = 1 by norm_num, Real.rpow_one]
  have hprod' : 2 * hbD k ≤ 2 ^ k := by dsimp [H] at hprod; exact_mod_cast hprod
  omega

private lemma above_eq (k L : ℕ) :
    (largeMods k L).filter (fun r => hbT k < r) =
      (highModuliAbove (49999/100000) k).filter (fun r => Nat.Coprime L r) := by
  ext r
  constructor
  · intro h
    obtain ⟨hr, ht⟩ := mem_filter.mp h
    obtain ⟨hh, hc⟩ := mem_filter.mp hr
    obtain ⟨hI, ho⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht, (mem_Ioc.mp hI).2⟩, ho⟩, hc⟩
  · intro h
    obtain ⟨hr, hc⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(hb_modulus_ranges k).2.2 hr, hc⟩,
      (mem_Ioc.mp (mem_filter.mp hr).1).1⟩

/-- The short interval left by the internal cutoff is treated by
the estimate for moduli below the square root. -/
theorem high_of_tuples (hp : APSaving apPair) (hq : APSaving apQuad) : HighStatement := by
  intro hg J ε hε
  have he : 0 < ε / 5 := by positivity
  filter_upwards [hp hg J _ he, hq hg J _ he, mass_saving hg J he, small_error hg J _ he,
    eventually_ge_atTop 4] with k h₂ h₄ hm hlo hk
  intro L hL hl hu c hc
  let H : ℕ := 2 ^ k
  let T := highModuliAbove (49999 / 100000) k
  let S := T.filter (fun r => Nat.Coprime L r)
  let R := (largeMods k L).filter (fun r => ¬ hbT k < r)
  have hs : S ⊆ Ioc 0 L := by
    intro r hr
    have hI := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hr).1).1
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hI.1, hI.2.trans (hbD_le_target hk hl)⟩
  have hpair : |weightedError T c (apPair H L)| ≤ ε / 5 * scale k := h₂ L hL hl hu c hc
  have hquad : |weightedError T c (apQuad H L)| ≤ ε / 5 * scale k := h₄ L hL hl hu c hc
  have hmass : |weightedError S c (hbMass L)| ≤ ε / 5 * scale k := by
    have hL₂ : 2 ≤ L := by have := block_large hk; omega
    exact hm L hL hL₂ hu S c hs
      (fun r hr => hc.1 r ((hb_modulus_ranges k).2.2 (mem_filter.mp hr).1))
  have hlow : |weightedError R c (progressionError L)| ≤ ε / 5 * scale k := by
    refine hlo L hL hl hu R c ?_ ?_
    · intro r hr
      obtain ⟨hlarge, ht⟩ := mem_filter.mp hr
      obtain ⟨hhigh, hcop⟩ := mem_filter.mp hlarge
      obtain ⟨hI, ho⟩ := mem_filter.mp hhigh
      exact ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hI).1, ho, hcop, le_of_not_gt ht⟩
    · exact fun r hr => hc.1 r (mem_filter.mp (mem_filter.mp hr).1).1
  have hdecomp : weightedError (largeMods k L) c (progressionError L) =
      weightedError S c (progressionError L) + weightedError R c (progressionError L) := by
    have h := sum_filter_add_sum_filter_not (largeMods k L) (fun r => hbT k < r)
      (fun r => c r * progressionError L r)
    rw [above_eq] at h
    exact h.symm
  dsimp only [S] at hdecomp
  rw [weighted_eq_tuples hu T c] at hdecomp
  rw [hdecomp, abs_le]
  rw [abs_le] at hpair hquad hmass hlow
  dsimp only [S, H] at hpair hquad hmass
  constructor <;> linarith only [hpair.1, hpair.2, hquad.1, hquad.2, hmass.1, hmass.2,
    hlow.1, hlow.2]

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/APCommonDefs.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Common bilinear test with a moving endpoint

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 010 and
011, commit ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).

The dyadic mesh depends on H. The product of the upper bounds in a
retained cell must lie strictly below the actual target L.
-/

noncomputable section
namespace FIGold
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

def APTest (J k L : ℕ) (x : ℝ) (F : ArithmeticFunction ℝ) (C : ℝ) : Prop :=
  ∀ α β : ℕ → ℝ, APFactor J k x α β →
    ∀ u v : ℕ → ℂ, (∀ a, ‖u a‖ ≤ 1) → (∀ a, ‖v a‖ ≤ 1) →
    ‖hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k))
       (fun r => apCentered L r F) α (r3SmallBeta (2^k) β) u v‖ ≤ C

def APCommonAt (J P A k L : ℕ) : Prop :=
  let H : ℕ := 2^k
  ∀ d : ℕ, d = 2 ∨ d = 4 → ∀ (p : Fin d → ℕ × ℕ) (t : Finset (Fin d)) (j : Fin d),
    R3Grouping H P univ p t j →
    (1 + r3Rho H (P+2)) ^ (2 * (univ : Finset (Fin d)).card) *
      (∏ i ∈ univ, r3Size H (P+2) (p i)) < L →
    ∀ (f g : Fin d → ℕ → ℝ), (∀ i, R4Kind (f i)) → (∀ i, R4Kind (g i)) →
    APTest J k L (r4X H (r3N H P p t))
      (r3LongSide H (P+2) p univ t f g * r3ShortSide H (P+2) p t g)
      (((H:ℝ)/(Real.log H)^A)/2)

def APCommon : Prop :=
  DirichletGRH → ∀ J P A : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k → APCommonAt J P A k L

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/APBeta.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# The high smooth part of the convolution in the moving progression

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 007, 009 and 010,
commit ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).

For every target L up to the dyadic endpoint H the argument L − n
is positive and injective on the interval from 1 to L excluding L.
The two divisor moments are bounded on the same interval up to H.
This gives a single threshold that works for all targets at once.
-/

noncomputable section
namespace FIGold
open Finset Filter Goldbach.Dyadic2k.HighModulus
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem ap_divisorPower_total_bound {X : ℕ} (hX : 0 < X) (J : ℕ) :
    (∑ r ∈ Ioc 0 X, (r.divisors.card : ℝ) ^ J) ≤ (X : ℝ) * (1 + Real.log X) ^ (2 ^ J - 1) := by
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  simpa only [fouvryTau_two, Nat.floor_natCast] using sum_fouvryTau_pow_le_real (k := 2) (by decide) J hX'

private theorem ap_shiftArgument_of_congruence {n H q : ℕ} (h : n ≡ H [MOD q]) :
    q ∣ ablShiftedDivisorArgument H n := by
  obtain ⟨k, hk⟩ := dvd_neg.mpr (Nat.modEq_iff_dvd.mp h)
  refine ⟨k.natAbs, ?_⟩
  simpa only [ablShiftedDivisorArgument, neg_sub, Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hk

private theorem ap_fourth_norm_highSmoothCongruence_le {P : Finset ℕ} {H D : ℕ} (hH : 0 < H) (hD : D ≤ H)
    (u : ℕ) (hu : u ≤ H) (Y : ℝ) (I R : Finset ℕ) (hI : I ⊆ Ioo 0 u) (hR : R ⊆ ablHighSmoothModuli P D Y)
    (c b : ℕ → ℂ) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (J K : ℕ)
    (hc : ∀ r ∈ R, ‖c r‖ ≤ C * (r.divisors.card : ℝ) ^ J)
    (hb : ∀ n ∈ I, ‖b n‖ ≤ M * (n.divisors.card : ℝ) ^ K) :
    ‖∑ r ∈ R, c r * ∑ n ∈ I.filter (fun n => n ≡ u [MOD r]), b n‖ ^ 4 ≤
      (C * M) ^ 4 * 2 * (H : ℝ) ^ 4 * ablHighSmoothReciprocalMass P H Y ^ 2 *
        (1 + Real.log (H : ℝ)) ^ ((2 ^ (4 * K) - 1) + (2 ^ (4 * (J + 1)) - 1)) := by
  classical
  let Δ := ablShiftedDivisorArgument u
  let T := I.filter (fun n => Δ n ∈ ablHighSmoothModuli P H Y)
  let f (n : ℕ) : ℝ := (n.divisors.card : ℝ) ^ K * ((Δ n).divisors.card : ℝ) ^ (J + 1)
  have hΔ (n : ℕ) (hn : n ∈ I) : Δ n ∈ Ioc 0 H := by
    obtain ⟨hn₁, hnH⟩ := mem_Ioo.mp (hI hn)
    dsimp only [Δ, ablShiftedDivisorArgument]
    exact mem_Ioc.mpr (by omega)
  have hrare (n r : ℕ) (hn : n ∈ I) (hr : r ∈ R) (he : n ≡ u [MOD r]) : n ∈ T := by
    obtain ⟨_, d, hd, hdr⟩ := mem_filter.mp (hR hr)
    obtain ⟨hdI, hdf, hdY⟩ := mem_filter.mp hd
    have hdH : d ∈ Ioc 0 H := Ioc_subset_Ioc_right hD hdI
    exact mem_filter.mpr ⟨hn, mem_filter.mpr ⟨hΔ n hn, d,
      mem_filter.mpr ⟨hdH, hdf, hdY⟩, hdr.trans (ap_shiftArgument_of_congruence he)⟩⟩
  have hNorm : ‖∑ r ∈ R, c r * ∑ n ∈ I.filter (fun n => n ≡ u [MOD r]), b n‖ ≤
      (C * M) * ∑ n ∈ T, f n := by
    simp only [sum_filter, mul_sum]
    refine (norm_sum_le _ _).trans ?_
    have hSum : (∑ r ∈ R, ‖∑ n ∈ I, c r * if n ≡ u [MOD r] then b n else 0‖) ≤
        ∑ r ∈ R, ∑ n ∈ I, if n ≡ u [MOD r] then ‖c r‖ * ‖b n‖ else 0 := by
      refine sum_le_sum fun r _ => (norm_sum_le _ _).trans_eq (sum_congr rfl fun n _ => ?_)
      split_ifs <;> simp
    refine hSum.trans ?_
    rw [sum_comm, sum_filter]
    refine sum_le_sum fun n hn => ?_
    let U := R.filter (fun r => n ≡ u [MOD r])
    have hU : U ⊆ (Δ n).divisors := fun r hr => Nat.mem_divisors.mpr
      ⟨ap_shiftArgument_of_congruence (mem_filter.mp hr).2, (mem_Ioc.mp (hΔ n hn)).1.ne'⟩
    rw [← sum_filter]
    change (∑ r ∈ U, ‖c r‖ * ‖b n‖) ≤ if Δ n ∈ ablHighSmoothModuli P H Y then (C * M) * f n else 0
    by_cases ht : Δ n ∈ ablHighSmoothModuli P H Y
    · rw [ite_eq_left ht]
      calc
        _ ≤ ∑ _ ∈ U, (C * ((Δ n).divisors.card : ℝ) ^ J) * (M * (n.divisors.card : ℝ) ^ K) := by
          refine sum_le_sum fun r hr => mul_le_mul ?_ (hb n hn) (norm_nonneg _) (by positivity)
          refine (hc r (mem_filter.mp hr).1).trans (mul_le_mul_of_nonneg_left ?_ hC)
          apply pow_le_pow_left₀ (Nat.cast_nonneg _) _
          exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (mem_Ioc.mp (hΔ n hn)).1.ne'
            (Nat.dvd_of_mem_divisors (hU hr)))
        _ ≤ ((Δ n).divisors.card : ℝ) * ((C * ((Δ n).divisors.card : ℝ) ^ J) * (M * (n.divisors.card : ℝ) ^ K)) := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hU) (by positivity)
        _ = _ := by dsimp only [f]; rw [pow_succ]; ring
    · have he : U = ∅ := eq_empty_iff_forall_notMem.mpr fun r hr =>
        ht (mem_filter.mp (hrare n r hn (mem_filter.mp hr).1 (mem_filter.mp hr).2)).2
      rw [he, sum_empty, ite_eq_right ht]
  have hcard : (T.card : ℝ) ≤ (H : ℝ) * ablHighSmoothReciprocalMass P H Y := by
    have he : T.card ≤ (ablHighSmoothModuli P H Y).card := by
      refine card_le_card_of_injOn Δ (fun n hn => (mem_filter.mp hn).2) ?_
      intro n hn m hm he
      have hn₁ := (mem_Ioo.mp (hI (mem_filter.mp hn).1)).2
      have hm₁ := (mem_Ioo.mp (hI (mem_filter.mp hm).1)).2
      dsimp only [Δ, ablShiftedDivisorArgument] at he
      omega
    exact (show (T.card : ℝ) ≤ ((ablHighSmoothModuli P H Y).card : ℝ) by exact_mod_cast he).trans
      (abl_card_highSmoothModuli_le P H Y)
  have hf : 0 ≤ ∑ n ∈ T, f n := sum_nonneg fun _ _ => by dsimp only [f]; positivity
  refine (pow_le_pow_left₀ (norm_nonneg _) hNorm 4).trans ?_
  rw [mul_pow]
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hFirst := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hFirst
  have hFourth : (∑ n ∈ T, f n) ^ 4 ≤ ((T.card : ℝ) * ∑ n ∈ T, f n ^ 2) ^ 2 := by
    have ht := pow_le_pow_left₀ (sq_nonneg _) hFirst 2
    simpa only [← pow_mul] using ht
  refine hFourth.trans ?_
  rw [mul_pow]
  let U := (Ioc 0 H).erase u
  have hTU : T ⊆ U := by
    intro n hn
    obtain ⟨hn₀, hnH⟩ := mem_Ioo.mp (hI (mem_filter.mp hn).1)
    exact mem_erase.mpr ⟨hnH.ne, mem_Ioc.mpr ⟨hn₀, hnH.le.trans hu⟩⟩
  let L := 1 + Real.log (H : ℝ)
  have hSecond : (∑ n ∈ T, f n ^ 2) ^ 2 ≤
      ((H : ℝ) * L ^ (2 ^ (4 * K) - 1)) * (2 * ((H : ℝ) * L ^ (2 ^ (4 * (J + 1)) - 1))) := by
    have he := sum_mul_sq_le_sq_mul_sq T (fun n => (n.divisors.card : ℝ) ^ (2 * K))
      (fun n => ((Δ n).divisors.card : ℝ) ^ (2 * (J + 1)))
    have ht : (∑ n ∈ T, f n ^ 2) ^ 2 ≤
        (∑ n ∈ T, (n.divisors.card : ℝ) ^ (4 * K)) * ∑ n ∈ T, ((Δ n).divisors.card : ℝ) ^ (4 * (J + 1)) := by
      simpa only [f, mul_pow, ← pow_mul, Nat.mul_comm K 2, Nat.mul_comm (J + 1) 2,
        Nat.mul_right_comm 2 K 2, Nat.mul_right_comm 2 (J + 1) 2] using he
    apply ht.trans
    refine mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => by positivity) (by dsimp only [L]; positivity)
    · exact (sum_le_sum_of_subset_of_nonneg (hTU.trans (erase_subset _ _)) (fun _ _ _ => by positivity)).trans
        (ap_divisorPower_total_bound hH _)
    · exact (sum_le_sum_of_subset_of_nonneg hTU (fun _ _ _ => by positivity)).trans
        ((abl_sum_shifted_divisorPower_le hu _).trans
          (mul_le_mul_of_nonneg_left (ap_divisorPower_total_bound hH _) (by norm_num)))
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _) hSecond (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
  change _ = 2 * ((H : ℝ) ^ 4 * (ablHighSmoothReciprocalMass P H Y ^ 2 * L ^ _))
  rw [pow_add, mul_pow]
  ring

private theorem ap_pow_div_le_inv_of_add_le {x : ℝ} (hx : 1 ≤ x) {a b c : ℕ} (h : a + b ≤ c) :
    x ^ a / x ^ c ≤ (x ^ b)⁻¹ := by
  have hx₀ := zero_lt_one.trans_le hx
  rw [← one_div, div_le_div_iff₀ (pow_pos hx₀ _) (pow_pos hx₀ _), one_mul, ← pow_add]
  exact pow_le_pow_right₀ hx h

private theorem ap_norm_highSmoothPrincipal_sq_le {P : Finset ℕ} {D : ℕ} (hD : 0 < D)
    (Y : ℝ) (R : Finset ℕ) (hR : R ⊆ ablHighSmoothModuli P D Y) (c : ℕ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (J : ℕ) (hc : ∀ r ∈ R, ‖c r‖ ≤ C * (r.divisors.card : ℝ) ^ J) :
    ‖∑ r ∈ R, c r / (r.totient : ℂ)‖ ^ 2 ≤
      C ^ 2 * (ablHighSmoothReciprocalMass P D Y * (1 + Real.log (D : ℝ)) ^ (2 ^ (2 * (J + 1)) + 1)) := by
  have hNorm : ‖∑ r ∈ R, c r / (r.totient : ℂ)‖ ≤
      C * ∑ r ∈ ablHighSmoothModuli P D Y, (r.divisors.card : ℝ) ^ J / (r.totient : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ r ∈ R, C * ((r.divisors.card : ℝ) ^ J / (r.totient : ℝ)) := by
        refine sum_le_sum fun r hr => ?_
        rw [norm_div, Complex.norm_natCast, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hc r hr) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => by positivity)) hC
  refine (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (abl_sq_highSmoothModuli_totientPow_le hD Y J) (sq_nonneg _)

private theorem ap_eventually_removeHighSmooth_discrepancy {η : ℝ} (hη : 0 < η) (A J K V : ℕ) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ H : ℕ in atTop, ∀ D : ℕ, 0 < D → D ≤ H → ∀ u : ℕ, u ≤ H →
      let P := Nat.primesLE (ablRoughPrimeBound (H : ℝ))
      let Y := (H : ℝ) ^ η
      ∀ (I R : Finset ℕ) (c b : ℕ → ℂ) {C M : ℝ}, 0 ≤ C → 0 ≤ M →
      I ⊆ Ioo 0 u → R ⊆ ablHighSmoothModuli P D Y →
      (∀ r ∈ R, ‖c r‖ ≤ C * (r.divisors.card : ℝ) ^ J) →
      (∀ n ∈ I, ‖b n‖ ≤ (M * Real.log (H : ℝ) ^ V) * (n.divisors.card : ℝ) ^ K) →
      ‖∑ r ∈ R, c r * ((∑ n ∈ I.filter (fun n => n ≡ u [MOD r]), b n) - ((H : ℕ) : ℂ) / (r.totient : ℂ))‖ ≤
        F * C * (M + 1) * (H : ℝ) / Real.log (H : ℝ) ^ A := by
  let E₁ : ℕ := (2 ^ (4 * K) - 1) + (2 ^ (4 * (J + 1)) - 1)
  let E₂ : ℕ := 2 ^ (2 * (J + 1)) + 1
  let U : ℕ := E₁ + E₂ + 4 * (A + V) + 1
  let F₁ : ℝ := 2 ^ (E₁ + 1)
  let F₂ : ℝ := 2 ^ E₂
  have hF₁ : 1 ≤ F₁ := one_le_pow₀ (by norm_num)
  have hF₂ : 1 ≤ F₂ := one_le_pow₀ (by norm_num)
  refine ⟨F₁ + F₂, by linarith, ?_⟩
  have hcast : Tendsto (fun H : ℕ => (H : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually (abl_eventually_highSmoothReciprocalMass_le hη U),
    (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1] with H hTail hL D hD hDH u hu
  dsimp only
  intro I R c b C M hC hM hI hR hc hb
  let P := Nat.primesLE (ablRoughPrimeBound (H : ℝ))
  let Y := (H : ℝ) ^ η
  let L := Real.log (H : ℝ)
  let T (X : ℕ) : ℝ := ablHighSmoothReciprocalMass P X Y
  let W : ℂ := ∑ r ∈ R, c r * ∑ n ∈ I.filter (fun n => n ≡ u [MOD r]), b n
  let Z : ℂ := ∑ r ∈ R, c r / (r.totient : ℂ)
  have hH := hD.trans_le hDH
  change 1 ≤ L at hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hT (X : ℕ) : 0 ≤ T X := sum_nonneg fun _ _ => by positivity
  have hLD : 1 + Real.log (D : ℝ) ≤ 2 * L := by
    have hLog := Real.log_le_log (show (0 : ℝ) < D by exact_mod_cast hD) (show (D : ℝ) ≤ H by exact_mod_cast hDH)
    change 1 + Real.log (D : ℝ) ≤ 2 * Real.log (H : ℝ)
    linarith
  have hAP : ‖W‖ ≤ F₁ * C * M * (H : ℝ) / L ^ A := by
    have hFour := ap_fourth_norm_highSmoothCongruence_le hH hDH u hu Y I R hI hR c b hC
      (show 0 ≤ M * L ^ V by positivity) J K hc hb
    change ‖W‖ ^ 4 ≤ (C * (M * L ^ V)) ^ 4 * 2 * (H : ℝ) ^ 4 * (T H) ^ 2 * (1 + L) ^ E₁ at hFour
    have he : (L ^ V) ^ 4 * (T H) ^ 2 * (1 + L) ^ E₁ ≤ (2 : ℝ) ^ E₁ / L ^ (4 * A) := by
      calc
        _ ≤ (L ^ V) ^ 4 * ((L ^ U)⁻¹) ^ 2 * (2 * L) ^ E₁ := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hT H) (hTail H) _) (by positivity)) ?_
            (by positivity) (by positivity)
          exact pow_le_pow_left₀ (by linarith) (by linarith) _
        _ = (2 : ℝ) ^ E₁ * (L ^ (4 * V + E₁) / L ^ (2 * U)) := by
          rw [mul_pow (2 : ℝ), ← pow_mul, inv_pow, ← pow_mul, pow_add,
            Nat.mul_comm V 4, Nat.mul_comm U 2, div_eq_mul_inv]
          ring
        _ ≤ _ := by
          rw [show (2 : ℝ) ^ E₁ / L ^ (4 * A) = (2 : ℝ) ^ E₁ * (L ^ (4 * A))⁻¹ from div_eq_mul_inv _ _]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply ap_pow_div_le_inv_of_add_le hL
          calc
            _ = E₁ + 4 * (A + V) := by omega
            _ ≤ (E₁ + 4 * (A + V)) + (E₂ + 1) := Nat.le_add_right _ _
            _ = U := by dsimp only [U]; omega
            _ ≤ 2 * U := Nat.le_mul_of_pos_left U (by decide)
    have hFour' : ‖W‖ ^ 4 ≤ (F₁ * C * M * (H : ℝ) / L ^ A) ^ 4 := by
      calc
        _ ≤ (C * (M * L ^ V)) ^ 4 * 2 * (H : ℝ) ^ 4 * (T H) ^ 2 * (1 + L) ^ E₁ := hFour
        _ = (C * M * (H : ℝ)) ^ 4 * 2 * ((L ^ V) ^ 4 * (T H) ^ 2 * (1 + L) ^ E₁) := by ring
        _ ≤ (C * M * (H : ℝ)) ^ 4 * 2 * ((2 : ℝ) ^ E₁ / L ^ (4 * A)) :=
          mul_le_mul_of_nonneg_left he (by positivity)
        _ = F₁ * ((C * M * (H : ℝ) / L ^ A) ^ 4) := by
          dsimp only [F₁]
          rw [pow_succ, div_pow, ← pow_mul, Nat.mul_comm A 4]
          ring
        _ ≤ _ := by
          have hf : F₁ ≤ F₁ ^ 4 := by
            rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ]
            exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hF₁)
          have hEq : (F₁ * C * M * (H : ℝ) / L ^ A) ^ 4 = F₁ ^ 4 * (C * M * (H : ℝ) / L ^ A) ^ 4 := by ring
          rw [hEq]
          exact mul_le_mul_of_nonneg_right hf (by positivity)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    apply (sq_le_sq₀ (sq_nonneg _) (sq_nonneg _)).mp
    simpa only [← pow_mul] using hFour'
  have hPr : ‖Z‖ ≤ F₂ * C / L ^ A := by
    have hSq := ap_norm_highSmoothPrincipal_sq_le hD Y R hR c hC J hc
    change ‖Z‖ ^ 2 ≤ C ^ 2 * (T D * (1 + Real.log (D : ℝ)) ^ E₂) at hSq
    have he : T D * (1 + Real.log (D : ℝ)) ^ E₂ ≤ (2 : ℝ) ^ E₂ / L ^ (2 * A) := by
      calc
        _ ≤ ((L ^ U)⁻¹) * (2 * L) ^ E₂ := mul_le_mul (hTail D)
          (pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg D]) hLD _) (by positivity) (by positivity)
        _ = (2 : ℝ) ^ E₂ * (L ^ E₂ / L ^ U) := by rw [mul_pow, div_eq_mul_inv]; ring
        _ ≤ _ := by
          rw [show (2 : ℝ) ^ E₂ / L ^ (2 * A) = (2 : ℝ) ^ E₂ * (L ^ (2 * A))⁻¹ from div_eq_mul_inv _ _]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply ap_pow_div_le_inv_of_add_le hL
          dsimp only [U]
          omega
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      _ ≤ C ^ 2 * ((2 : ℝ) ^ E₂ / L ^ (2 * A)) := hSq.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
      _ = F₂ * (C / L ^ A) ^ 2 := by dsimp only [F₂]; rw [div_pow, ← pow_mul, Nat.mul_comm A 2]; ring
      _ ≤ _ := by
        rw [show (F₂ * C / L ^ A) ^ 2 = F₂ ^ 2 * (C / L ^ A) ^ 2 by ring, pow_two F₂]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hF₂) hF₂) (sq_nonneg _)
  have he : (∑ r ∈ R, c r * ((∑ n ∈ I.filter (fun n => n ≡ u [MOD r]), b n) - ((H : ℕ) : ℂ) / (r.totient : ℂ))) =
      W - ((H : ℕ) : ℂ) * Z := by
    simp only [W, Z, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun r _ => by ring
  rw [he]
  calc
    _ ≤ ‖W‖ + (H : ℝ) * ‖Z‖ := by simpa only [norm_mul, Complex.norm_natCast] using norm_sub_le W (((H : ℕ) : ℂ) * Z)
    _ ≤ F₁ * C * M * (H : ℝ) / L ^ A + (H : ℝ) * (F₂ * C / L ^ A) := add_le_add hAP (mul_le_mul_of_nonneg_left hPr (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [← mul_div_assoc, ← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h1 : F₁ * C * M * (H : ℝ) ≤ F₁ * C * (M + 1) * (H : ℝ) := by gcongr; linarith
      have h2 : (H : ℝ) * (F₂ * C) ≤ F₂ * C * (M + 1) * (H : ℝ) := by
        rw [mul_comm (H : ℝ)]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by linarith)) (Nat.cast_nonneg _)
      exact (add_le_add h1 h2).trans_eq (by ring)

private theorem ap_eventually_norm_centeredSmoothTail_le
    {η ε C M : ℝ} (hη : 0 < η) (hε : 0 < ε) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (J K V S : ℕ) :
    ∀ᶠ a : ℕ in atTop, ∀ D : ℕ, 0 < D → D ≤ a → ∀ u : ℕ, u ≤ a →
      ∀ (I R : Finset ℕ) (c b : ℕ → ℂ),
      I ⊆ Ioo 0 u → R ⊆ ablHighSmoothModuli (Nat.primesLE (ablRoughPrimeBound (a : ℝ))) D ((a : ℝ) ^ η) →
      (∀ r ∈ R, ‖c r‖ ≤ C * (r.divisors.card : ℝ) ^ J) →
      (∀ n ∈ I, ‖b n‖ ≤ (M * Real.log (a : ℝ) ^ V) * (n.divisors.card : ℝ) ^ K) →
      ‖∑ r ∈ R, c r * ∑ n ∈ I, b n * ablDispersionRowDiscrepancy u n r‖ ≤
        ε * (a : ℝ) / Real.log (a : ℝ) ^ S := by
  let E := 2 ^ K - 1
  let A := S + 1 + (V + E)
  obtain ⟨F,hF,hMain⟩ := ap_eventually_removeHighSmooth_discrepancy hη A J K V
  let C₀ := F * C * (M + 2 + M * (2 : ℝ) ^ E)
  have hc₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun a : ℕ => (a : ℝ)) atTop atTop)
  filter_upwards [hMain,hLog.eventually_ge_atTop (max (1 : ℝ) (C₀ / ε))]
    with a hMain hL aD hD hDa u hu I R c b hI hR hc hb
  let L := Real.log (a : ℝ)
  let X : ℝ := a
  let c₁ (r : ℕ) : ℂ := (‖c r‖ : ℂ)
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hX₀ : 0 < X := by dsimp only [X]; exact_mod_cast hD.trans_le hDa
  have hR₀ (r : ℕ) (hr : r ∈ R) : 0 < r := (mem_Ioc.mp (mem_filter.mp (hR hr)).1).1
  have hTot (r : ℕ) (hr : r ∈ R) : (0 : ℝ) < r.totient := by
    exact_mod_cast Nat.totient_pos.mpr (hR₀ r hr)
  have hAUX : ‖∑ r ∈ R, c₁ r * ((∑ n ∈ (∅ : Finset ℕ).filter (fun n => n ≡ u [MOD r]), (0 : ℂ)) -
      (a : ℂ) / (r.totient : ℂ))‖ ≤ F * C * (0 + 1) * X / L ^ A := by
    apply hMain aD hD hDa u hu ∅ R c₁ (fun _ => 0) hC (show (0 : ℝ) ≤ 0 from le_rfl) (empty_subset _) hR
    · intro r hr
      simpa only [c₁,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] using hc r hr
    · intro n hn
      simp at hn
  have hCost : ∑ r ∈ R, ‖c r‖ / (r.totient : ℝ) ≤ F * C / L ^ A := by
    have e : (∑ r ∈ R, c₁ r * ((∑ n ∈ (∅ : Finset ℕ).filter (fun n => n ≡ u [MOD r]), (0 : ℂ)) -
        (a : ℂ) / (r.totient : ℂ))) =
        -((X * ∑ r ∈ R, ‖c r‖ / (r.totient : ℝ) : ℝ) : ℂ) := by
      simp only [c₁,filter_empty,sum_empty,zero_sub,mul_neg,sum_neg_distrib,Complex.ofReal_mul,Complex.ofReal_sum,
        Complex.ofReal_div,Complex.ofReal_natCast,X,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    rw [e,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity),zero_add,mul_one] at hAUX
    apply (le_of_mul_le_mul_left ?_ hX₀)
    refine hAUX.trans_eq ?_
    ring
  let Csum : ℂ := ∑ r ∈ R, c r * ∑ n ∈ I.filter (fun n => n ≡ u [MOD r]), b n
  let Psum : ℂ := ∑ r ∈ R, c r * ((a : ℂ) / (r.totient : ℂ))
  let Bare : ℂ := ∑ r ∈ R, c r * ((∑ n ∈ I.filter (fun n => n.Coprime r), b n) / (r.totient : ℂ))
  have hDiff : ‖Csum - Psum‖ ≤ F * C * (M + 1) * X / L ^ A := by
    simpa only [Csum,Psum,X,L,sum_sub_distrib,mul_sub] using
      hMain aD hD hDa u hu I R c b hC hM hI hR hc hb
  have hP : ‖Psum‖ ≤ X * (F * C / L ^ A) := by
    calc
      _ ≤ ∑ r ∈ R, ‖c r‖ * (X / (r.totient : ℝ)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
        simp only [norm_mul,norm_div,Complex.norm_natCast,X,le_refl]
      _ = X * ∑ r ∈ R, ‖c r‖ / (r.totient : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCost hX₀.le
  have hB : (∑ n ∈ I, ‖b n‖) ≤ M * (2 : ℝ) ^ E * X * L ^ (V + E) := by
    have hI' : I ⊆ Ioc 0 a := fun n hn => mem_Ioc.mpr ⟨(mem_Ioo.mp (hI hn)).1,(mem_Ioo.mp (hI hn)).2.le.trans hu⟩
    have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a from hD.trans_le hDa)
    have ht : (∑ n ∈ Ioc 0 a, (n.divisors.card : ℝ) ^ K) ≤ X * (1 + L) ^ E := by
      simpa only [X,L,E,fouvryTau_two,Nat.floor_natCast] using sum_fouvryTau_pow_le_real (k := 2) (by decide) K ha₁
    calc
      _ ≤ ∑ n ∈ I, (M * L ^ V) * (n.divisors.card : ℝ) ^ K := sum_le_sum hb
      _ = (M * L ^ V) * ∑ n ∈ I, (n.divisors.card : ℝ) ^ K := (mul_sum _ _ _).symm
      _ ≤ (M * L ^ V) * (X * (1 + L) ^ E) :=
        mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hI' (by intros; positivity)).trans ht) (by positivity)
      _ ≤ (M * L ^ V) * (X * (2 * L) ^ E) := by gcongr; linarith only [hL₁]
      _ = _ := by rw [mul_pow,pow_add]; ring
  have hBare : ‖Bare‖ ≤ (M * (2 : ℝ) ^ E * X * L ^ (V + E)) * (F * C / L ^ A) := by
    calc
      _ ≤ ∑ r ∈ R, (M * (2 : ℝ) ^ E * X * L ^ (V + E)) * (‖c r‖ / (r.totient : ℝ)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
        rw [norm_mul,norm_div,Complex.norm_natCast]
        have h := (norm_sum_le (I.filter (fun n => n.Coprime r)) b).trans
          ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)).trans hB)
        exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (hTot r hr).le) (norm_nonneg _)).trans_eq (by ring)
      _ = _ * (∑ r ∈ R, ‖c r‖ / (r.totient : ℝ)) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hCost (by positivity)
  have hEq : (∑ r ∈ R, c r * ∑ n ∈ I, b n * ablDispersionRowDiscrepancy u n r) = Csum - Bare := by
    simp only [Csum,Bare,ablDispersionRowDiscrepancy,sum_filter,mul_sub,sum_sub_distrib,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
      div_eq_mul_inv,sum_mul]
  rw [hEq]
  have hPow : L ^ (S + 1) ≤ L ^ A := pow_le_pow_right₀ hL₁ (Nat.le_add_right _ _)
  have hOne : X / L ^ A ≤ X / L ^ (S + 1) := div_le_div_of_nonneg_left hX₀.le (pow_pos hL₀ _) hPow
  have hDen : L ^ A = L ^ (S + 1) * L ^ (V + E) := by simp only [A,pow_add]
  calc
    _ ≤ (‖Csum - Psum‖ + ‖Psum‖) + ‖Bare‖ := by
      have h : ‖Csum‖ ≤ ‖Csum - Psum‖ + ‖Psum‖ := by
        simpa only [sub_add_cancel] using (norm_add_le (Csum - Psum) Psum)
      exact (norm_sub_le _ _).trans (add_le_add h le_rfl)
    _ ≤ (F * C * (M + 1) * X / L ^ A + X * (F * C / L ^ A)) +
          ((M * (2 : ℝ) ^ E * X * L ^ (V + E)) * (F * C / L ^ A)) := add_le_add (add_le_add hDiff hP) hBare
    _ = F * C * (M + 2) * (X / L ^ A) + F * C * (M * (2 : ℝ) ^ E) * (X / L ^ (S + 1)) := by
      rw [hDen]
      field_simp [(pow_pos hL₀ (V + E)).ne',(pow_pos hL₀ (S + 1)).ne']
      ring
    _ ≤ F * C * (M + 2) * (X / L ^ (S + 1)) + F * C * (M * (2 : ℝ) ^ E) * (X / L ^ (S + 1)) := add_le_add (mul_le_mul_of_nonneg_left hOne (by positivity)) le_rfl
    _ = (C₀ / L) * X / L ^ S := by dsimp only [C₀]; rw [pow_succ]; ring
    _ ≤ _ := by
      have hLC : C₀ / ε ≤ L := (le_max_right _ _).trans hL
      have h := (div_le_iff₀ hL₀).2 (((div_le_iff₀ hε).1 hLC).trans_eq (mul_comm _ _))
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hX₀.le) (by positivity)

theorem ap_beta_tail (J K V A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ L : ℕ, Even L → H ≤ 2 * L → L ≤ H →
      ∀ (f α β : ℕ → ℝ) (S : Finset ℕ),
      (∀ n ∈ Ico 1 H, |f n| ≤ Real.log (H : ℝ)^V * (n.divisors.card : ℝ)^K) →
      (∀ n : ℕ, |α n| ≤ (n.divisors.card : ℝ)^J ∧ |β n| ≤ (n.divisors.card : ℝ)^J) →
      |weightedError (S.filter fun r => r ∈ ablHighSmoothModuli (r3Primes H) H (r3Y H))
        (r3LargeConv H α β)
        (apSum L f)| ≤
          (H : ℝ) / Real.log (H : ℝ)^A := by
  filter_upwards [eventually_gt_atTop 0,
    ap_eventually_norm_centeredSmoothTail_le (show (0 : ℝ) < 1/1000000 by norm_num)
      zero_lt_one zero_le_one zero_le_one (J+J+1) K V A] with H hH ht L _ _ hLH f α β S hf hab
  let I := (Ico 1 L).filter Odd
  let R := (S.filter fun r => r ∈ ablHighSmoothModuli (r3Primes H) H (r3Y H)).filter
    (Nat.Coprime L)
  have hI : I ⊆ Ioo 0 L := fun _ hn => mem_Ioo.mpr (mem_Ico.mp (mem_filter.mp hn).1)
  have hR : R ⊆ ablHighSmoothModuli (r3Primes H) H (r3Y H) :=
    fun r hr => (mem_filter.mp (mem_filter.mp hr).1).2
  have hc (r : ℕ) (hr : r ∈ R) :
      ‖(r3LargeConv H α β r : ℂ)‖ ≤ 1 * (r.divisors.card : ℝ) ^ (J+J+1) := by
    have hr₀ := (mem_Ioc.mp (mem_filter.mp (hR hr)).1).1
    rw [Complex.norm_real, Real.norm_eq_abs]
    simpa only [r3LargeConv, one_mul] using
      abl_abs_largeSmoothWeightedConvolution_le (P := (r3Primes H : Set ℕ)) (Y := r3Y H)
        (J := J) (K := J) hr₀ α β zero_le_one zero_le_one
        (fun q => by simpa only [one_mul] using (hab q).1)
        (fun q => by simpa only [one_mul] using (hab q).2)
  have hb (n : ℕ) (hn : n ∈ I) :
      ‖(f n : ℂ)‖ ≤ (1 * Real.log (H : ℝ)^V) * (n.divisors.card : ℝ)^K := by
    simpa only [one_mul, Complex.norm_real, Real.norm_eq_abs] using
      hf n (Ico_subset_Ico_right hLH (mem_filter.mp hn).1)
  have h := ht H hH le_rfl L hLH I R (fun r => (r3LargeConv H α β r : ℂ)) (fun n => (f n : ℂ))
    hI hR hc hb
  have h' : |weightedError R (r3LargeConv H α β)
      (fun r => ∑ n ∈ I, f n * hbKernel L r n)| ≤ (H : ℝ) / Real.log (H : ℝ)^A := by
    simpa only [weightedError, ← r3_hbKernel_cast, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, one_mul] using h
  refine le_trans (le_of_eq (congrArg abs ?_)) h'
  unfold weightedError R apSum
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : Nat.Coprime L r
  · rw [ite_eq_left hr]
    apply congrArg (fun x => r3LargeConv H α β r * x)
    refine sum_congr rfl fun n _ => ?_
    rw [apKernel, ite_eq_left hr]
  · simp [apKernel, hr]

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/APCommon.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Reduction of the retained weights to the common bilinear test

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 009–011,
commit ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).

The cut for the factors stops at 53/100. The mesh and all loss factors
use the same dyadic endpoint H for the whole block. The retained cells
are selected using the actual endpoint L, as are the progression sums.
-/

noncomputable section
namespace FIGold
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

/-- A product cut and a test that covers every required pair of factors. -/
def APOneTest (J k : ℕ) (piece : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ x : ℝ, 332/1000 ≤ x ∧ x ≤ 53/100 ∧ ∀ α β : ℕ → ℝ,
    APFactor J k x α β →
    ∃ (S : Finset (ℕ × ℕ)) (s t : ℕ → ℕ),
      S ⊆ hbPairs (hbD k) ∧
      (∀ p ∈ hbPairs (hbD k), hbT k < p.1*p.2 → p ∈ S) ∧
      (∀ b : ℕ, 0 < b → b = s b * t b) ∧
      ∀ u v : ℕ → ℂ, (∀ a, ‖u a‖ ≤ 1) → (∀ a, ‖v a‖ ≤ 1) →
        ‖hbTest S s t piece α (r3SmallBeta (2^k) β) u v‖ ≤ C

theorem ap_one_piece (J K V A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
      ∀ (f c : ℕ → ℝ) (C : ℝ),
      (∀ n ∈ Ico 1 (2^k), |f n| ≤ Real.log ((2^k:ℕ):ℝ)^V * (n.divisors.card:ℝ)^K) →
      APSplit J k c → 0 ≤ C →
      APOneTest J k (apSum L f) C →
      |weightedError (highModuliAbove (49999/100000) k) c
        (apSum L f)| ≤
        hbCost J k C + (1+(k:ℝ))^J * (((2^k:ℕ):ℝ)/Real.log ((2^k:ℕ):ℝ)^A) := by
  have hpow : Tendsto (fun k : ℕ => 2^k : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hpow.eventually (ap_beta_tail J K V A)] with k hk L he hHL hLH f c C hf hc hC ht
  obtain ⟨hT,hTD,hsub⟩ := hb_modulus_ranges k
  obtain ⟨x,hx,hx',h⟩ := ht
  obtain ⟨N,b,α,β,hb,hm,hn,hs⟩ := hc x hx hx'
  have hp : 1 ≤ productCutoffModulus (hbT k) 2 (hbD k) := by
    unfold productCutoffModulus
    exact Nat.succ_le_of_lt (by positivity)
  have hh := Real.log_nonneg (show (1 : ℝ) ≤ (productCutoffModulus (hbT k) 2 (hbD k) : ℝ)
    by exact_mod_cast hp)
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ ((2^k:ℕ):ℝ) by
    exact_mod_cast (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2)))
  have hsub' := r3_moduli_le k
  unfold hbCost
  rw [← mul_add]
  refine abs_weightedError_le_of_factorization (b := b) (α := α) (β := β)
    (fun r hr => hs r (hsub hr)) hb (by positivity) ?_
  intro i
  obtain ⟨S,s,t,hS,hkeep,hst,htest⟩ := h (α i) (β i) ⟨hm i,hn i⟩
  rw [r3_beta_split hsub']
  exact (abs_add_le _ _).trans (add_le_add
    (hb_remove_lower hT hTD S hS hkeep s t hst _ (α i) (r3SmallBeta (2^k) (β i)) hC htest)
    (hk L he hHL hLH f (α i) (β i) _ hf (hm i)))

variable {α : Type}

/-- The lower cutoff controls the grid loss. The upper cutoff keeps
every product in the cell below the target L. -/
def apKeep (H L P d : ℕ) (x : R3Tiles α) : Finset α :=
  x.cells.filter (fun i => (H:ℝ) / (Real.log H)^P ≤ 2*x.base i ∧
    (1+r3Rho H (P+2))^d*x.base i < L)

def apRetained (H L P d : ℕ) (x : R3Tiles α) (n : ℕ) : ℝ :=
  ∑ i ∈ apKeep H L P d x, x.wt i n

private theorem ap_retained_mass {H L P b d : ℕ} {x : R3Tiles α} {B : ArithmeticFunction ℝ}
    (hc : R3Cover H (P+2) b d (Real.log H) B x) {n : ℕ} (hn : n ∈ Ico 1 H) :
    |apRetained H L P d x n| ≤ Real.log H * (n.divisors.card:ℝ)^b := by
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans
      (hc.mass n hn))

/-- Outside the grid walls, the additional distance to L suffices
to keep every nonzero cell in the sum. -/
theorem ap_kept_valid {H L P b d : ℕ} {x : R3Tiles α} {B : ArithmeticFunction ℝ}
    (hLH : L ≤ H) (hc : R3Cover H (P+2) b d (Real.log H) B x) (hd : d ≤ 8)
    (hw : ((r3Walls H (P+2)).card:ℝ) ≤ (H:ℝ)/(Real.log H)^P)
    (hmesh : (1+r3Rho H (P+2))^8 ≤ 2 ∧
      (1+r3Rho H (P+2))^8 ≤ 1+(Real.log H ^ P)⁻¹) :
    APValid H L P b B (apRetained H L P d x) := by
  refine ⟨fun _ hn => ap_retained_mass hc hn,r3Walls H (P+2),hw,?_⟩
  intro n hn _ hcore hu hs
  unfold apRetained
  have hnH : n ∈ Ico 1 H := Ico_subset_Ico_right hLH hn
  rw [← hc.agree n hnH hs]
  refine sum_subset (filter_subset _ _) fun i hi hbad => ?_
  by_contra hne
  obtain ⟨ha,hb,hd'⟩ := hc.band i hi n hne
  have ha₀ := zero_lt_one.trans_le ha
  have hl := Real.log_natCast_nonneg H
  have hr : 0 ≤ r3Rho H (P+2) := by unfold r3Rho; positivity
  have hz := pow_le_pow_right₀ (show 1 ≤ 1+r3Rho H (P+2) by linarith) hd
  have hm := hcore.1
  have hnH' := (mem_Ico.mp hnH).2
  rw [Nat.cast_sub (mem_Ico.mp hn).2.le, div_eq_mul_inv] at hu
  refine hbad (mem_filter.mpr ⟨hi,hm.le.trans (hd'.trans
    (mul_le_mul_of_nonneg_right (hz.trans hmesh.1) ha₀.le)),?_⟩)
  calc
    _ ≤ (1+(Real.log H ^ P)⁻¹)*(n:ℝ) := mul_le_mul (hz.trans hmesh.2) hb ha₀.le (by positivity)
    _ = (n:ℝ) + n*(Real.log H ^ P)⁻¹ := by ring
    _ ≤ (n:ℝ) + H*(Real.log H ^ P)⁻¹ := by gcongr
    _ < L := by linarith only [hu]

private theorem ap_groupable {H L P d : ℕ} {x : R3Tiles α} (hLH : L ≤ H)
    {i : α} (hi : i ∈ apKeep H L P d x)
    (hn : ∃ n ∈ (Ico 1 L).filter Odd, x.wt i n ≠ 0) :
    i ∈ r3Keep H P d x ∧ ∃ n ∈ (Ico 1 H).filter Odd, x.wt i n ≠ 0 := by
  obtain ⟨hc, hl, hu⟩ := mem_filter.mp hi
  obtain ⟨n, hm, hne⟩ := hn
  refine ⟨mem_filter.mpr ⟨hc, hl, hu.trans_le (Nat.cast_le.mpr hLH)⟩, n, ?_, hne⟩
  exact filter_subset_filter _ (Ico_subset_Ico_right hLH) hm

/-- A uniform single-piece estimate on all retained, nonzero cells. -/
def APLocal (b d : ℕ) (X : ℕ → ℕ → R3Tiles α) : Prop :=
  DirichletGRH → ∀ J : ℕ, ∀ᶠ k : ℕ in atTop,
    let H : ℕ := 2^k
    let P := r3Power J b
    let x := X H (P+2)
    ∀ L : ℕ, Even L → H ≤ 2 * L → L ≤ H →
    ∀ i ∈ apKeep H L P d x, (∃ n ∈ (Ico 1 L).filter Odd, x.wt i n ≠ 0) →
      APOneTest J k (fun r => apCentered L r (x.wt i))
        ((H:ℝ)/(Real.log H)^r3TestLoss J b d)

private theorem ap_cost_pos (J k : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ hbCost J k C := by
  have hp : 1 ≤ productCutoffModulus (hbT k) 2 (hbD k) := by
    unfold productCutoffModulus
    exact Nat.succ_le_of_lt (by positivity)
  have hh := Real.log_nonneg (show (1:ℝ) ≤ (productCutoffModulus (hbT k) 2 (hbD k) : ℝ)
    by exact_mod_cast hp)
  unfold hbCost; positivity

private theorem apSum_retained (H L P d : ℕ) (x : R3Tiles α) (r : ℕ) :
    apSum L (apRetained H L P d x) r = ∑ i ∈ apKeep H L P d x, apCentered L r (x.wt i) := by
  simp only [apSum,apRetained,sum_mul,apCentered]
  rw [sum_comm]

private theorem ap_sum_pieces {S : Finset ℕ} {H L P d : ℕ} {x : R3Tiles α} {c : ℕ → ℝ}
    {C : ℝ} (h : ∀ i ∈ apKeep H L P d x,
      |weightedError S c (fun r => apCentered L r (x.wt i))| ≤ C) :
    |weightedError S c (apSum L (apRetained H L P d x))| ≤ ((apKeep H L P d x).card:ℝ)*C := by
  have he : weightedError S c (apSum L (apRetained H L P d x)) =
      ∑ i ∈ apKeep H L P d x, weightedError S c (fun r => apCentered L r (x.wt i)) := by
    simp only [weightedError,apSum_retained,mul_sum]
    rw [sum_comm]
  rw [he]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem ap_reduced_of_local {b d : ℕ} {B : ℕ → ArithmeticFunction ℝ}
    {X : ℕ → ℕ → R3Tiles α} (hd : d ≤ 8)
    (hc : ∀ {H : ℕ}, 1 < H → ∀ W : ℕ, R3Cover H W b d (Real.log H) (B H) (X H W))
    (hcount : ∀ H W : ℕ, (X H W).cells.card ≤ (r3Count H W)^d)
    (ht : APLocal b d X) : APReduced b B := by
  classical
  intro hg J ε he
  let P := r3Power J b
  let A := r3TestLoss J b d
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hp
  filter_upwards [ht hg J,ap_one_piece J b 1 A, r3_beta_budget_explicit J (r3GridLoss J b d) he,
    hp.eventually (r3_grid_width P),hp.eventually (r3_walls_card P),hp.eventually_gt_atTop 1,
    hlog.eventually_ge_atTop 3] with k htest hpiece hsum hwidth hw hH hl L heL hHL hLH
  let H := (2:ℕ)^k
  let x := X H (P+2)
  let W := Real.log H
  have hl' : 3 ≤ W := hl
  have hl₀ : 0 < W := by linarith
  have hcov := hc hH (P+2)
  refine ⟨apRetained H L P d x, ap_kept_valid hLH hcov hd hw hwidth,fun c hsplit => ?_⟩
  let C := (H:ℝ)/W^A
  let G := hbCost J k C + (1+(k:ℝ))^J*C
  have hC : 0 ≤ C := by unfold C; positivity
  have hG : 0 ≤ G := add_nonneg (ap_cost_pos J k hC) (by positivity)
  have hbound (i : α) (hi : i ∈ apKeep H L P d x) :
      |weightedError (highModuliAbove (49999/100000) k) c (fun r => apCentered L r (x.wt i))| ≤ G := by
    by_cases hne : ∃ n ∈ (Ico 1 L).filter Odd, x.wt i n ≠ 0
    · refine hpiece L heL hHL hLH (x.wt i) c C ?_ hsplit hC (htest L heL hHL hLH i hi hne)
      intro n hn
      rw [pow_one]
      exact r3_individual_mass hcov (mem_filter.mp hi).1 hn
    push Not at hne
    have hz (r : ℕ) : apCentered L r (x.wt i) = 0 :=
      sum_eq_zero fun n hn => by rw [hne n hn,zero_mul]
    simpa only [weightedError,hz,mul_zero,sum_const_zero,abs_zero] using hG
  have hcard : ((apKeep H L P d x).card:ℝ) ≤ W^(r3GridLoss J b d) := by
    have hc₁ : (apKeep H L P d x).card ≤ r3Count H (P+2)^d :=
      (card_filter_le _ _).trans (hcount _ _)
    have hc₂ : ((apKeep H L P d x).card:ℝ) ≤ (r3Count H (P+2):ℝ)^d := by exact_mod_cast hc₁
    exact hc₂.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (r3_count_le hl' (P+2)) d).trans_eq
      (pow_mul W (P+2+2) d).symm)
  exact (ap_sum_pieces hbound).trans ((mul_le_mul_of_nonneg_right hcard hG).trans hsum)

private theorem ap_mesh_add (H r : ℕ) (A B : ArithmeticFunction ℝ) :
    apCentered H r (A+B) = apCentered H r A + apCentered H r B := by
  simp only [apCentered, dyadicClosureGlobalAddApply, add_mul, sum_add_distrib]

/-- Both logarithmic terms use the same cut. The bound on the short side
puts this cut below 53/100. -/
theorem ap_joint {J k L : ℕ} {ν C : ℝ} {A B F : ArithmeticFunction ℝ}
    (hLH : L ≤ 2 ^ k) (hν : 333/1000 ≤ ν ∧ ν ≤ 1/2)
    (he : ∀ n ∈ Ioc 0 (2^k), F n = (A + B) n)
    (ha : APTest J k L (hbSplit ν) A (C/2)) (hb : APTest J k L (hbSplit ν) B (C/2)) :
    APOneTest J k (fun r => apCentered L r F) C := by
  obtain ⟨hl,_,hcut,_⟩ := hbSplit_admissible (by linarith [hν.1]) hν.2
  have hu : hbSplit ν ≤ 53 / 100 := by linarith only [hcut, hν.2]
  refine ⟨_,hl,hu,fun α β hf => ⟨r4Pairs k,r3S (2^k),r3T (2^k),filter_subset _ _,
    r4_all_required k,fun b h => (r3_factors (2^k) h).2.2.2.1.symm,?_⟩⟩
  intro u v hu hv
  let T (G : ArithmeticFunction ℝ) := hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k))
    (fun r => apCentered L r G) α (r3SmallBeta (2^k) β) u v
  have hsum (r : ℕ) : apCentered L r F = apCentered L r A + apCentered L r B := by
    rw [← ap_mesh_add]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp hn).1
    rw [he n (mem_Ioc.mpr ⟨h₁,h₂.le.trans hLH⟩)]
  have hT : T F = T A + T B := by
    simp only [T,hbTest,hsum,mul_add,Complex.ofReal_add,add_mul,sum_add_distrib]
  change ‖T F‖ ≤ C
  rw [hT]
  exact (norm_add_le _ _).trans ((add_le_add (ha α β hf u v hu hv)
    (hb α β hf u v hu hv)).trans_eq (add_halves C))

theorem ap_to_single {J P A k L d : ℕ} {p : Fin d → ℕ × ℕ}
    {t : Finset (Fin d)} {j : Fin d}
    (hLH : L ≤ 2 ^ k) (h : APCommonAt J P A k L) (hd : d = 2 ∨ d = 4)
    (hg : R3Grouping (2^k) P univ p t j)
    (hi : (1 + r3Rho (2^k) (P+2)) ^ (2 * (univ : Finset (Fin d)).card) *
      (∏ i ∈ univ, r3Size (2^k) (P+2) (p i)) < L)
    {w : (ℕ → ℝ) → Fin d → ℕ → ℝ}
    (hw : ∀ {f}, R4Kind f → ∀ i, R4Kind (w f i))
    {F : ArithmeticFunction ℝ}
    (he : R4Eq (2^k) F
      (r4Terms (2^k) (P+2) p (w r3Log) (w r3U) + r4Terms (2^k) (P+2) p (w r3U) (w r3Log))) :
    APOneTest J k (fun r => apCentered L r F)
      (((2^k:ℕ):ℝ)/(Real.log ((2^k:ℕ):ℝ))^A) := by
  have hl := hw (f := r3Log) (.inr (.inr rfl))
  have hu := hw (f := r3U) (.inl rfl)
  unfold r4Terms at he
  rw [r3_group_eq hg.sub,r3_group_eq hg.sub] at he
  exact ap_joint hLH hg.box.exponent he (h d hd p t j hg hi _ _ hl hu) (h d hd p t j hg hi _ _ hu hl)

theorem ap_local_two (h : APCommon) : APLocal 1 4 r3TwoTiles := by
  intro hg J
  let P := r3Power J 1
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J P (r3TestLoss J 1 4),hp.eventually (r3_two_grouping P),
    hp.eventually_gt_atTop 1] with k htest hgrp hH
  dsimp only
  intro L heL hHL hLH i hi hn
  obtain ⟨hi', hn'⟩ := ap_groupable hLH hi hn
  obtain ⟨t,j,ht⟩ := hgrp i hi' hn'
  have hbase : (∏ a, r3Size (2^k) (P+2) (r3TwoKeys i a)) = (r3TwoTiles (2^k) (P+2)).base i := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rfl
  refine ap_to_single (w := r4w₂) hLH (htest L heL hHL hLH) (.inl rfl) ht ?_ r4_kind₂
    (r4_two_sep hH (mem_filter.mp hi).1)
  rw [hbase, card_univ, Fintype.card_fin]
  exact (mem_filter.mp hi).2.2

theorem ap_local_four (h : APCommon) : APLocal 3 8 r3FourTiles := by
  intro hg J
  let P := r3Power J 3
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J P (r3TestLoss J 3 8),hp.eventually (r3_four_grouping P),
    hp.eventually_gt_atTop 1] with k htest hgrp hH
  dsimp only
  intro L heL hHL hLH i hi hn
  obtain ⟨hi', hn'⟩ := ap_groupable hLH hi hn
  obtain ⟨t,j,ht⟩ := hgrp i hi' hn'
  have hbase : (∏ a, r3Size (2^k) (P+2) (r3FourKeys i a)) = (r3FourTiles (2^k) (P+2)).base i := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rw [← mul_assoc]
    rfl
  refine ap_to_single (w := r4w₄) hLH (htest L heL hHL hLH) (.inr rfl) ht ?_ r4_kind₄
    (r4_four_sep hH (mem_filter.mp hi).1)
  rw [hbase, card_univ, Fintype.card_fin]
  exact (mem_filter.mp hi).2.2

/-- The common bilinear bound suffices for both retained products. -/
theorem ap_reduced_of_common (hc : APCommon) :
    APReduced 1 r3PairClean ∧ APReduced 3 r3QuadClean :=
  ⟨ap_reduced_of_local (by decide) r3_two_cover r3_two_card (ap_local_two hc),
    ap_reduced_of_local (by decide) r3_four_cover r3_four_card (ap_local_four hc)⟩

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/MoveCosts.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Variance terms for the moving residue

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 011-012
(Apache-2.0). H is the scale and L is the actual even target.
-/

noncomputable section
namespace FIGold
open Finset Filter Goldbach.Dyadic2k.HighModulus

def qBand (L Q : ℕ) := (r4Band Q).filter (fun q => Nat.Coprime L q)

def dBand (H L D : ℕ) := (r4Ds H D).filter (fun d => Nat.Coprime L d)

def moveSum (H L N Q D : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :=
  ∑ q ∈ qBand L Q, ∑ d ∈ dBand H L D,
    ∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e), f q d e

def goodCost (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSum H L N Q D (fun q d e => (r5Pairs H N R q d e A ell (r5GoodJJ L M (q*d))).re)

def ppCost (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSum H L N Q D (fun q d e =>
    (r5Pairs H N R q d e A ell (fun _ _ => (r5PPerr M (q*d):ℂ))).re)

def badCost (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSum H L N Q D (fun q d e =>
    (r5Pairs H N R q d e A ell (r5BadJJ L M (q*d))).re)

def mixedCost (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSum H L N Q D (fun q d e =>
    (r5Pairs H N R q d e A ell (fun x _ => r5Mixed L M (q*d) x)).re)

def ShortUnits (L : ℕ) (A : ℕ → ℝ) := ∀ n : ℕ, A n ≠ 0 → Nat.Coprime L n

def RightUnits (L : ℕ) (ell : ℕ → ℕ → ℂ) := ∀ d r : ℕ, ell d r ≠ 0 → Nat.Coprime L r

def Inside (L : ℕ) (B A : ℕ → ℝ) := ∀ n m : ℕ, A n ≠ 0 → B m ≠ 0 → m*n < L

def MoveBound (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℕ → ℂ) → ℝ) : Prop :=
  ∀ J P a : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
    ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
    ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → ShortUnits L A →
    ∀ Q D R : ℕ, R4Scale H (r4X H N) Q D R →
    (R:ℝ) ≤ (H:ℝ)^(53/100-r4X H N) →
    ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell → RightUnits L ell →
    f H L M N Q D R A ell ≤ r4V0 H M N Q D a

def moveForm (H L Q D R : ℕ) (γ ell : ℕ → ℕ → ℂ) (piece : ℕ → ℝ) : ℂ :=
  ∑ q ∈ qBand L Q, ∑ d ∈ dBand H L D, ∑ r ∈ r4Rs H R,
    γ q d * ell d r * (piece (q*(d*r)) : ℂ)

def trim (L : ℕ) (A : ℕ → ℝ) (n : ℕ) : ℝ := if Nat.Coprime L n then A n else 0

def MoveWAt (J P a k L : ℕ) (Good : R4Condition) : Prop :=
  let H : ℕ := 2^k
  ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → Inside L B A → Good H N A →
    ∀ Q D R : ℕ, R4Scale H (r4X H N) Q D R →
    (R:ℝ) ≤ (H:ℝ)^(53/100-r4X H N) →
    ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D H γ → R4Lambda J D R H ell → RightUnits L ell →
    ‖moveForm H L Q D R γ ell (r4Rect L M N B A)‖ ≤ (H:ℝ)/(Real.log H)^a

def MoveW : Prop :=
  DirichletGRH → ∀ J P a : ℕ, ∃ Good : R4Condition,
    R4Available Good ∧ ∀ᶠ k : ℕ in atTop,
      ∀ L : ℕ, Even L → 2^k ≤ 2*L → L ≤ 2^k → MoveWAt J P a k L Good

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/APRect.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# From moving residue rectangles to the common bilinear estimate

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 005,
006, 010 and 011 (Apache-2.0). The scale bounds use the top H of the
dyadic interval. The retained cell gives the sharper product cutoff
at L. Coprimality of the rightmost factor is imposed on its coefficient.
-/

noncomputable section
namespace FIGold
open Filter Finset ArithmeticFunction Goldbach.Dyadic2k.HighModulus
namespace Rect

private lemma factor {J k : ℕ} {x : ℝ} {α β : ℕ → ℝ} (h : APFactor J k x α β) :
    FactorPair J k x α β := by
  refine ⟨h.1, fun n => ⟨(h.2 n).1, fun hn => (h.2 n).2 ?_⟩⟩
  have hH : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast one_le_pow₀ (by decide : (1 : ℕ) ≤ 2)
  exact (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH
    (show (53 : ℝ) / 100 - x ≤ 14 / 25 - x by linarith))).trans_lt hn

private lemma rmax {k J : ℕ} {x : ℝ} {α β piece : ℕ → ℝ} {u v : ℕ → ℂ}
    {Q D R : ℕ} (h : APFactor J k x α β)
    (hn : r4Sum k (Q,D,R) piece α β u v ≠ 0) :
    (R : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (53 / 100 - x) := by
  unfold r4Sum hbTest at hn
  obtain ⟨p, hsl, hw⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hp, htag⟩ := mem_filter.mp hsl
  have hb := (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  have hh := (mem_Ioc.mp hb).1
  have hy : β p.2 ≠ 0 := by intro he; simp [r3SmallBeta, he] at hw
  obtain ⟨hd, _, ht, _, _⟩ := r3_factors (2^k) hh
  obtain ⟨_, h₆, _⟩ := r4_dyad_range ht
  simp only [r4Tag, Prod.mk.injEq] at htag
  rw [← htag.2.2]
  exact (Nat.cast_le.mpr ((h₆.trans (Nat.le_of_dvd hh (Nat.div_dvd_of_dvd hd))).trans
    (le_of_not_gt (mt (h.2 _).2 hy)))).trans (Nat.floor_le (by positivity))

private lemma bound {J k : ℕ} {x C : ℝ} {piece : ℕ → ℝ} (hc : 0 ≤ C)
    (h : ∀ Q D R : ℕ, R4Scale (2^k) x Q D R →
      (R : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (53 / 100 - x) →
      ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D (2^k) γ → R4Lambda J D R (2^k) ell →
      ‖r4Form (2^k) Q D R γ ell piece‖ ≤ C)
    (α β : ℕ → ℝ) (hf : APFactor J k x α β)
    (u v : ℕ → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) (hv : ∀ a, ‖v a‖ ≤ 1) :
    ‖hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k)) piece α (r3SmallBeta (2^k) β) u v‖ ≤
      ((k:ℝ)+1)^3 * C := by
  rw [r4_split]
  refine (norm_sum_le _ _).trans ?_
  have hh (t : ℕ × ℕ × ℕ) (_ : t ∈ r4Tags k) : ‖r4Sum k t piece α β u v‖ ≤ C := by
    rcases t with ⟨Q,D,R⟩
    by_cases hn : r4Sum k (Q,D,R) piece α β u v = 0
    · rwa [hn, norm_zero]
    have hs := r4_scale_of_ne (factor hf) hn
    obtain ⟨h₁, h₂⟩ := r4_coefficients (D := D) (R := R) (factor hf) hu hv
    rw [r4_form_eq (factor hf) hs]
    exact h Q D R hs (rmax hf hn) _ _ (fun q _ d _ => h₁ q d) h₂
  apply (sum_le_sum hh).trans
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast r4_card_tags k) hc

private lemma collect (J A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (L : ℕ) (x : ℝ) (F : ArithmeticFunction ℝ),
      (∀ Q D R : ℕ, R4Scale (2^k) x Q D R →
        (R : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (53 / 100 - x) →
        ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D (2^k) γ → R4Lambda J D R (2^k) ell →
        ‖r4Form (2^k) Q D R γ ell (fun h => apCentered L h F)‖ ≤
          ((2^k:ℕ):ℝ) / (Real.log ((2^k:ℕ):ℝ))^(A+4)) →
      APTest J k L x F ((((2^k:ℕ):ℝ)/(Real.log ((2^k:ℕ):ℝ))^A)/2) := by
  filter_upwards [r4_log_budget A] with k hk L x F hf α β hα u v hu hv
  have := Real.log_natCast_nonneg (2^k)
  exact (bound (by positivity) hf α β hα u v hu hv).trans hk

private lemma inside {d H L P : ℕ} {p : Fin d → ℕ × ℕ} {t : Finset (Fin d)} {j : Fin d}
    (hg : R3Grouping H P univ p t j) (hH : 1 < H)
    (hcut : (1+r3Rho H (P+2))^(2*(univ : Finset (Fin d)).card) *
      (∏ i ∈ univ, r3Size H (P+2) (p i)) < L)
    (f g : Fin d → ℕ → ℝ) :
    Inside L (r3LongSide H (P+2) p univ t f g) (r3ShortSide H (P+2) p t g) := by
  let s : Finset (Fin d) := univ
  have hs : t ⊆ s := hg.sub
  have ha (i : Fin d) :
      R3Band H (P+2) 1 (r3SBase H (P+2) p i) (r3Smooth H (P+2) (p i).1 (f i)) :=
    r3_smooth_band hH _ _ _
  have hb (i : Fin d) :
      R3Band H (P+2) 1 (r3TBase H (P+2) p i) (r3Rough H (P+2) (p i).2 (g i)) :=
    r3_rough_band hH _ _ _
  have hn := r3_band_prod t (fun i _ => hb i)
  have hm := (r3_band_prod s (fun i _ => ha i)).mul (r3_band_prod (s \ t) (fun i _ => hb i))
  intro n m h₁ h₂
  have hn' := (hn.2 _ h₁).2
  have hm' := (hm.2 _ h₂).2
  have hc : s.card + (s \ t).card + t.card = 2*s.card := by
    rw [Nat.add_assoc,card_sdiff_add_card_eq_card hs,two_mul]
  have hmn : (m:ℝ)*n < L := by
    refine (mul_le_mul hm' hn' (by positivity) ((Nat.cast_nonneg _).trans hm')).trans_lt ?_
    rw [mul_mul_mul_comm, ← pow_add,hc]
    have he := r3_group_product hs (r3SBase H (P+2) p) (r3TBase H (P+2) p)
    unfold r3N₀ r3M₀ at he
    rw [he]
    exact hcut
  exact_mod_cast hmn

private def rightMask (L : ℕ) (ell : ℕ → ℕ → ℂ) (d r : ℕ) :=
  if L.Coprime r then ell d r else 0

private lemma mask_weight {J D R H : ℕ} (L : ℕ) {ell : ℕ → ℕ → ℂ}
    (he : R4Lambda J D R H ell) : R4Lambda J D R H (rightMask L ell) := by
  intro d hd r hr
  unfold rightMask
  split
  · exact he d hd r hr
  · rw [norm_zero]
    positivity

private lemma mask_units (L : ℕ) (ell : ℕ → ℕ → ℂ) : RightUnits L (rightMask L ell) := by
  intro d r h
  by_contra hn
  exact h (ite_eq_right hn)

private lemma cut (H L Q D R : ℕ) (γ ell : ℕ → ℕ → ℂ) (F : ArithmeticFunction ℝ) :
    r4Form H Q D R γ ell (fun r => apCentered L r F) =
      moveForm H L Q D R γ (rightMask L ell) (fun r => hbCentered L r F) := by
  unfold r4Form moveForm qBand dBand
  simp only [sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : Nat.Coprime L q
  · rw [ite_eq_left hq]
    refine sum_congr rfl fun d _ => ?_
    by_cases hd : Nat.Coprime L d
    · rw [ite_eq_left hd]
      refine sum_congr rfl fun r _ => ?_
      by_cases hr : Nat.Coprime L r
      · have hc : Nat.Coprime L (q*(d*r)) := Nat.coprime_mul_iff_right.mpr
          ⟨hq,Nat.coprime_mul_iff_right.mpr ⟨hd,hr⟩⟩
        simp only [rightMask,apCentered,apKernel,hbCentered,ite_eq_left hr,ite_eq_left hc]
      · have hc : ¬ Nat.Coprime L (q*(d*r)) := fun h =>
          hr (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp h).2).2
        simp [rightMask,apCentered,apKernel,hc,hr]
    rw [ite_eq_right hd]
    refine sum_eq_zero fun r _ => ?_
    simp [apCentered,apKernel,Nat.coprime_mul_iff_right,hd]
  rw [ite_eq_right hq]
  refine sum_eq_zero fun d _ => sum_eq_zero fun r _ => ?_
  simp [apCentered,apKernel,Nat.coprime_mul_iff_right,hq]

private lemma form_eq {H L P M N : ℕ} {B A : ArithmeticFunction ℝ}
    (hHL : H ≤ 2*L) (h₂ : 2 ∈ r3Primes H)
    (hp : R4Physical H P M N B A) (hi : Inside L B A)
    (Q D R : ℕ) (γ ell : ℕ → ℕ → ℂ) :
    r4Form H Q D R γ ell (fun r => apCentered L r (B*A)) =
      moveForm H L Q D R γ (rightMask L ell) (r4Rect L M N B A) := by
  have hM : 4*M ≤ H :=
    (Nat.mul_le_mul_right _ hp.short).trans ((Nat.mul_comm _ _).trans_le hp.upper)
  have hN : 4*N ≤ H := (Nat.mul_le_mul_left _ hp.order).trans hM
  have ho : ∀ n, A n ≠ 0 → Odd n := fun n hn =>
    Nat.not_even_iff_odd.mp fun he => hp.rough n hn 2 h₂ (even_iff_two_dvd.mp he)
  rw [cut]
  exact congrArg (moveForm H L Q D R γ (rightMask L ell))
    (funext (r4_rect_eq (by omega : 2*M ≤ L) (by omega : 2*N ≤ L) hp.right hp.left ho hi))

end Rect

/-- One moving residue estimate controls both retained convolutions. -/
theorem ap_common_of_move (h : MoveW) : APCommon := by
  intro hgrh J P a
  obtain ⟨Good, hgood, hw⟩ := h hgrh J P (a+4)
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hp
  filter_upwards [hw, Rect.collect J a, hp.eventually hgood, hp.eventually r4_two_mem,
    hp.eventually_gt_atTop 1, hlog.eventually_ge_atTop 1] with k hw hc hv h₂ hh hl
  intro L heven hlo hhi
  dsimp only [APCommonAt]
  intro d _ p t j hg hcut f g hf hg'
  apply hc
  intro Q D R hs hR γ ell hγ he
  have hphys := hg.physical hh hl hf hg'
  have hi := Rect.inside hg hh hcut f g
  have hshort := hv d P p t j hg g hg'
  rw [Rect.form_eq hlo h₂ hphys hi Q D R γ ell]
  exact hw L heven hlo hhi _ _ _ _ hphys hi hshort Q D R hs hR γ _
    hγ (Rect.mask_weight L he) (Rect.mask_units L ell)

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/APSparse.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Sparse changes with a moving endpoint

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 007–009
(Apache-2.0). Below the target L, the interval discarded next to L
contains the discarded part next to the dyadic endpoint H. This keeps
the same count of exceptions, including the rare smooth factors.
-/

noncomputable section
namespace FIGold
open ArithmeticFunction Finset Filter Goldbach.Dyadic2k.HighModulus

open private Goldbach.Dyadic2k.HighModulus.r3_limit_aux
  from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part008

private theorem moduli_below_target :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, 2^k ≤ 2*L →
      highModuliAbove (49999/100000) k ⊆ Ioc 0 L := by
  have ht := (tendsto_rpow_atTop (by norm_num : 0 < (1 - 14/25 : ℝ))).comp
    (tendsto_natCast_atTop_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))))
  filter_upwards [ht.eventually_ge_atTop 2] with k hk L hL
  let H : ℝ := (2^k:ℕ)
  have hH : 0 < H := by unfold H; positivity
  have hd : (hbD k:ℝ) ≤ H^(14/25:ℝ) := Nat.floor_le (by positivity)
  have h2 : 2 * hbD k ≤ 2^k := by
    have hle : (2:ℝ) * hbD k ≤ H := calc
      _ ≤ H^(1 - 14/25:ℝ) * H^(14/25:ℝ) := mul_le_mul hk hd (by positivity) (by positivity)
      _ = H := by rw [← Real.rpow_add hH, sub_add_cancel, Real.rpow_one]
    unfold H at hle
    exact_mod_cast hle
  intro r hr
  obtain ⟨hr₀,hr₁⟩ := mem_Ioc.mp (mem_filter.mp hr).1
  change r ≤ hbD k at hr₁
  exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hr₀, by omega⟩

private theorem ap_sparse_finite {H L : ℕ} (hL : 0 < L) (hLH : L ≤ H)
    {S V : Finset ℕ} (hs : S ⊆ Ioc 0 L) (hv : V ⊆ Ico 1 L)
    {c f : ℕ → ℝ} {J b : ℕ} {M : ℝ}
    (hc : ∀ r ∈ S, |c r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J)
    (hM : 0 ≤ M) (hf : ∀ n ∈ V, |f n| ≤ M*(n.divisors.card:ℝ)^b) :
    |weightedError S c (fun r => ∑ n ∈ V, f n * apKernel L r n)| ≤
      4*(J+1:ℝ)*M*Real.sqrt ((V.card:ℝ)*H)*(1+Real.log H)^r3Loss J b := by
  let d : ℕ → ℝ := fun r => if L.Coprime r then c r else 0
  have hd (r : ℕ) (hr : r ∈ S) : |d r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J := by
    unfold d
    split
    · exact hc r hr
    · rw [abs_zero]
      positivity
  have he : weightedError S c (fun r => ∑ n ∈ V, f n * apKernel L r n) =
      weightedError S d (fun r => ∑ n ∈ V, f n * hbKernel L r n) := by
    refine sum_congr rfl fun r _ => ?_
    by_cases h : Nat.Coprime L r <;> simp [d,apKernel,h]
  rw [he]
  refine (r3_sparse_finite hL hs hv hd hM hf).trans ?_
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have hl : Real.log L ≤ Real.log H :=
    Real.log_le_log (by exact_mod_cast hL) (Nat.cast_le.mpr hLH)
  gcongr

private theorem ap_sparse_saving (J b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ L : ℕ, 0 < L → L ≤ H → ∀ (S V : Finset ℕ) (c f : ℕ → ℝ),
      S ⊆ Ioc 0 L → V ⊆ Ico 1 L →
      (∀ r ∈ S, |c r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J) →
      (∀ n ∈ V, |f n| ≤ (2*Real.log H)*(n.divisors.card:ℝ)^b) →
      (V.card:ℝ) ≤ 4*(H:ℝ)/(Real.log H)^r3Power J b →
      |weightedError S c (fun r => ∑ n ∈ V, f n * apKernel L r n)| ≤
        ε * ((H:ℝ)/Real.log H) := by
  have ht := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [eventually_gt_atTop 0, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (16*(J+1:ℝ)*2^r3Loss J b / ε)] with H hH h1 h2
  intro L hL hLH S V c f hs hv hc hf hcard
  have hl : 1 ≤ Real.log H := h1
  exact (ap_sparse_finite hL hLH hs hv hc (by have := zero_lt_one.trans_le hl; positivity) hf).trans
    (Goldbach.Dyadic2k.HighModulus.r3_limit_aux
      (by positivity) hl (by positivity) he J (r3Loss J b) hcard h2)

private theorem bad_card {H L P : ℕ} {V E : Finset ℕ}
    (hLH : L ≤ H) (hv : V ⊆ Ico 1 L) (hH : 1 < H)
    (hr : ((r3Rare H).card:ℝ) ≤ (H:ℝ)/(Real.log H)^P)
    (hE : (E.card:ℝ) ≤ (H:ℝ)/(Real.log H)^P)
    (hbad : ∀ n ∈ V, r3Core H P n → (H:ℝ)/(Real.log H)^P < ((L-n:ℕ):ℝ) → n ∈ E) :
    (V.card:ℝ) ≤ 4*(H:ℝ)/(Real.log H)^P := by
  let U := (H:ℝ)/(Real.log H)^P
  let A := Ioc 0 ⌊U⌋₊
  have hl : 0 < Real.log H := Real.log_pos (by exact_mod_cast hH)
  have hu : 0 ≤ U := by unfold U; positivity
  have ha : (A.card:ℝ) ≤ U := by simpa [A] using Nat.floor_le hu
  have hs : V ⊆ A ∪ (A.image (fun n => L-n)) ∪ r3Rare H ∪ E := by
    intro n hn
    obtain ⟨hn₀,hnL⟩ := mem_Ico.mp (hv hn)
    by_cases h₁ : (n:ℝ) ≤ U
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_Ioc.mpr ⟨hn₀,Nat.le_floor h₁⟩)))
    by_cases h₂ : ((L-n:ℕ):ℝ) ≤ U
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨L-n,mem_Ioc.mpr ⟨by omega,Nat.le_floor h₂⟩,by omega⟩)))
    by_cases h₃ : n ∈ r3Rare H
    · exact mem_union_left _ (mem_union_right _ h₃)
    have hh : U < ((H-n:ℕ):ℝ) := (not_le.mp h₂).trans_le
      (Nat.cast_le.mpr (Nat.sub_le_sub_right hLH n))
    exact mem_union_right _ (hbad n hn ⟨not_le.mp h₁,hh,h₃⟩ (not_le.mp h₂))
  have hb : V.card ≤ A.card+A.card+(r3Rare H).card+E.card :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _)) _))
  have hw : (V.card:ℝ) ≤ (A.card:ℝ)+A.card+(r3Rare H).card+E.card := by exact_mod_cast hb
  rw [mul_div_assoc]
  change (V.card:ℝ) ≤ 4*U
  change ((r3Rare H).card:ℝ) ≤ U at hr
  change (E.card:ℝ) ≤ U at hE
  linarith

theorem ap_eventually_transfer (J b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ L : ℕ, 0 < L → L ≤ H →
      ∀ (S : Finset ℕ) (c : ℕ → ℝ) (A B : ArithmeticFunction ℝ) (f : ℕ → ℝ),
      S ⊆ Ioc 0 L → (∀ r ∈ S, |c r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J) →
      r3Near H (Real.log H) b A B → APValid H L (r3Power J b) b B f →
      |weightedError S c (fun r => apCentered L r A) - weightedError S c (apSum L f)| ≤
        ε * ((H:ℝ)/Real.log H) := by
  classical
  let P := r3Power J b
  filter_upwards [ap_sparse_saving J b he, r3_rare_card P, eventually_gt_atTop 1]
    with H h hr hH L hL hLH S c A B f hs hc hn hf
  obtain ⟨hfb,E,hE,hgood⟩ := hf
  let I := (Ico 1 L).filter Odd
  let V := I.filter (fun n => A n ≠ f n)
  have hvi : V ⊆ Ico 1 L := (filter_subset _ _).trans (filter_subset _ _)
  have hcard : (V.card:ℝ) ≤ 4*(H:ℝ) / (Real.log H)^P := by
    refine bad_card hLH hvi hH hr hE ?_
    intro n ha hcore hfar
    by_contra he'
    obtain ⟨hi,hne⟩ := mem_filter.mp ha
    obtain ⟨hi,ho⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    exact hne (((hn.2 n (mem_Ioc.mpr ⟨h₁,h₂.le.trans hLH⟩)).2.2 hcore.2.2).trans
      (hgood n hi ho hcore hfar he').symm)
  let g (n : ℕ) := A n - f n
  have hg (n : ℕ) (ha : n ∈ V) : |g n| ≤ (2*Real.log H)*(n.divisors.card:ℝ)^b := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (hvi ha)
    exact (abs_sub _ _).trans ((add_le_add (hn.2 n (mem_Ioc.mpr ⟨h₁,h₂.le.trans hLH⟩)).1
      (hfb n (mem_Ico.mpr ⟨h₁,h₂.trans_le hLH⟩))).trans_eq (by ring))
  have hw : weightedError S c (fun r => apCentered L r A) - weightedError S c (apSum L f) =
      weightedError S c (fun r => ∑ n ∈ V, g n * apKernel L r n) := by
    unfold weightedError
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    dsimp only [apCentered,apSum]
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    simp only [← sub_mul]
    exact (sum_subset (show V ⊆ I from filter_subset _ _) (fun n hi hv' => by
      have he' : A n = f n := by by_contra hne; exact hv' (mem_filter.mpr ⟨hi,hne⟩)
      simp [he'])).symm
  rw [hw]
  exact h L hL hLH S V c g hs hvi hc hg hcard

theorem ap_of_reduced {b : ℕ} {A B : ℕ → ArithmeticFunction ℝ}
    (hn : ∀ {H : ℕ}, 0 < H → r3Near H (Real.log H) b (A H) (B H))
    (h : APReduced b B) : APSaving (fun H L r => apCentered L r (A H)) := by
  intro hg J ε he
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J _ (half_pos he),ht.eventually (ap_eventually_transfer J b (half_pos he)),
    moduli_below_target] with k hk htr hmod L heven hlo hhi c hc
  obtain ⟨f,hf,hw⟩ := hk L heven hlo hhi
  have hL : 0 < L := by
    have hp : 0 < (2:ℕ)^k := by positivity
    omega
  have h₁ := htr L hL hhi _ c _ _ f (hmod L hlo)
    (fun r hr => hc.1 r ((hb_modulus_ranges k).2.2 hr)) (hn (by positivity)) hf
  have h₂ := hw c hc.2
  have hsum := (abs_sub_le (weightedError (highModuliAbove (49999/100000) k) c
    (fun r => apCentered L r (A (2^k))))
    (weightedError (highModuliAbove (49999/100000) k) c (apSum L f)) 0)
  rw [sub_zero,sub_zero] at hsum
  exact hsum.trans ((add_le_add h₁ h₂).trans_eq (by unfold scale; ring))

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/APType.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Type I estimates for a moving even residue

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 005,
006, 008 and 009, revision ff8607e35d06ec684a7780f05b7d294d93a72f90
(Apache-2.0).

The outer endpoint H controls both truncations. At any smaller endpoint L
the cut defining a long factor can be applied once more without changing it.
This permits direct use of the pointwise estimate at L.
-/

noncomputable section
namespace FIGold
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open scoped ArithmeticFunction.zeta

private lemma long_increasing (H : ℕ) {A : ArithmeticFunction ℝ} (ha : R3Increasing A) :
    R3Increasing (r3Long H A) := by
  refine ⟨r3_long_increasing H ha,fun n => ?_⟩
  change (if n ≤ r3Cut H then 0 else A n) ≤ _
  split
  · exact add_nonneg zero_le_one (Real.log_natCast_nonneg n)
  · exact ha.2 n

private lemma long_stable {H L : ℕ} (h : L ≤ H) (A : ArithmeticFunction ℝ) :
    r3Long L (r3Long H A) = r3Long H A := by
  have ht : r3Cut L ≤ r3Cut H :=
    Nat.floor_mono (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h) (by norm_num))
  ext n
  change (if n ≤ r3Cut L then 0 else if n ≤ r3Cut H then 0 else A n) =
    if n ≤ r3Cut H then 0 else A n
  split
  next hn => rw [ite_eq_left (hn.trans ht)]
  next => rfl

private lemma type_pointwise {H L r : ℕ} (hL : Even L) (hpos : 0 < L)
    (hle : L ≤ H) (hr : Odd r)
    {A B : ArithmeticFunction ℝ} (ha : R3Increasing A) (hb : R3Cofactor L B 2) :
    |apCentered L r (B * r3Long H A)| ≤
      4 * (H:ℝ)^(439/1000 : ℝ) * (1+Real.log H)^5 := by
  have hlog := Real.log_natCast_nonneg H
  by_cases hc : L.Coprime r
  · have h := r3_typeI_pointwise hL hr hc hpos (long_increasing H ha) hb
    rw [long_stable hle] at h
    have he : apCentered L r (B * r3Long H A) = hbCentered L r (B * r3Long H A) := by
      simp only [apCentered,hbCentered,apKernel,ite_eq_left hc]
    rw [he]
    refine h.trans ?_
    have hlog' := Real.log_natCast_nonneg L
    have hcast : (L:ℝ) ≤ H := Nat.cast_le.mpr hle
    have hlogle := Real.log_le_log (Nat.cast_pos.mpr hpos) hcast
    gcongr
  · simp [apCentered,apKernel,hc]
    positivity

private lemma ap_long_saving (A : ArithmeticFunction ℝ) (B : ℕ → ArithmeticFunction ℝ)
    (ha : R3Increasing A) (hb : ∀ H L, R3Cofactor L (B H) 2) :
    APSaving (fun H L r => apCentered L r (B H * r3Long H A)) := by
  intro _ J ε he
  filter_upwards [r3_typeI_log_saving J 1 he] with k hk L hL hlo hle c hc
  have hpos : 0 < L := by
    have h : 0 < (2:ℕ)^k := by positivity
    omega
  have hs : highModuliAbove (49999/100000) k ⊆ oddInterval 0 (hbD k) := by
    intro r hr
    obtain ⟨hr,ho⟩ := mem_filter.mp hr
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_le _ |>.trans_lt hl,hu⟩,ho⟩
  have hf : R3Pointwise k (fun r => apCentered L r (B (2^k) * r3Long (2^k) A)) :=
    fun _ hr => type_pointwise hL hpos hle hr ha (hb _ _)
  simpa only [pow_one,scale] using hk _ hf _ hs c
    (fun r hr => hc.1 r ((hb_modulus_ranges k).2.2 hr))

private lemma ap_saving_add {F G K : ℕ → ℕ → ℕ → ℝ}
    (he : ∀ H L r, K H L r = F H L r + G H L r)
    (hf : APSaving F) (hg : APSaving G) : APSaving K := by
  intro h J ε hε
  filter_upwards [hf h J _ (half_pos hε), hg h J _ (half_pos hε)] with k hk hk' L hL hlo hle c hc
  let S := highModuliAbove (49999/100000) k
  have he' : weightedError S c (K (2^k) L) =
      weightedError S c (F (2^k) L) + weightedError S c (G (2^k) L) := by
    simp only [weightedError, he, mul_add, sum_add_distrib]
  rw [he']
  exact (abs_add_le _ _).trans ((add_le_add (hk L hL hlo hle c hc)
    (hk' L hL hlo hle c hc)).trans_eq (by ring))

private lemma short_cofactor (H L : ℕ) : R3Cofactor L (r3Pair H * r3M H) 2 := by
  apply r3_cofactor_mul
  apply r3_cofactor_mul
  intro n _ hn
  rw [pow_zero,mul_one]
  change |if n ≤ r3Cut H then log n else 0| ≤ _
  split
  · rw [abs_of_nonneg (show 0 ≤ log n by rw [log_apply];exact Real.log_natCast_nonneg _)]
    exact (r3_log_increasing.1 hn).trans (r3_log_increasing.2 L)
  · rw [abs_zero]
    exact add_nonneg zero_le_one (Real.log_natCast_nonneg L)

private lemma ap_centered_add (H r : ℕ) (A B : ArithmeticFunction ℝ) :
    apCentered H r (A + B) = apCentered H r A + apCentered H r B := by
  simp only [apCentered, dyadicClosureGlobalAddApply, add_mul, sum_add_distrib]

/-- Adding the long logarithmic factor back to the pair. -/
theorem ap_pair_long (hp : APSaving (fun H L r => apCentered L r (r3Pair H))) :
    APSaving apPair := by
  refine ap_saving_add ?_ hp (ap_long_saving log r3M r3_log_increasing
    (fun _ L => r3_moebius_cofactor L _ _))
  intro H L r
  unfold apPair r3Pair r3L r3M
  rw [← ap_centered_add, mul_comm _ (r3Long H log), ← add_mul, r3Short_add_long]

/-- The quadruple has two long cases, separated according to the logarithmic factor. -/
theorem ap_quad_long (hq : APSaving (fun H L r => apCentered L r (r3Quad H))) :
    APSaving apQuad := by
  have hl := ap_long_saving log (fun H => ((ζ : ArithmeticFunction ℝ) * r3M H) * r3M H)
    r3_log_increasing (fun _ L => r3_triple_cofactor r3_zeta_increasing L _)
  have hz := ap_long_saving (ζ : ArithmeticFunction ℝ) (fun H => r3Pair H * r3M H)
    r3_zeta_increasing short_cofactor
  refine ap_saving_add ?_ hq (ap_saving_add (fun _ _ _ => rfl) hl hz)
  intro H L r
  let M := r3M H
  change apCentered L r ((log * M) * ((ζ : ArithmeticFunction ℝ) * M)) = _
  rw [← ap_centered_add, ← ap_centered_add]
  congr 1
  unfold r3Quad r3Pair r3L r3Z
  calc
    _ = ((r3Short H log + r3Long H log) * M) * ((ζ : ArithmeticFunction ℝ) * M) := by
      rw [r3Short_add_long]
    _ = (r3Short H log * M) * ((r3Short H (ζ : ArithmeticFunction ℝ) +
        r3Long H (ζ : ArithmeticFunction ℝ)) * M) +
        (r3Long H log * M) * ((ζ : ArithmeticFunction ℝ) * M) := by
      rw [r3Short_add_long H (ζ : ArithmeticFunction ℝ), add_mul, add_mul]
    _ = _ := by dsimp [M]; ring

end FIGold

end
end
