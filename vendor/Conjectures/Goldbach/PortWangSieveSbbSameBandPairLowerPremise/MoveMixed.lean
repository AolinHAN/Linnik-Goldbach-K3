import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MoveSigned

/- MovePP -/
section

/-!
The unit-class term via a lattice discrepancy of at most one.

Adapted from Goldbach-Proofs, Apache-2.0, revision
64cc7901a8629e7d3865e45143b165b6924d9e6c. Source modules:
Dyadic2kLitHighModulusGhClosure.Part018,
RoughSemiprimeJointTenth.MovingResidue and WeakChenLi2026S2SieveLower.MovingResidue.
Original dispersion estimates by logtrusoul. Here the right
transition has length 1/1000 and all costs refer to this same test.
-/

open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus
open JointTenth.Variance (Physical Scale Mixed Budget work)
open scoped Classical

noncomputable section
namespace BB.Move

open MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open JointTenth.Variance (jt_energy_ranges jt_aux_row_energy)

def AdaptedBound (K : Contract) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℕ → ℂ) → ℝ) : Prop :=
  ∀ J P a : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
    ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
    ∀ (M N : ℕ) (B A : ℕ → ℝ), Physical H P M N B A → ShortUnits L A → (∀ n, A n ≠ 0 → 2002*M*n ≤ 1000*L) →
    ∀ Q D R : ℕ, Scale H N Q D R →
    Mixed H M Q D R →
    ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell → RightUnits L ell →
    K H J M N Q R ell →
    f H L M N Q D R A ell ≤ r4V0 H M N Q D a

theorem sample {g : ℝ → ℝ} (hg : Monotone g) (hc : Continuous g) (n : ℕ) :
    |(∑ i ∈ range n, GReal (g ↑(i+1))) -
      (∫ x in (0:ℝ)..n, GReal (g x))| ≤ 1 := by
  let f₁ (x : ℝ) := Real.smoothTransition (2*g x - 1)
  let f₂ (x : ℝ) := 1 - Real.smoothTransition (2001 - 1000*g x)
  have hm₁ : Monotone f₁ := fun _ _ h =>
    Real.smoothTransition.monotone (by linarith [hg h])
  have hm₂ : Monotone f₂ := fun _ _ h =>
    sub_le_sub_left (Real.smoothTransition.monotone (by linarith [hg h])) _
  have hu₁ : ∀ x, f₁ x ∈ Set.Icc 0 1 := fun _ =>
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hu₂ : ∀ x, f₂ x ∈ Set.Icc 0 1 := fun _ =>
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hc₁ : Continuous f₁ := Real.smoothTransition.continuous.comp (by fun_prop)
  have hc₂ : Continuous f₂ := continuous_const.sub
    (Real.smoothTransition.continuous.comp (by fun_prop))
  have he (x : ℝ) : GReal (g x) = f₁ x - f₂ x := by
    unfold GReal f₁ f₂
    by_cases h : 1 ≤ g x
    · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*g x-1)]
      ring
    · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2001-1000*g x)]
      ring
  simp_rw [he]
  rw [sum_sub_distrib,intervalIntegral.integral_sub (hc₁.intervalIntegrable _ _)
    (hc₂.intervalIntegrable _ _)]
  obtain ⟨h₁,h₂⟩ := r5_monotone_sample hm₁ hu₁ n
  obtain ⟨h₃,h₄⟩ := r5_monotone_sample hm₂ hu₂ n
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem test_lattice {M d a : ℕ} (hM : 0 < M) (ha : 0 < a) (had : a ≤ d) :
    |(∑ i ∈ range (3*M+1), weight M (i*d + a)) -
      (M:ℝ)*mass/d| ≤ 1 := by
  let g (x : ℝ) := (x + ((a:ℝ)/d - 1)) / ((M:ℝ)/d)
  have hd : 0 < d := ha.trans_le had
  have hg : Monotone g := fun _ _ h =>
    div_le_div_of_nonneg_right (add_le_add_left h _) (by positivity)
  have hc : Continuous g := by unfold g; fun_prop
  have hs : ∀ x : ℝ, x ∉ Set.Ioc 0 ((3*M+1:ℕ):ℝ) → GReal (g x) = 0 := by
    intro x hx
    by_contra! hn
    obtain ⟨h₁,h₂⟩ := GReal_support hn
    have hp : 0 < (M:ℝ)/d := by positivity
    have h₃ := (le_div_iff₀ hp).mp h₁
    have h₄ := (div_le_iff₀ hp).mp h₂
    have h₅ := (div_le_one (by positivity : 0 < (d:ℝ))).mpr (show (a:ℝ) ≤ d by exact_mod_cast had)
    have h₆ : (M:ℝ)/d ≤ (M:ℝ) :=
      div_le_self (by positivity) (by exact_mod_cast hd)
    have h₇ : 0 < (a:ℝ)/d := by positivity
    apply hx
    constructor
    · linarith
    · push_cast
      linarith
  have hi : (∫ x in (0:ℝ)..((3*M+1:ℕ):ℝ), GReal (g x)) = (M:ℝ)*mass/d := by
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg _),setIntegral_eq_integral_of_forall_compl_eq_zero hs]
    unfold g
    rw [integral_add_right_eq_self (fun x : ℝ => GReal (x / ((M:ℝ)/d))),
      Measure.integral_comp_div,abs_of_pos (by positivity),smul_eq_mul,mass]
    ring
  have he (i : ℕ) : weight M (i*d+a) = GReal (g ↑(i+1)) := by
    unfold weight g
    congr 1
    push_cast
    field_simp
    ring
  simp_rw [he,← hi]
  exact sample hg hc _

theorem weight_support {M m : ℕ} (hM : 0 < M) (hne : weight M m ≠ 0) :
    m ∈ r5MS M := by
  obtain ⟨h₁,h₂⟩ := GReal_support hne
  have hp : (0:ℝ) < M := by positivity
  have ha : (0:ℝ) < m := by linarith [(le_div_iff₀ hp).mp h₁]
  have hb : (m:ℝ) ≤ 3*M := by linarith [(div_le_iff₀ hp).mp h₂]
  exact mem_Ioc.mpr ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩

theorem lattice_nat {M d a : ℕ} (hM : 0 < M) (ha : 0 < a) (had : a ≤ d) :
    (∑ i ∈ range (3*M+1), weight M (i*d + a)) =
    (∑ m ∈ r5MS M, if m % d = a % d then weight M m else 0) := by
  have hd := ha.trans_le had
  rw [← sum_filter]
  refine sum_bij_ne_zero (fun i _ _ => i*d+a) ?_ ?_ ?_ ?_
  · intro i hi hne
    exact mem_filter.mpr ⟨weight_support hM hne,by simp [Nat.add_mod]⟩
  · intro i hi hi₀ j hj hj₀ he
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel he)
  · intro m hm hne
    obtain ⟨hm,he⟩ := mem_filter.mp hm
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
    have h : ∃ i, i*d+a = m := by
      rcases had.eq_or_lt with h|h
      · subst a
        rw [Nat.mod_self] at he
        obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero he
        cases k with
        | zero => simp at h₁
        | succ j => exact ⟨j,by ring⟩
      · rw [Nat.mod_eq_of_lt h] at he
        exact ⟨m/d,by rw [Nat.mul_comm,← he,Nat.div_add_mod]⟩
    obtain ⟨i,hi⟩ := h
    have hle := Nat.le_mul_of_pos_right i hd
    exact ⟨i,mem_range.mpr (by omega),by rw [hi]; exact hne,hi⟩
  · intros; rfl

theorem ap_count {M d : ℕ} (hM : 0 < M) (hd : 0 < d) (a : ℕ) :
    |(∑ m ∈ r5MS M, if m % d = a % d then weight M m else 0) -
      (M:ℝ)*mass/d| ≤ 1 := by
  obtain ⟨b,hb,hle,he⟩ : ∃ b : ℕ, 0 < b ∧ b ≤ d ∧ b % d = a % d := by
    have hm := Nat.mod_lt a hd
    by_cases h : a % d = 0
    · exact ⟨d,hd,le_rfl,by simp [h]⟩
    · exact ⟨a % d,Nat.pos_of_ne_zero h,hm.le,Nat.mod_eq_of_lt hm⟩
  rw [← he,← lattice_nat hM hb hle]
  exact test_lattice hM hb hle

theorem mult_count {M d : ℕ} (hM : 0 < M) (hd : 0 < d) :
    |(∑ m ∈ r5MS M, if d ∣ m then weight M m else 0) -
      (M:ℝ)*mass/d| ≤ 1 := by
  have h := ap_count hM hd 0
  rw [Nat.zero_mod] at h
  refine le_trans (le_of_eq ?_) h
  congr 2
  refine sum_congr rfl fun m _ => ?_
  split_ifs <;> simp_all [Nat.dvd_iff_mod_eq_zero]

theorem pp_count {M l : ℕ} (hM : 0 < M) (hl : 0 < l) :
    |(∑ m ∈ r5MS M, if m.Coprime l then weight M m else 0) -
      (M:ℝ)*mass*l.totient/l| ≤ (l.divisors.card:ℝ) := by
  rw [r5_pp_inversion hl,← r5_pp_density hl,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ ∈ l.divisors, (1:ℝ)) ?_ (by simp)
  refine sum_le_sum fun d hd => ?_
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast abs_moebius_le_one (n := d))).trans
    (mult_count hM (Nat.pos_of_mem_divisors hd))

theorem pp_err {M l : ℕ} (hM : 0 < M) (hl : 0 < l) :
    ‖(ppErr M l:ℂ)‖ ≤ (l.divisors.card:ℝ) / (l.totient:ℝ)^2 := by
  rw [Complex.norm_real,Real.norm_eq_abs,ppErr,abs_div,abs_of_nonneg (sq_nonneg (l.totient:ℝ))]
  exact div_le_div_of_nonneg_right (pp_count hM hl) (sq_nonneg _)

theorem pp_point {J H M N Q D R q d e : ℕ} {A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (hℓ : R4Lambda J D R H ell) (hr : 0 < R) (hrH : 2*R ≤ H)
    (hl : 2 ≤ Real.log H) (hM : 0 < M) (hY : 0 < Q*D)
    (hq : q ∈ r4Band Q) (hd : d ∈ r4Ds H D) (he : e ∈ r4Aux H N) :
    (r5Pairs H N R q d e A ell (fun _ _ => (ppErr M (q*d):ℂ))).re ≤
      ((q*d).divisors.card:ℝ)^(2*J+3) / ((Q:ℝ)*D)^2 *
        ((Real.log H)^(2+2*r4ZeroLoss J)*(∑ u ∈ range e, r5RowMass N A e u ^ 2)) := by
  have hqd := Nat.mul_le_mul (mem_Ico.mp (mem_filter.mp hq).1).1
    (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  refine (Complex.re_le_norm _).trans ((r5_pairs_le (r4_aux_pos he) _ _ _ _ _ _ _
    (fun _ _ => (ppErr M (q*d):ℂ)) (by positivity)
    (fun _ _ _ _ => pp_err hM (hY.trans_le hqd))).trans ?_)
  have hL := Real.log_natCast_nonneg H
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (r5_lambda_l1_sq hℓ hr hrH hd hl) (by positivity))
    (sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  have hu := r5_pp_recip J hY hqd
  rw [Nat.cast_mul] at hu
  rw [mul_left_comm _ ((Real.log H)^(2+2*r4ZeroLoss J)),mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu
    (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)).trans_eq ?_
  ring

private theorem pp_total {J H L P M N Q D R : ℕ} {B A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (hp : Physical H P M N B A) (hs : Scale H N Q D R)
    (hℓ : R4Lambda J D R H ell) (hH : 0 < H) (hl : 2 ≤ Real.log H)
    (hrH : 2*R ≤ H) (hEN : 2*r4ZeroE H N ≤ N) (hqd : 4*(Q*D) ≤ H) :
    ppCost H L M N Q D R A ell ≤ (N:ℝ)^2/((Q:ℝ)*D)*(Real.log H)^r5PPPow J := by
  let f (q d : ℕ) := ((q*d).divisors.card:ℝ)^(2*J+3) / ((Q:ℝ)*D)^2
  let g (e : ℕ) := ∑ u ∈ range e, r5RowMass N A e u ^ 2
  let c := (Real.log H)^(2+2*r4ZeroLoss J)
  have hM : 0 < M := by have := hp.short; have := hp.order; omega
  have hY := Nat.mul_pos hs.qpos hs.dpos
  have h₀ := Real.log_natCast_nonneg H
  have hc : 0 ≤ c := by unfold c; positivity
  have hf (q d : ℕ) : 0 ≤ f q d := by unfold f; positivity
  have hg (e : ℕ) : 0 ≤ g e := sum_nonneg (fun _ _ => sq_nonneg _)
  refine le_trans (b := (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D, f q d) *
    (c * ∑ e ∈ r4Aux H N, g e)) ?_ ?_
  · rw [ppCost,moveSum,sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Band Q))
      (fun q _ _ => mul_nonneg (sum_nonneg fun d _ => hf q d)
        (mul_nonneg hc (sum_nonneg fun e _ => hg e))))
    refine sum_le_sum fun q hq => ?_
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Ds H D))
      (fun d _ _ => mul_nonneg (hf q d) (mul_nonneg hc (sum_nonneg fun e _ => hg e))))
    refine sum_le_sum fun d hd => ?_
    rw [mul_sum (a := c),mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun e => f q d * (c * g e))
      (filter_subset (fun e => (q*d).Coprime e) (r4Aux H N))
      (fun e _ _ => mul_nonneg (hf q d) (mul_nonneg hc (hg e))))
    exact sum_le_sum fun e he => pp_point hℓ hs.rpos hrH hl hM hY
      (mem_filter.mp hq).1 (mem_filter.mp hd).1 (mem_filter.mp he).1
  · refine (mul_le_mul (r5_pp_mod J hs.qpos hs.dpos hqd hl)
      (mul_le_mul_of_nonneg_left (jt_aux_row_energy hp hH hl hEN) hc)
      (mul_nonneg hc (sum_nonneg fun _ _ => hg _)) (by positivity)).trans_eq ?_
    unfold c r5PPPow
    rw [pow_add (Real.log H) ((1+r4EnergyPow (J+2))+(2+2*r4ZeroLoss J)) 530,
      pow_add (Real.log H) (1+r4EnergyPow (J+2)) (2+2*r4ZeroLoss J)]
    ring

variable {K : Contract}

theorem adjusted_pp : AdaptedBound K ppCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually jt_energy_ranges,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 2,ht.eventually_gt_atTop 0,
    hn.eventually (abl_eventually_logPower_mul_le_rpow (r5PPPow J+a)
      (C := 1) (η := 1/1000000) (by norm_num) (by norm_num))] with k h₁ h₃ h₄ h₅
  intro H
  change 0 < H at h₄
  change 2 ≤ Real.log H at h₃
  change 1 * (Real.log H)^(r5PPPow J+a) ≤ (H:ℝ)^(1/1000000:ℝ) at h₅
  intro L _ _ _ M N B A hp _ _ Q D R hs _ ell hℓ _ _
  obtain ⟨hEN,hqd⟩ := h₁ P M N Q D R B A hp hs
  have hu := hs.width
  have hrH := hs.cap
  refine (pp_total (L := L) hp hs hℓ h₄ h₃ hrH hEN hqd).trans ?_
  have hy : 1 ≤ ((Q*D*r4ZeroE H N:ℕ):ℝ) :=
    by exact_mod_cast Nat.mul_pos (Nat.mul_pos hs.qpos hs.dpos) (r4_zero_e_pos h₄ N)
  have hq := hs.qpos
  have hd := hs.dpos
  have hL : 0 < Real.log H := by linarith
  rw [one_mul,pow_add (Real.log H)] at h₅
  have hm : (Real.log H)^r5PPPow J * (Real.log H)^a ≤ (M:ℝ) :=
    h₅.trans ((le_mul_of_one_le_left (by positivity) hy).trans
      (hu.trans (by exact_mod_cast hp.order)))
  change _ ≤ (M:ℝ)*N^2/((Q:ℝ)*D*(Real.log H)^a)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (b := ((Real.log H)^r5PPPow J * (Real.log H)^a) * N^2) ?_
    (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  exact le_of_eq (by field_simp)

end BB.Move
end

end

/- MoveMixed -/
section

/-!
Mixed error by Poisson summation with only the zero frequency retained.

Adapted from Goldbach-Proofs, Apache-2.0, revision
64cc7901a8629e7d3865e45143b165b6924d9e6c. Source modules:
Dyadic2kLitHighModulusGhClosure.Part018 and Part019,
PortWangSieveS1BaseCountLowerPremise.Movement,
RoughSemiprimeJointTenth.MovingResidue and WeakChenLi2026S2SieveLower.MovingResidue.
Original dispersion estimates by logtrusoul. Here the right
transition has length 1/1000 and all costs refer to this same test.
-/

open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus
open JointTenth.Variance (Physical Scale Mixed Budget work)
open scoped Classical

noncomputable section
namespace BB.Move

open scoped FourierTransform SchwartzMap
open JointTenth.Variance (jt_energy_ranges jt_bad_scale jt_aux_row_energy)

def wave (n c H M : ℕ) (j : ℤ) : ℂ :=
  let L := (c:ℝ)/M
  (↑L⁻¹ : ℂ) * 𝓕 (G : ℝ → ℂ) ((j:ℝ)/L) * r5OnePhase n c H j

theorem single_poisson {n c M : ℕ} (hn : 0 < n) (hc : 0 < c) (h : c.Coprime n)
    (hm : 0 < M) (H : ℕ) :
    (∑ m ∈ r5MS M, if m*n % c = H % c then (weight M m:ℂ) else 0) =
    ∑' j : ℤ, wave n c H M j := by
  obtain ⟨μ,hμ,hp⟩ := r5_single_progression hn hc h H
  let G := BB.Move.G
  have hi := r5_lattice (q := (c:ℤ)) (by exact_mod_cast hc.ne') μ (r5MS M)
    (fun m => G ((m:ℝ)/M)) (sample_support hm)
  let L := (c:ℝ)/M
  have ht (j : ℤ) : ((↑(μ + (c:ℤ)*j)):ℝ)/M = (μ:ℝ)/M + L*j := by
    unfold L;push_cast;ring
  simp_rw [ht] at hi
  rw [schwartz_shifted_lattice_poisson G (by unfold L;positivity : 0 < L),
    show (μ:ℝ)/M/L = (μ:ℝ)/c from div_div_div_cancel_right₀ (by positivity) _ _] at hi
  simp_rw [hp] at hi
  rw [sum_filter] at hi
  simpa only [wave,r5OnePhase,G,L,hμ,weight,Int.cast_natCast,G_apply] using hi

def tailCost (j : ℕ) (X A : ℝ) := r3TailCost G j 1 X A

theorem tail_nonneg (j : ℕ) {X A : ℝ} (hX : 0 ≤ X) (hA : 0 ≤ A) : 0 ≤ tailCost j X A := by
  unfold tailCost r3TailCost
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_one (apply_nonneg _ _)) hX)
    (by positivity)) (tsum_nonneg (fun _ => by positivity))

theorem wave_zero (n c H M : ℕ) :
    wave n c H M 0 = (M:ℂ) / c * (mass:ℂ) := by
  have hp : dispersionInversePhase n 0 c = 1 := by
    unfold dispersionInversePhase
    split <;> simp
  have hx : crossCuspExp 0 = 1 := by simp [crossCuspExp]
  simp only [wave,r5OnePhase,hp,Int.cast_zero,mul_zero,zero_div,hx,mul_one,
    fourier_zero,inv_div,Complex.ofReal_div,Complex.ofReal_natCast]

theorem wave_trunc {n c M : ℕ} (hn : 0 < n) (hc : 0 < c) (h : c.Coprime n)
    (hm : 0 < M) (H j : ℕ) {X A Y : ℝ}
    (hx : (c:ℝ)/M ≤ X) (ha : 0 < A) (hy : A*X ≤ Y) :
    ‖(∑ m ∈ r5MS M, if m*n % c = H % c then (weight M m:ℂ) else 0) -
      ((M:ℂ)/c*(mass:ℂ) + ∑ t ∈ r5Frequencies Y, wave n c H M t)‖ ≤
      tailCost j X A := by
  have hl : 0 < (c:ℝ)/M := by positivity
  have hy₀ := (mul_pos ha (hl.trans_le hx)).trans_le hy
  have h0 : (0:ℤ) ∈ Icc (-⌊Y⌋) ⌊Y⌋ := by
    have := Int.floor_nonneg.mpr hy₀.le
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  rw [single_poisson hn hc h hm,← wave_zero n c H M,r5Frequencies, add_sum_erase _ _ h0]
  have hp (t : ℤ) : ‖r5OnePhase n c H t‖ ≤ 1 := by
    rw [r5OnePhase,norm_mul,r3_norm_phase,r5_exp_norm,one_mul]
  refine (norm_r3Completion_truncation_le G j hl ha zero_le_one
    ((mul_le_mul_of_nonneg_left hx ha.le).trans hy) _ hp).trans ?_
  unfold tailCost r3TailCost
  apply mul_le_mul_of_nonneg_right _ (tsum_nonneg fun _ => by positivity)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx
    (mul_nonneg zero_le_one (apply_nonneg _ _))) (by positivity)

theorem mixed_single {H M l n r : ℕ} (hH : H.Coprime l) :
    mixedTerm H M l (n,r) =
      (mass:ℂ)*M/(l:ℂ)*(l.totient:ℂ)⁻¹ -
      (r:ℂ)*(l.totient:ℂ)⁻¹ * ∑ m ∈ r5MS M,
        if m*n % (l*r) = H % (l*r) then (weight M m:ℂ) else 0 := by
  rw [mixedTerm,mul_sum]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : m*n % (l*r) = H % (l*r)
  · have h := (show m*n ≡ H [MOD l*r] from hm).of_dvd (dvd_mul_right l r)
    have hc : (m*n).Coprime l := h.gcd_eq.trans hH.gcd_eq_one
    have hm' := (Nat.coprime_mul_iff_left.mp hc).1
    simp [r5S,r5P,hm,ite_eq_left hm'];ring
  · simp [r5S,hm]

def maskMix (H M n d r a q : ℕ) :=
  if q.Coprime a ∧ (q*d*r).Coprime n then mixedTerm H M (q*d) (n,r) else 0

def Rapid (H j : ℕ) (δ ε : ℝ) : Prop :=
  ∀ W X L : ℝ, 0 ≤ W → W ≤ (H:ℝ)^12 → 0 ≤ X → X ≤ (H:ℝ)^8 →
    0 ≤ L → L ≤ (H:ℝ)^8 →
    W * r3TailCost G j X L δ ≤ ε

theorem rapid (T : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ j : ℕ, ∀ᶠ H : ℕ in atTop, Rapid H j ((H:ℝ)^η) (1/(H:ℝ)^T) :=
  r6_tail_cost G T 8 8 12 hη


/-- The uniform mixed range places the entire truncated sum at frequency zero.
The nonzero frequencies are all covered by the Schwartz tail. -/
private theorem mask_tail {H M n a Q d r : ℕ}
    (hm : 0 < M) (hn : 0 < n) (hq : 0 < Q) (hr : 0 < r) (hd : 0 < d)
    (hc : ∀ q, q.Coprime a → H.Coprime (q*d)) (j : ℕ) {X A Y : ℝ}
    (hx : ∀ q ∈ Ico Q (2*Q), ((q*d*r:ℕ):ℝ)/M ≤ X)
    (hA : 0 < A) (hy : A*X ≤ Y) (hem : r5Frequencies Y = ∅) :
    ‖∑ q ∈ Ico Q (2*Q), maskMix H M n d r a q‖ ≤ Q * ((r:ℝ)*tailCost j X A) := by
  refine (norm_sum_le _ _).trans ?_
  have hcard : (Ico Q (2*Q)).card = Q := by rw [Nat.card_Ico]; omega
  refine le_trans (b := ∑ _ ∈ Ico Q (2*Q), (r:ℝ)*tailCost j X A) ?_
    (le_of_eq (by rw [sum_const,nsmul_eq_mul,hcard]))
  refine sum_le_sum fun q hu => ?_
  have hp := hq.trans_le (mem_Ico.mp hu).1
  have hl := Nat.mul_pos hp hd
  have hr' := Nat.mul_pos hl hr
  have hqX := hx q hu
  have ht := tail_nonneg j (le_trans (by positivity) hqX) hA.le
  rw [maskMix]
  split
  · rename_i h
    have hz : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have he := wave_trunc hn hr' h.2 hm H j hqX hA hy
    rw [hem,sum_empty,add_zero] at he
    have hi : 1 ≤ ((q*d).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hl
    rw [mixed_single (hc q h.1)]
    refine le_trans (le_of_eq ?_) (mul_le_mul
      (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hi))
        he (norm_nonneg _) (show (0:ℝ) ≤ r by positivity))
    rw [← Complex.norm_natCast r, ← Complex.norm_natCast (q*d).totient, ← norm_inv,
      ← norm_mul, ← norm_mul, ← norm_neg]
    congr 1
    rw [Nat.cast_mul (q*d) r]
    field_simp
    ring
  · rw [norm_zero]
    positivity

private theorem move_mix_band {L Q : ℕ} (hev : Even L) (h : (qBand L Q).Nonempty) :
    qBand L Q = (Ico Q (2*Q)).filter (fun q => q.Coprime L) := by
  have h' : (r4Band Q).Nonempty := h.mono (filter_subset _ _)
  rw [qBand,r5_band_eq h']
  ext q
  rw [mem_filter,mem_filter,mem_filter]
  refine ⟨fun hq => ⟨hq.1.1,hq.2.symm⟩,?_⟩
  intro hq
  have ho : Odd q := Nat.coprime_two_right.mp
    (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp hev) hq.2)
  exact ⟨⟨hq.1,ho⟩,hq.2.symm⟩

private def moveMixMask (L M d e : ℕ) (A : ℕ → ℝ) (q : ℕ) (x y : ℕ × ℕ) :=
  if A x.1 = 0 then 0 else maskMix L M x.1 d x.2 (L*e*y.1) q

private theorem move_ite_sum (p : Prop) [Decidable p] (V : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℂ) :
    (if p then ∑ x ∈ V, f x else 0) = ∑ x ∈ V, if p then f x else 0 := by
  split <;> simp_all

private theorem move_mix_enlarge (H L M N R q d e : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    (if q.Coprime L then
      r5Pairs H N R q d e A ell (fun x _ => mixedTerm L M (q*d) x) else 0) =
    r5Pairs H N R 1 d e A ell (moveMixMask L M d e A q) := by
  let V := r4ZeroCoords H N R 1 d e
  have hV : r4ZeroCoords H N R q d e =
      V.filter (fun x => q.Coprime e ∧ q.Coprime x.1) := by
    ext x
    simp only [V,r4ZeroCoords,mem_filter,one_mul,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,
      Nat.coprime_comm (n := x.1) (m := q)]
    tauto
  unfold r5Pairs
  rw [hV]
  simp only [sum_filter]
  simp only [move_ite_sum]
  refine sum_congr rfl fun x hxV => ?_
  refine sum_congr rfl fun y _ => ?_
  have hh : q.Coprime (L*e*y.1) ∧ (q*d*x.2).Coprime x.1 ↔
      (q.Coprime L ∧ q.Coprime e ∧ q.Coprime x.1 ∧ q.Coprime y.1) ∧ (d*x.2).Coprime x.1 := by
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
    tauto
  have hx : (d*x.2).Coprime x.1 := by
    have ht := (mem_filter.mp (show x ∈ V from hxV)).2.2.2
    rw [one_mul] at ht
    exact ht.symm
  unfold moveMixMask maskMix
  by_cases ha : A x.1 = 0
  · simp [ha,r4ZeroTerm]
  · rw [ite_eq_right ha]
    by_cases h : q.Coprime (L*e*y.1) ∧ (q*d*x.2).Coprime x.1
    · obtain ⟨ho,he,hn,hb⟩ := (hh.mp h).1
      rw [ite_eq_left ho,ite_eq_left ⟨he,hn⟩,ite_eq_left ⟨he,hb⟩,ite_eq_left h]
    · rw [ite_eq_right h,mul_zero,ite_self]
      split
      · rename_i ho
        split
        · rename_i hn
          exact ite_eq_right (fun hb => h (hh.mpr ⟨⟨ho,hn.1,hn.2,hb.2⟩,hx⟩))
        · rfl
      · rfl

private def moveMixFull (L M Q d e : ℕ) (A : ℕ → ℝ) (x y : ℕ × ℕ) :=
  ∑ q ∈ Ico Q (2*Q), moveMixMask L M d e A q x y

private theorem move_mix_pairs (H L M N Q R d e : ℕ) (hev : Even L)
    (h : (qBand L Q).Nonempty) (A : ℕ → ℝ)
    (ell : ℕ → ℕ → ℂ) :
    (∑ q ∈ qBand L Q, r5Pairs H N R q d e A ell (fun x _ => mixedTerm L M (q*d) x)) =
    r5Pairs H N R 1 d e A ell (moveMixFull L M Q d e A) := by
  rw [move_mix_band hev h,sum_filter]
  simp_rw [move_mix_enlarge]
  unfold r5Pairs moveMixFull
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  split <;> simp [mul_sum]

private theorem move_mix_sum (H L M N Q D R : ℕ) (hev : Even L)
    (h : (qBand L Q).Nonempty) (A : ℕ → ℝ)
    (ell : ℕ → ℕ → ℂ) :
    mixedCost H L M N Q D R A ell =
    ∑ d ∈ dBand H L D, ∑ e ∈ r4Aux H N,
      (r5Pairs H N R 1 d e A ell (moveMixFull L M Q d e A)).re := by
  unfold mixedCost moveSum
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← move_mix_pairs H L M N Q R d e hev h A ell,Complex.re_sum]
  refine sum_congr rfl fun q _ => ?_
  split
  · rfl
  · rename_i hn
    rw [r5_pairs_aux_zero hn,Complex.zero_re]

private theorem move_mix_mask_bound {H L P M N Q D R d e i : ℕ} {A B : ℕ → ℝ}
    {x y : ℕ × ℕ} [hh : R6Large H]
    (hp : Physical H P M N B A) (hs : Scale H N Q D R)
    (hmix : Mixed H M Q D R) (hi : Rapid H i (r6BoxU H) (1/(H:ℝ)^2))
    (hLd : L.Coprime d)
    (hd : d ∈ r4Ds H D) (he : e ∈ r4Aux H N)
    (hx : x ∈ r4ZeroCoords H N R 1 d e) :
    ‖∑ q ∈ Ico Q (2*Q), maskMix L M x.1 d x.2 (L*e*y.1) q‖ ≤
      (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*(H:ℝ)^(1/10000:ℝ)) := by
  have hn₀ := hp.short
  have hm₀ : 0 < M := by have := hp.order;omega
  have hH : 0 < (H:ℝ) := r6_pos
  have hnH := (Nat.le_mul_of_pos_left N hm₀).trans hp.upper
  have hqH := (Nat.le_mul_of_pos_left Q (show 0 < 2 by decide)).trans (hs.qsmall.trans hnH)
  obtain ⟨hn,hr⟩ := mem_product.mp (mem_filter.mp hx).1
  have hn' : 0 < x.1 := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
  have hd' := (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  have he' := r4_aux_pos he
  have hr' := r4_zero_r_range hr
  have hmask : ∀ q : ℕ, q.Coprime (L*e*y.1) → L.Coprime (q*d) := by
    intro q hq
    have hqL := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hq).1).1
    exact Nat.coprime_mul_iff_right.mpr ⟨hqL.symm, hLd⟩
  let U := r6BoxU H
  have hu : 1 < U := Real.one_lt_rpow hh.large (by norm_num)
  have hu₀ : 0 < U := zero_lt_one.trans hu
  have hc : U^2 = (H:ℝ)^(2*r6η) := by
    rw [show U = r6BoxU H from rfl,r6_box_pow];norm_num [r6η]
  let X := 1/U^2
  have hw (q : ℕ) (hq : q ∈ Ico Q (2*Q)) : ((q*d*x.2:ℕ):ℝ)/M ≤ X := by
    have ht : q*d*x.2 ≤ 8*Q*D*R :=
      (Nat.mul_le_mul (Nat.mul_le_mul (mem_Ico.mp hq).2.le
        (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).2.le) hr'.2.2).trans_eq (by ring)
    unfold X
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm,hc]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by positivity)).trans hmix
  have h₀ : r5Frequencies (1/U) = ∅ := by
    have hf : ⌊1/U⌋ = (0:ℤ) := Int.floor_eq_zero_iff.mpr ⟨by positivity,(div_lt_one hu₀).mpr hu⟩
    rw [r5Frequencies,hf]; simp
  have hm := mask_tail (H := L) hm₀ hn' hs.qpos hr'.1 hd'
    hmask i hw hu₀ (show U*X ≤ 1/U by unfold X;exact le_of_eq (by field_simp)) h₀
  rw [← mul_assoc] at hm
  have hQ : R6Up H Q 1 := ⟨by positivity,by rw [Real.rpow_one];exact_mod_cast hqH⟩
  have hR : R6Up H x.2 1 := ⟨by positivity,by rw [Real.rpow_one];exact_mod_cast hr'.2.2.trans hs.cap⟩
  have hx' : X ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hu.le)
  have ht := hi ((Q:ℝ)*x.2) 1 X (by positivity) (by
    exact ((hQ.times hR).raise (b:=12) (by norm_num)).le.trans_eq (by norm_num))
    zero_le_one (one_le_pow₀ hh.large.le) (by unfold X;positivity) (hx'.trans (one_le_pow₀ hh.large.le))
  refine (hm.trans ht).trans ?_
  rw [hs.one,Nat.cast_one,one_pow,mul_one]
  have hq₀ := hs.qpos
  refine div_le_div₀ (by positivity) (by exact_mod_cast (show 1 ≤ M from hm₀)) (by positivity) ?_
  rw [sq]
  exact mul_le_mul (by exact_mod_cast hqH)
    ((r6_mono (H:=H) (show (1/10000:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
    (by positivity) (by positivity)

private def MoveMixInput : Prop :=
  ∀ P : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
    ∀ L : ℕ, 0 < L → L ≤ H →
    ∀ (M N : ℕ) (B A : ℕ → ℝ), Physical H P M N B A → ShortUnits L A →
    ∀ Q D R : ℕ, Scale H N Q D R → Mixed H M Q D R →
    ∀ d ∈ dBand H L D, ∀ e ∈ r4Aux H N, ∀ x ∈ r4ZeroCoords H N R 1 d e,
    ∀ y ∈ r4ZeroCoords H N R 1 d e,
      ‖moveMixFull L M Q d e A x y‖ ≤ (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*(H:ℝ)^(1/10000:ℝ))

private theorem move_mix_input : MoveMixInput := by
  intro P
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨i,hi⟩ := rapid 2 (show (0:ℝ) < 1/1000000 by norm_num)
  filter_upwards [ht.eventually hi, ht.eventually r6_large]
    with k hh hl H L hL hH M N B A hp hA Q D R hq hmix d hd e he x hx y hy
  have : R6Large H := hl
  by_cases ha : A x.1 = 0
  · simp only [moveMixFull,moveMixMask,ite_eq_left ha,sum_const_zero,norm_zero]
    positivity
  · simp only [moveMixFull,moveMixMask,ite_eq_right ha]
    exact move_mix_mask_bound hp hq hmix (y := y) hh
      (mem_filter.mp hd).2 (mem_filter.mp hd).1 he hx

private theorem move_mix_total {H L P J M N Q D R : ℕ} {A B : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (hev : Even L) (hp : Physical H P M N B A) (hℓ : R4Lambda J D R H ell)
    (h : R5BadScale H N Q D R 0) (hEN : 2*r4ZeroE H N ≤ N)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ d ∈ dBand H L D, ∀ e ∈ r4Aux H N,
      ∀ x ∈ r4ZeroCoords H N R 1 d e, ∀ y ∈ r4ZeroCoords H N R 1 d e,
      ‖moveMixFull L M Q d e A x y‖ ≤ C) :
    mixedCost H L M N Q D R A ell ≤ C*D*N^2*(Real.log H)^r5MixPow J := by
  have hL := Real.log_natCast_nonneg H
  rcases (qBand L Q).eq_empty_or_nonempty with hq|hq
  · simp only [mixedCost,moveSum,hq,sum_empty]
    positivity
  rw [move_mix_sum _ _ _ _ _ _ _ hev hq]
  let G (e : ℕ) := ∑ u ∈ range e, r5RowMass N A e u ^ 2
  let c := (Real.log H)^(2+2*r4ZeroLoss J)
  have hc : 0 ≤ c := by unfold c; positivity
  have hg (e : ℕ) : 0 ≤ G e := sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans (b := C * (c * ∑ d ∈ r4Ds H D, (d.divisors.card:ℝ)^(2*J)) *
      (∑ e ∈ r4Aux H N, G e)) ?_ ?_
  · rw [mul_sum (a := c),mul_sum (a := C),sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Ds H D))
      (fun d _ _ => mul_nonneg (by positivity) (sum_nonneg fun e _ => hg e)))
    refine sum_le_sum fun d hd => ?_
    have hdr := (mem_filter.mp hd).1
    rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    exact (Complex.re_le_norm _).trans
      ((r5_pairs_le (r4_aux_pos he) H N R 1 d A ell _ hC (hf d hd e he)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (r5_lambda_l1_sq hℓ h.hR h.hRH hdr h.hL) hC) (hg e)))
  · have hH : 0 < H := by have := h.hH; omega
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.d_moment J) hc) hC)
      (jt_aux_row_energy hp hH h.hL hEN) (sum_nonneg fun _ _ => hg _)
      (by positivity)).trans_eq ?_
    unfold c r5MixPow
    rw [pow_add (Real.log H) ((2+2*r4ZeroLoss J)+r4EnergyPow J) 530,
      pow_add (Real.log H) (2+2*r4ZeroLoss J) (r4EnergyPow J)]
    ring

variable {K : Contract}

theorem adjusted_mix : AdaptedBound K mixedCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [move_mix_input P,ht.eventually (jt_bad_scale 0),ht.eventually jt_energy_ranges,
    hn.eventually (abl_eventually_logPower_mul_le_rpow (r5MixPow J+a)
      (C := 1) (η := 1/10000) (by norm_num) (by norm_num))]
      with k hf hb hr hl H L hev hlo hhi M N B A hp hA hfit Q D R hs hmix ell hℓ _ _
  have h₀ : R5BadScale H N Q D R 0 := hb P M N Q D R B A hp hs
  have hEN := (hr P M N Q D R B A hp hs).1
  have hQ := hs.qpos
  have hD := hs.dpos
  have hL : 0 < Real.log H := zero_lt_two.trans_le h₀.hL
  change 1 * (Real.log H)^(r5MixPow J+a) ≤ (H:ℝ)^(1/10000:ℝ) at hl
  rw [one_mul,pow_add] at hl
  have hL₀ : 0 < L := by have := h₀.hH; omega
  refine (move_mix_total hev hp hℓ h₀ hEN (by positivity)
    (hf L hL₀ hhi M N B A hp hA Q D R hs hmix)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (mul_le_mul_of_nonneg_left hl (by positivity))) (Nat.cast_nonneg _))
      (sq_nonneg _)) (by positivity)).trans_eq ?_
  unfold r4V0
  field_simp

end BB.Move
end

end
