import K3.PrimeSums.RationalArcs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The mixed correlations -/

section
/-! Counting one arithmetic progression and intersecting congruences.
No hidden constants in the O(1) error for a model-model correlation. -/
open Finset
noncomputable section
namespace K3

def progressCount (L U m a : ℕ) : ℝ :=
  (((Ioc L U).filter (fun n => n ≡ a [MOD m])).card : ℝ)

theorem ap_range_error (B a : ℕ) {m : ℕ} (hm : 0 < m) :
    |(((range B).filter (fun n => n ≡ a [MOD m])).card:ℝ) - (B:ℝ)/m| ≤ 1 := by
  rw [← Nat.count_eq_card_filter_range,Nat.count_modEq_card B hm]
  have hlow : (↑(B/m:ℕ):ℝ) ≤ (B:ℝ)/m := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self _ _
  have hhi : (B:ℝ)/m ≤ (↑(B/m:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : B ≤ (B/m+1)*m := by
      rw [add_mul,one_mul,mul_comm (B/m)]
      have he := Nat.mod_add_div B m
      have ht := Nat.mod_lt B hm
      omega
    exact_mod_cast h1
  rw [Nat.cast_add]
  rw [abs_le]
  split <;> norm_num <;> constructor <;> linarith only [hlow,hhi]

theorem sum_Ioc_diff {R : Type*} [AddCommGroup R] {L U : ℕ} (h : L ≤ U) (f : ℕ → R) :
    (∑ n ∈ Ioc L U, f n) = (∑ n ∈ range (U+1), f n) - ∑ n ∈ range (L+1), f n := by
  rw [show Ioc L U = Ico (L+1) (U+1) by ext n;simp]
  exact sum_Ico_eq_sub _ (Nat.succ_le_succ h)

theorem progress_error {L U m : ℕ} (h : L ≤ U) (hm : 0 < m) (a : ℕ) :
    |progressCount L U m a - ((U:ℝ) - L)/m| ≤ 2 := by
  have he := sum_Ioc_diff h (fun n => if n ≡ a [MOD m] then (1:ℝ) else 0)
  simp only [sum_boole] at he
  have h1 := abs_le.mp (ap_range_error (U+1) a hm)
  have h2 := abs_le.mp (ap_range_error (L+1) a hm)
  rw [progressCount,he]
  simp only [Nat.cast_add,Nat.cast_one,add_div,sub_div] at h1 h2 ⊢
  rw [abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

theorem modEq_combine {d e u r : ℕ}
    (h1 : u ≡ 0 [MOD d]) (h2 : u ≡ r [MOD e]) (n : ℕ) :
    d ∣ n ∧ n ≡ r [MOD e] ↔ n ≡ u [MOD d.lcm e] := by
  constructor
  · intro h
    exact Nat.mod_lcm (h.1.modEq_zero_nat.trans h1.symm) (h.2.trans h2.symm)
  · intro h
    exact ⟨Nat.modEq_zero_iff_dvd.mp ((h.of_dvd (Nat.dvd_lcm_left d e)).trans h1),
      (h.of_dvd (Nat.dvd_lcm_right d e)).trans h2⟩

theorem modEq_pair {d e : ℕ} (hc : d.Coprime e) (r s : ℕ) :
    ∃ u : ℕ, (∀ n : ℕ, (n ≡ r [MOD d] ∧ n ≡ s [MOD e]) ↔ n ≡ u [MOD d*e]) ∧
      u ≡ r [MOD d] ∧ u ≡ s [MOD e] := by
  obtain ⟨u,h1,h2⟩ := Nat.chineseRemainder hc r s
  refine ⟨u,?_,h1,h2⟩
  intro n
  constructor
  · intro h
    rw [← hc.lcm_eq_mul]
    exact Nat.mod_lcm (h.1.trans h1.symm) (h.2.trans h2.symm)
  · intro h
    exact ⟨(h.of_dvd (dvd_mul_right _ _)).trans h1,
      (h.of_dvd (dvd_mul_left _ _)).trans h2⟩

theorem modEq_consistent {d e r n : ℕ} (h1 : d ∣ n) (h2 : n ≡ r [MOD e]) :
    d.gcd e ∣ r :=
  (h2.dvd_iff (Nat.gcd_dvd_right _ _)).mp ((Nat.gcd_dvd_left _ _).trans h1)

theorem joint_congruence {Q a d e r : ℕ} (h1 : Q.Coprime d) (h2 : Q.Coprime e)
    (hr : d.gcd e ∣ r) :
    ∃ u : ℕ, ∀ n, (n ≡ a [MOD Q] ∧ d ∣ n ∧ n ≡ r [MOD e]) ↔ n ≡ u [MOD Q*d.lcm e] := by
  obtain ⟨v,hv₁,hv₂⟩ := Nat.chineseRemainder' hr.zero_modEq_nat
  have hh : Q.Coprime (d.lcm e) :=
    (h1.mul_right h2).of_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  obtain ⟨u,hu,_,_⟩ := modEq_pair hh a v
  exact ⟨u,fun n => by rw [modEq_combine hv₁ hv₂,hu]⟩

end K3
end
end

/-! A finite partial summation lemma for decreasing real weights.
Only estimates for the unweighted partial sums are needed. -/
noncomputable section
open Finset
namespace K3

theorem decreasing_remainder {L U : ℕ} (hLU : L < U) (w a : ℕ → ℝ)
    {D : ℝ} (hw : ∀ k, L < k → k < U → w (k+1) ≤ w k)
    (ha : ∀ k, L < k → k ≤ U → |∑ n ∈ Ioc L k, a n| ≤ D) :
    |(∑ n ∈ Ioc L U, w n * a n) - w U * (∑ n ∈ Ioc L U, a n)| ≤
      (w (L+1) - w U) * D := by
  induction U, hLU using Nat.le_induction with
  | base => simp
  | succ U h ih =>
    have ht : L < U := h
    have hp := sub_nonneg.mpr (hw U ht (Nat.lt_succ_self _))
    have he := mul_le_mul_of_nonneg_left (ha U ht (Nat.le_succ U)) hp
    rw [← abs_of_nonneg hp, ← abs_mul,abs_of_nonneg hp] at he
    have hh := ih (fun k hk hx => hw k hk (Nat.lt_succ_of_lt hx))
      (fun k hk hx => ha k hk (Nat.le_succ_of_le hx))
    have hd : (∑ n ∈ Ioc L (U+1), w n * a n) - w (U+1) * (∑ n ∈ Ioc L (U+1),a n) =
        ((∑ n ∈ Ioc L U, w n * a n) - w U * (∑ n ∈ Ioc L U, a n)) +
        (w U - w (U+1)) * (∑ n ∈ Ioc L U, a n) := by
      rw [sum_Ioc_succ_top ht.le,sum_Ioc_succ_top ht.le]
      ring
    rw [hd]
    exact (abs_add_le _ _).trans ((add_le_add hh he).trans_eq (by ring))

theorem decreasing_sum_bound {L U : ℕ} (hLU : L < U) (w a : ℕ → ℝ)
    {D : ℝ} (hU : 0 ≤ w U) (hw : ∀ k, L < k → k < U → w (k+1) ≤ w k)
    (ha : ∀ k, L < k → k ≤ U → |∑ n ∈ Ioc L k, a n| ≤ D) :
    |∑ n ∈ Ioc L U, w n * a n| ≤ w (L+1) * D := by
  have he := decreasing_remainder hLU w a hw ha
  have ht := mul_le_mul_of_nonneg_left (ha U hLU le_rfl) hU
  rw [← abs_of_nonneg hU,← abs_mul,abs_of_nonneg hU] at ht
  have hs := (abs_add_le _ _).trans (add_le_add he ht)
  rw [sub_add_cancel] at hs
  exact hs.trans_eq (by ring)

end K3
end

/-! Removing prime powers uniformly in all reduced classes. The loss
N^0.0001 still permits summation over the N^0.499 model divisors. -/
noncomputable section
open Filter Finset ArithmeticFunction Chebyshev
namespace K3

def primeLog (n : ℕ) := if n.Prime then logn n else 0
def thetaEntry (m a n : ℕ) := if n ≡ a [MOD m] then primeLog n else 0
def thetaAP (m a X : ℕ) := ∑ n ∈ range (X+1), thetaEntry m a n

theorem theta_nonneg' (n : ℕ) : 0 ≤ primeLog n := by
  unfold primeLog
  exact ite_nonneg (Real.log_natCast_nonneg _) le_rfl

theorem theta_diff (n : ℕ) : vonMangoldt n - primeLog n =
    if ¬n.Prime then vonMangoldt n else 0 := by
  by_cases h : n.Prime
  · simp [primeLog,h,vonMangoldt_apply_prime h,logn]
  · simp [primeLog,h]

theorem theta_mangoldt_gap {N X : ℕ} (h : X ≤ N) (m a : ℕ) (hr : a < m) :
    0 ≤ dirichletMass m a X - thetaAP m a X ∧
    dirichletMass m a X - thetaAP m a X ≤ psi N - theta N := by
  have he : thetaAP m a X = apMass m a X primeLog := by
    simp only [thetaAP,thetaEntry,Nat.ModEq,Nat.mod_eq_of_lt hr,apMass,sum_filter]
  rw [dirichletMass,he,apMass,apMass,← sum_sub_distrib]
  simp_rw [theta_diff]
  rw [← sum_filter,psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
  refine ⟨sum_nonneg fun _ _ => vonMangoldt_nonneg,?_⟩
  have h0 : vonMangoldt 0 = 0 := by simp
  let s := ((range (X+1)).filter (fun k => k % m = a)).filter (fun n => ¬n.Prime)
  have hne : ∑ n ∈ s.erase 0, vonMangoldt n = ∑ n ∈ s, vonMangoldt n :=
    sum_subset (erase_subset _ _) fun n hn he => by
      have : n = 0 := by by_contra h;exact he (mem_erase.mpr ⟨h,hn⟩)
      rw [this,h0]
  rw [← hne]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
  intro n hn'
  obtain ⟨hn0,hn⟩ := mem_erase.mp hn'
  obtain ⟨hs,hp⟩ := mem_filter.mp hn
  have hu := mem_range.mp (mem_filter.mp hs).1
  exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),hp⟩

def thetaDiscrepancy (m a n : ℕ) := thetaEntry m a n - 1/(m.totient:ℝ)

theorem theta_interval {L U : ℕ} (h : L ≤ U) (m a : ℕ) :
    (∑ n ∈ Ioc L U, thetaDiscrepancy m a n) =
      (thetaAP m a U - U/(m.totient:ℝ)) - (thetaAP m a L - L/(m.totient:ℝ)) := by
  rw [sum_Ioc_diff h]
  simp only [thetaDiscrepancy,thetaAP,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  ring

def ThetaControl (N : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ N → ∀ a : ℕ, a.Coprime m →
    ∀ L U : ℕ, L ≤ U → U ≤ N →
    |∑ n ∈ Ioc L U, thetaDiscrepancy m a n| ≤ 4 * power N 0.5001

theorem powers_small_uniform :
    ∀ᶠ N : ℕ in atTop, psi N - theta N ≤ power N 0.5001 := by
  filter_upwards [absorb_log 1 2 (by norm_num : (0:ℝ)<0.0001),eventually_gt_atTop 0] with N he hn
  rw [pow_one] at he
  have h := psi_sub_theta_le (by exact_mod_cast (show 1 ≤ N from hn) : (1:ℝ) ≤ N)
  apply h.trans
  have hu := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg N)
  rw [Real.sqrt_eq_rpow] at hu
  refine le_trans (le_of_eq (by rw [Real.sqrt_eq_rpow]; unfold logn;ring)) (hu.trans_eq ?_)
  rw [← Real.rpow_add (by positivity),show (1/2:ℝ)+0.0001 = 0.5001 by norm_num]

theorem theta_control (hp : ProgressionError) : ∀ᶠ N : ℕ in atTop, ThetaControl N := by
  have h1 := progression_uniform hp (by norm_num : (0:ℝ)<0.0001)
  rw [show (1/2:ℝ)+0.0001 = 0.5001 by norm_num] at h1
  filter_upwards [h1,powers_small_uniform] with N hc hs
  intro m hm hN a ha L U h hU
  let r := a % m
  have hr : r < m := Nat.mod_lt a hm
  have hcop : r.Coprime m := by
    unfold r
    rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec,Nat.gcd_comm]
    exact ha
  have hu (X) (hX : X ≤ N) :
      |thetaAP m a X - (X:ℝ)/m.totient| ≤ 2 * power N 0.5001 := by
    have he : thetaAP m a X = thetaAP m r X := by
      simp only [thetaAP,thetaEntry,Nat.ModEq,Nat.mod_eq_of_lt hr]
      rfl
    rw [he]
    have ht := hc m hm hN X hX r (mem_range.mpr hr) hcop
    rw [apMain,ite_eq_left hcop,abs_le] at ht
    have hv := theta_mangoldt_gap hX m r hr
    rw [abs_le]
    constructor <;> linarith only [ht.1,ht.2,hv.1,hv.2,hs,power_nonneg N 0.5001]
  rw [theta_interval h]
  exact (abs_sub _ _).trans ((add_le_add (hu U hU) (hu L (h.trans hU))).trans_eq (by ring))

end K3
end

/-! Two ways of contracting the divisor weights of g. The same short
Ramanujan series is obtained for a prime and a model, and for two models.
At h=0 its value is the Selberg sum. -/
noncomputable section
open Finset ArithmeticFunction
open scoped Classical
namespace K3

def kernelMu (Q d : ℕ) : ℝ :=
  if d.Coprime Q then normalizedMu d else 0

def shortTerm (Q h r : ℕ) := kernelMu Q r ^ 2 * ramanujan r h
def shortSeries (R Q h : ℕ) := ∑ r ∈ Icc 1 R, shortTerm Q h r
def betaD (R Q d : ℕ) := omegaD R Q d / (d:ℝ)

theorem ram_divisor_sum (m h : ℕ) (_hm : 0 < m) :
    (∑ u ∈ m.divisors, ramanujan u h) = if m ∣ h then (m:ℝ) else 0 := by
  have he : (∑ u ∈ m.divisors, ramanujan u h) =
      ((∑ u ∈ m.divisors, (hit h * ArithmeticFunction.moebius) u : ℤ):ℝ) := by
    rw [Int.cast_sum]
    exact sum_congr rfl fun _ _ => ram_arith _ _
  rw [he,← coe_mul_zeta_apply,mul_assoc,moebius_mul_coe_zeta,mul_one]
  simp only [hit,coe_mk]
  split <;> simp

theorem ram_zero {r : ℕ} (hr : 0 < r) : ramanujan r 0 = r.totient := by
  have he (n : ℕ) (hn : 0 < n) : (∑ d ∈ n.divisors, ramanujan d 0) =
      ∑ d ∈ n.divisors, ((d.totient:ℕ):ℝ) := by
    rw [ram_divisor_sum _ _ hn,ite_eq_left (dvd_zero _),← Nat.cast_sum,Nat.sum_totient]
  induction r using Nat.strong_induction_on with
  | ind n ih =>
    have h1 := he n hr
    have hm : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hr.ne'⟩
    rw [← sum_erase_add _ _ hm,← sum_erase_add _ (fun d => (d.totient:ℝ)) hm] at h1
    have hh : (∑ d ∈ n.divisors.erase n, ramanujan d 0) =
        ∑ d ∈ n.divisors.erase n, (d.totient:ℝ) := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨h1,h2⟩ := mem_erase.mp hd
      exact ih d (lt_of_le_of_ne (Nat.le_of_dvd hr (Nat.dvd_of_mem_divisors h2)) h1)
        (Nat.pos_of_mem_divisors h2)
    rw [hh] at h1
    exact add_left_cancel h1

theorem beta_expand {d : ℕ} (hd : 0 < d) (R Q : ℕ) :
    betaD R Q d = ∑ l ∈ Icc 1 (R/d), kernelMu Q (l*d)*mu l := by
  rw [betaD,omegaD,sum_div]
  refine sum_congr rfl fun l _ => ?_
  rw [omegaTerm,kernelMu]
  split
  · rw [normalizedMu]
    have hp : (d:ℝ) ≠ 0 := by positivity
    field_simp
  · ring

theorem beta_select (R Q : ℕ) {u : ℕ} (hu : u ∈ Icc 1 R) :
    (∑ d ∈ Icc 1 R, if u ∣ d then betaD R Q d else 0) = kernelMu Q u := by
  let f := fun d l => if u ∣ d then kernelMu Q (l*d)*mu l else 0
  have he (d : ℕ) (hd : d ∈ Icc 1 R) :
      (if u ∣ d then betaD R Q d else 0) = ∑ l ∈ Icc 1 (R/d), f d l := by
    rw [beta_expand (mem_Icc.mp hd).1]
    by_cases h : u ∣ d <;> simp [f,h]
  rw [sum_congr rfl he,← divisor_grid R f]
  have h1 (r : ℕ) (hr : r ∈ Icc 1 R) :
      (∑ d ∈ r.divisors, f d (r/d)) = if u=r then kernelMu Q r else 0 := by
    have h := congrArg (fun v : ℝ => kernelMu Q r*v)
      (ram_selection (mem_Icc.mp hr).1 (mem_Icc.mp hu).1)
    simp only [mul_sum,mul_ite,mul_one,mul_zero] at h
    refine Eq.trans (sum_congr rfl fun d hd => ?_) h
    simp only [f,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
  rw [sum_congr rfl h1,sum_ite_eq_of_mem _ _ (kernelMu Q) hu]

theorem beta_swap (R Q : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ Icc 1 R, betaD R Q d * ∑ u ∈ d.divisors, f u) =
    ∑ u ∈ Icc 1 R, kernelMu Q u * f u := by
  have he (d : ℕ) (hd : d ∈ Icc 1 R) :
      betaD R Q d * (∑ u ∈ d.divisors, f u) =
        ∑ u ∈ Icc 1 R, (if u ∣ d then betaD R Q d else 0)*f u := by
    rw [grid_divisors hd,sum_filter,mul_sum]
    exact sum_congr rfl fun _ _ => by split <;> ring
  rw [sum_congr rfl he,sum_comm]
  exact sum_congr rfl fun u hu => by rw [← sum_mul,beta_select R Q hu]

theorem beta_prime (R Q h : ℕ) :
    (∑ d ∈ Icc 1 R, if h.Coprime d then omegaD R Q d / (d.totient:ℝ) else 0) =
      shortSeries R Q h := by
  have he (d : ℕ) (hd : d ∈ Icc 1 R) :
      (if h.Coprime d then omegaD R Q d / (d.totient:ℝ) else 0) =
        betaD R Q d * ∑ u ∈ d.divisors, normalizedMu u * ramanujan u h := by
    have hu := coprime_ram_sum d h
    change (∑ u ∈ d.divisors, normalizedMu u * ramanujan u h) = _ at hu
    rw [hu,betaD]
    have hp : (d:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (show 0 < d from (mem_Icc.mp hd).1)
    split
    · field_simp
    · ring
  rw [sum_congr rfl he,beta_swap R Q (fun u => normalizedMu u * ramanujan u h)]
  refine sum_congr rfl fun u _ => ?_
  rw [shortTerm,kernelMu]
  split <;> ring

def jointDensity (h d e : ℕ) : ℝ :=
  if d.gcd e ∣ h then 1 / (d.lcm e:ℝ) else 0

theorem beta_joint {d e : ℕ} (hd : 0 < d) (he : 0 < e) (R Q h : ℕ) :
    omegaD R Q d * omegaD R Q e * jointDensity h d e =
      betaD R Q d * betaD R Q e * ∑ u ∈ (d.gcd e).divisors, ramanujan u h := by
  rw [jointDensity,ram_divisor_sum _ _ (Nat.gcd_pos_of_pos_left _ hd),betaD,betaD]
  split
  · have hg := Nat.gcd_pos_of_pos_left e hd
    have hl := Nat.lcm_pos hd he
    have hv : (d.gcd e:ℝ)*d.lcm e = (d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm _ _
    field_simp
    linear_combination -omegaD R Q d * omegaD R Q e * hv
  · ring

theorem beta_model (R Q h : ℕ) :
    (∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R,
       omegaD R Q d * omegaD R Q e * jointDensity h d e) = shortSeries R Q h := by
  have he (d : ℕ) (hd : d ∈ Icc 1 R) (e : ℕ) (he : e ∈ Icc 1 R) :
      omegaD R Q d * omegaD R Q e * jointDensity h d e =
        ∑ u ∈ Icc 1 R, ((if u ∣ d then betaD R Q d else 0) *
          (if u ∣ e then betaD R Q e else 0) * ramanujan u h) := by
    have hg : d.gcd e ∈ Icc 1 R :=
      mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ (mem_Icc.mp hd).1,
        (Nat.le_of_dvd (mem_Icc.mp hd).1 (Nat.gcd_dvd_left _ _)).trans (mem_Icc.mp hd).2⟩
    rw [beta_joint (mem_Icc.mp hd).1 (mem_Icc.mp he).1,
      grid_divisors hg,sum_filter,mul_sum]
    apply sum_congr rfl
    intro u _
    by_cases h1 : u ∣ d <;> by_cases h2 : u ∣ e <;> simp [Nat.dvd_gcd_iff,h1,h2]
  rw [sum_congr rfl (fun d hd => sum_congr rfl (he d hd))]
  have swap (f : ℕ → ℕ → ℕ → ℝ) :
      (∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, ∑ u ∈ Icc 1 R, f d e u) =
        ∑ u ∈ Icc 1 R, ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, f d e u := by
    conv_lhs =>
      arg 2
      ext d
      rw [sum_comm]
    rw [sum_comm]
  rw [swap]
  refine sum_congr rfl fun u hu => ?_
  simp only [← sum_mul,← mul_sum,beta_select R Q hu,shortTerm,sq]

end K3
end

section
/-! Uniform estimates for the pair of divisibility conditions in the
model-model correlation. The compatibility check handles both signs
of a shift and also the diagonal h=0. -/
open Finset
noncomputable section
namespace K3

/-- For each modulus e the congruence e | f(n) must select one class
on the indicated interval. The gcd records its compatibility with
each first divisibility condition. -/
def Aligned (L U h : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ e : ℕ, 0 < e → ∃ r : ℕ, r.gcd e = h.gcd e ∧
    ∀ n ∈ Ioc L U, e ∣ f n ↔ n ≡ r [MOD e]

theorem compatible_gcd {d e h r : ℕ} (hr : r.gcd e = h.gcd e) :
    d.gcd e ∣ r ↔ d.gcd e ∣ h := by
  have h1 : d.gcd e ∣ e := Nat.gcd_dvd_right _ _
  exact ⟨fun g => ((Nat.dvd_gcd g h1).trans (dvd_of_eq hr)).trans (Nat.gcd_dvd_left _ _),
    fun g => ((Nat.dvd_gcd g h1).trans (dvd_of_eq hr.symm)).trans (Nat.gcd_dvd_left _ _)⟩

def jointSet (L U Q a d e : ℕ) (f : ℕ → ℕ) :=
  (Ioc L U).filter (fun n => n ≡ a [MOD Q] ∧ d ∣ n ∧ e ∣ f n)

theorem joint_count {L U Q h d e : ℕ} (a : ℕ) {f : ℕ → ℕ} (hf : Aligned L U h f)
    (hLU : L ≤ U) (hQ : 0 < Q) (hd : 0 < d) (he : 0 < e)
    (hc : d.Coprime Q) (hc' : e.Coprime Q) :
    |((jointSet L U Q a d e f).card:ℝ) - (((U:ℝ)-L)/Q)*jointDensity h d e| ≤ 2 := by
  obtain ⟨r,hr,hu⟩ := hf e he
  have hg : d.gcd e ∣ r ↔ d.gcd e ∣ h := compatible_gcd hr
  by_cases hh : d.gcd e ∣ h
  · obtain ⟨u,hw⟩ := joint_congruence (a:=a) hc.symm hc'.symm (hg.mpr hh)
    have hs : jointSet L U Q a d e f =
        (Ioc L U).filter (fun n => n ≡ u [MOD Q*d.lcm e]) := by
      exact filter_congr fun n hn => by rw [hu n hn,hw]
    have hp := progress_error hLU (Nat.mul_pos hQ (Nat.lcm_pos hd he)) u
    rw [jointDensity,ite_eq_left hh,hs]
    rw [progressCount,Nat.cast_mul] at hp
    convert hp using 3
    ring
  · have h0 : jointSet L U Q a d e f = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hn,_,h1,h2⟩ := mem_filter.mp hn
      exact hh (hg.mp (modEq_consistent h1 ((hu n hn).mp h2)))
    rw [jointDensity,ite_eq_right hh,h0]
    norm_num

theorem joint_weight {L U Q h d e : ℕ} (a : ℕ) {f : ℕ → ℕ} (hf : Aligned L U h f)
    (hLU : L ≤ U) (hQ : 0 < Q) (hd : 0 < d) (he : 0 < e) (R : ℕ) :
    |omegaD R Q d * omegaD R Q e * ((jointSet L U Q a d e f).card:ℝ) -
      (((U:ℝ)-L)/Q) * (omegaD R Q d * omegaD R Q e * jointDensity h d e)| ≤
      2 * |omegaD R Q d| * |omegaD R Q e| := by
  by_cases hc : d.Coprime Q
  case neg => simp [omega_zero hc]
  by_cases hc' : e.Coprime Q
  case neg => simp [omega_zero hc']
  rw [mul_left_comm (((U:ℝ)-L)/Q),← mul_sub,abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (joint_count a hf hLU hQ hd he hc hc')
    (by positivity)).trans_eq (by ring)

def classSum (L U Q a : ℕ) (f : ℕ → ℝ) :=
  ∑ n ∈ (Ioc L U).filter (fun n => n ≡ a [MOD Q]), f n

def modelPair (R Q L U a : ℕ) (f : ℕ → ℕ) :=
  classSum L U Q a fun n => unscaled R Q n * unscaled R Q (f n)

theorem modelPair_eq (R Q L U a : ℕ) (f : ℕ → ℕ) :
    modelPair R Q L U a f =
    ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R,
      omegaD R Q d * omegaD R Q e * ((jointSet L U Q a d e f).card:ℝ) := by
  unfold modelPair classSum
  simp only [coeff_expand,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  let s := (Ioc L U).filter (fun n => n ≡ a [MOD Q])
  have hs : jointSet L U Q a d e f = s.filter (fun n => d ∣ n ∧ e ∣ f n) := by
    ext n
    simp [jointSet,s,and_assoc]
  rw [hs,mul_comm _ (↑(s.filter _).card:ℝ),← nsmul_eq_mul,← sum_const]
  simp only [s,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases h1 : d ∣ n <;> by_cases h2 : e ∣ f n <;> simp [h1,h2]

theorem modelPair_error {L U Q h : ℕ} (a : ℕ) {f : ℕ → ℕ} (hf : Aligned L U h f)
    (hLU : L ≤ U) (hQ : 0 < Q) {N R : ℕ} (hr : R ≤ N) (hn : 1 ≤ logn N) :
    |modelPair R Q L U a f - (((U:ℝ)-L)/Q) * shortSeries R Q h| ≤
      72 * (R:ℝ)^2 * logn N ^4 := by
  rw [modelPair_eq,← beta_model,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ Icc 1 R, ∑ _e ∈ Icc 1 R, (2*(6*(logn N)^2)*(6*(logn N)^2)) := by
      refine sum_le_sum fun d hd => ?_
      rw [mul_sum,← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun e he => ?_
      have hd' := (mem_Icc.mp hd).1
      have he' := (mem_Icc.mp he).1
      apply (joint_weight (d:=d) (e:=e) a hf hLU hQ hd' he' R).trans
      exact mul_le_mul (mul_le_mul_of_nonneg_left (omega_bound Q hd' hr hn) (by norm_num))
        (omega_bound Q he' hr hn) (abs_nonneg _) (by positivity)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel];ring

end K3
end
end

/-! The log N-weighted prime counting measure on (L,U] in any single
reduced class. We keep the harmonic integral as a discrete sum. -/
noncomputable section
open Filter Finset
namespace K3

def logRatio (N n : ℕ) : ℝ := logn N / logn n

def primeLength (N L U : ℕ) :=
  ∑ n ∈ Ioc (max L (lowerEnd N)) U, logRatio N n

def PrimeControl (N : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ N → ∀ a : ℕ, a.Coprime m →
    ∀ L U : ℕ, U ≤ N →
    |classSum L U m a (P N) - primeLength N L U / m.totient| ≤ 8 * power N 0.5001

theorem ratio_nonneg (N n : ℕ) : 0 ≤ logRatio N n :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

theorem lower_log {N n : ℕ} (hu : n ≤ N) (hl : lowerEnd N < n)
    (hs : Real.sqrt N ≤ lowPoint N) (hn : 0 < logn N) :
    logn N / 2 ≤ logn n ∧ logn N - logn n ≤ 10 * Real.log (logn N) :=
  low_log hn hs ((window_iff N n).mpr ⟨hu,hl⟩).2

theorem ratio_le_two {N n : ℕ} (hu : n ≤ N) (hl : lowerEnd N < n)
    (hs : Real.sqrt N ≤ lowPoint N) (hn : 0 < logn N) : logRatio N n ≤ 2 := by
  have hp := (lower_log hu hl hs hn).1
  rw [logRatio,div_le_iff₀ (by linarith : 0 < logn n)]
  linarith only [hp]

theorem ratio_anti {N n : ℕ} (hu : n ≤ N) (hl : lowerEnd N < n)
    (hs : Real.sqrt N ≤ lowPoint N) (hn : 0 < logn N) :
    logRatio N (n+1) ≤ logRatio N n := by
  have hp := (lower_log hu hl hs hn).1
  have h1 : 0 < n := (Nat.zero_le _).trans_lt hl
  exact div_le_div_of_nonneg_left hn.le (by linarith : 0 < logn n)
    (Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_succ _)))

theorem primeLog_entry {N n : ℕ} (hu : n ≤ N) (hl : lowerEnd N < n)
    (hs : Real.sqrt N ≤ lowPoint N) (hn : 0 < logn N) :
    P N n = logRatio N n * primeLog n := by
  have he := (window_iff N n).mpr ⟨hu,hl⟩
  by_cases hp : n.Prime
  · have hv := (lower_log hu hl hs hn).1
    have h1 : admissible N n := ⟨hp,he⟩
    simp only [P,primeCount,ite_eq_left h1,Nat.cast_one,one_mul,logRatio,primeLog,
      ite_eq_left hp,div_mul_cancel₀ _ (by linarith : logn n ≠ 0)]
  have h1 : ¬admissible N n := fun h => hp h.1
  simp [P,primeCount,h1,primeLog,hp]

theorem P_off_low {N n : ℕ} (h : n ≤ lowerEnd N) : P N n = 0 := by
  have ht : ¬ admissible N n := fun ha => h.not_gt ((window_iff N n).mp ha.2).2
  simp [P,primeCount,ht]

theorem prime_class_sum {N L U m a : ℕ} (hU : U ≤ N) (hs : Real.sqrt N ≤ lowPoint N)
    (hn : 0 < logn N) :
    classSum L U m a (P N) - primeLength N L U / m.totient =
      ∑ n ∈ Ioc (max L (lowerEnd N)) U, logRatio N n * thetaDiscrepancy m a n := by
  have he : classSum L U m a (P N) =
      ∑ n ∈ Ioc (max L (lowerEnd N)) U, logRatio N n * thetaEntry m a n := by
    rw [classSum,sum_filter]
    have sub : Ioc (max L (lowerEnd N)) U ⊆ Ioc L U := by
      intro n hh;rw [mem_Ioc] at hh ⊢;omega
    have ho : ∀ n ∈ Ioc L U, n ∉ Ioc (max L (lowerEnd N)) U →
        (if n ≡ a [MOD m] then P N n else 0) = 0 := by
      intro n hu hl
      rw [mem_Ioc] at hu hl
      rw [P_off_low (by omega : n ≤ lowerEnd N),ite_self]
    rw [← sum_subset sub ho]
    refine sum_congr rfl fun n h => ?_
    obtain ⟨ha,hb⟩ := mem_Ioc.mp h
    rw [primeLog_entry (hb.trans hU) ((le_max_right _ _).trans_lt ha) hs hn,thetaEntry]
    split <;> simp
  rw [he,primeLength,sum_div,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by rw [thetaDiscrepancy];ring

theorem prime_control (hp : ProgressionError) :
    ∀ᶠ N : ℕ in atTop, PrimeControl N := by
  filter_upwards [theta_control hp,logn_pos,sqrt_cut] with N hc hn hs
  intro m hm hN a ha L U hU
  rw [prime_class_sum hU hs hn]
  let lo := max L (lowerEnd N)
  by_cases he : lo < U
  case neg =>
    rw [Ioc_eq_empty_of_le (le_of_not_gt he),sum_empty,abs_zero]
    exact mul_nonneg (by norm_num) (power_nonneg _ _)
  have h1 := decreasing_sum_bound he (logRatio N) (thetaDiscrepancy m a)
    (D:=4*power N 0.5001) (ratio_nonneg _ _)
    (fun k hk h => ratio_anti (h.le.trans hU)
      ((le_max_right _ _).trans_lt hk) hs hn)
    (fun k hk h => hc m hm hN a ha lo k hk.le (h.trans hU))
  have h2 := ratio_le_two (n:=lo+1) ((show lo+1 ≤ U from he).trans hU)
    (Nat.lt_succ_of_le (le_max_right _ _)) hs hn
  exact h1.trans ((mul_le_mul_of_nonneg_right h2
    (mul_nonneg (by norm_num) (power_nonneg _ _))).trans_eq (by ring))

end K3
end

/-! Evaluation of the prime-model correlation by the Chinese
remainder theorem and the proved prime counting estimate. -/
noncomputable section
open Finset Filter
namespace K3

def residuePrimes (N L U Q a d : ℕ) (f : ℕ → ℕ) :=
  ∑ n ∈ (Ioc L U).filter (fun n => n ≡ a [MOD Q] ∧ d ∣ f n), P N n

def primeModel (N L U Q a : ℕ) (f : ℕ → ℕ) :=
  classSum L U Q a fun n => P N n * unscaled (level N) Q (f n)

theorem primeModel_eq (N L U Q a : ℕ) (f : ℕ → ℕ) :
    primeModel N L U Q a f =
    ∑ d ∈ Icc 1 (level N), omegaD (level N) Q d * residuePrimes N L U Q a d f := by
  simp only [primeModel,classSum,coeff_expand,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [residuePrimes,mul_sum,sum_filter,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases h1 : n ≡ a [MOD Q] <;> by_cases h2 : d ∣ f n <;> simp [h1,h2,mul_comm]

theorem level_product (Q : ℕ) :
    ∀ᶠ N : ℕ in atTop, Q*level N ≤ N := by
  filter_upwards [const_power Q (by norm_num : (0:ℝ)<0.501),
    eventually_gt_atTop 0] with N hc hn
  have h := mul_le_mul hc (level_real N) (Nat.cast_nonneg _) (power_nonneg _ _)
  rw [← Nat.cast_mul,power_mul hn,show (0.501:ℝ)+0.499=1 by norm_num,power,Real.rpow_one] at h
  exact_mod_cast h

theorem admissible_above {N n : ℕ} (hN : 0 < N) (hs : Real.sqrt N ≤ lowPoint N)
    (hp : admissible N n) : level N < n := by
  have h : (level N:ℝ) ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact (level_real N).trans (power_mono hN (by norm_num))
  exact_mod_cast ((h.trans hs).trans_lt hp.2.2)

theorem inadmissible_nonunit {N n d : ℕ} (hn : 0 < N) (hs : Real.sqrt N ≤ lowPoint N)
    (hd : 0 < d) (hle : d ≤ level N) (h : ¬n.Coprime d) :
    P N n = 0 := by
  have ht : ¬admissible N n := by
    intro hp
    exact (admissible_above hn hs hp).not_ge
      ((Nat.le_of_dvd hd (not_not.mp (hp.1.coprime_iff_not_dvd.not.mp h))).trans hle)
  simp [P,primeCount,ht]

theorem residuePrime_error {N L U Q a d h : ℕ} {f : ℕ → ℕ} (hf : Aligned L U h f)
    (hn : 0 < N) (hs : Real.sqrt N ≤ lowPoint N) (hc : PrimeControl N)
    (hU : U ≤ N) (hQ : 0 < Q) (ha : a.Coprime Q) (hsize : Q*level N ≤ N)
    (hd : d ∈ Icc 1 (level N)) (hdq : d.Coprime Q) :
    |residuePrimes N L U Q a d f -
     (if h.Coprime d then primeLength N L U / ((Q.totient:ℝ)*d.totient) else 0)| ≤
     8*power N 0.5001 := by
  obtain ⟨hp,hlt⟩ := mem_Icc.mp hd
  obtain ⟨r,hr,hf'⟩ := hf d hp
  by_cases hh : h.Coprime d
  · obtain ⟨u,hu,h1,h2⟩ := modEq_pair hdq.symm a r
    have hcop : u.Coprime (Q*d) := by
      rw [Nat.coprime_mul_iff_right,Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,
        h1.gcd_eq,h2.gcd_eq,hr]
      exact ⟨ha,hh⟩
    have he : residuePrimes N L U Q a d f = classSum L U (Q*d) u (P N) := by
      unfold residuePrimes classSum
      apply sum_congr _ (fun _ _ => rfl)
      exact filter_congr fun n h => by rw [hf' n h,hu]
    have hctrl := hc (Q*d) (Nat.mul_pos hQ hp)
      ((Nat.mul_le_mul_left _ hlt).trans hsize) u hcop L U hU
    rw [Nat.totient_mul hdq.symm,Nat.cast_mul] at hctrl
    rw [he,ite_eq_left hh]
    exact hctrl
  · have he : residuePrimes N L U Q a d f = 0 := by
      refine sum_eq_zero fun n h' => ?_
      have hnr := (hf' n (mem_filter.mp h').1).mp (mem_filter.mp h').2.2
      refine inadmissible_nonunit hn hs hp hlt ?_
      rw [Nat.coprime_iff_gcd_eq_one,hnr.gcd_eq,hr]
      exact hh
    rw [he,ite_eq_right hh,sub_zero,abs_zero]
    exact mul_nonneg (by norm_num) (power_nonneg _ _)

theorem primeModel_error {N L U Q a h : ℕ} {f : ℕ → ℕ} (hf : Aligned L U h f)
    (hn : 0 < N) (hl : 1 ≤ logn N) (hs : Real.sqrt N ≤ lowPoint N)
    (hc : PrimeControl N) (hU : U ≤ N) (hQ : 0 < Q)
    (ha : a.Coprime Q) (hsize : Q*level N ≤ N) :
    |primeModel N L U Q a f -
        (primeLength N L U / Q.totient)*shortSeries (level N) Q h| ≤
        (level N:ℝ) * (48*logn N ^2 * power N 0.5001) := by
  rw [primeModel_eq,← beta_prime,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ Icc 1 (level N), (48*logn N ^2 * power N 0.5001) := by
      refine sum_le_sum fun d hd => ?_
      by_cases hq : d.Coprime Q
      case neg =>
        simp only [omega_zero hq,zero_mul,zero_div,ite_self,mul_zero,sub_zero,abs_zero]
        exact mul_nonneg (by positivity) (power_nonneg _ _)
      have ht := residuePrime_error hf hn hs hc hU hQ ha hsize hd hq
      have he := mul_le_mul (omega_bound Q (mem_Icc.mp hd).1 (level_le N) hl)
        ht (abs_nonneg _) (by positivity)
      rw [← abs_mul] at he
      have e1 : omegaD (level N) Q d * residuePrimes N L U Q a d f -
          primeLength N L U / Q.totient *
          (if h.Coprime d then omegaD (level N) Q d / (d.totient:ℝ) else 0) =
         omegaD (level N) Q d * (residuePrimes N L U Q a d f -
          (if h.Coprime d then primeLength N L U /
            ((Q.totient:ℝ)*d.totient) else 0)) := by
        split <;> simp only [div_eq_mul_inv,mul_inv] <;> ring
      rw [e1]
      exact he.trans_eq (by ring)
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]

end K3
end

/-! A uniform absolutely summable majorant for the partial singular
series. The constant in the tail bound is independent of Q and h. -/
noncomputable section
open Finset Filter
namespace K3

def zetaBound := ∑' k : ℕ, power k (-1.5)

theorem zetaBound_nonneg : 0 ≤ zetaBound := tsum_nonneg fun _ => power_nonneg _ _

theorem power_sum_bound (M : ℕ) :
    (∑ k ∈ Icc 1 M, power k (-1.5)) ≤ zetaBound := by
  have hs : Summable fun k : ℕ => power k (-1.5) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  exact hs.sum_le_tsum _ (fun _ _ => power_nonneg _ _)

theorem totient_ratio_global {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n:ℝ)/n.totient ≤ C*power n e := by
  obtain ⟨B,h⟩ := eventually_atTop.mp (totient_uniform he)
  refine ⟨(B:ℝ)+1,by positivity,?_⟩
  intro n hn
  have h1 : 1 ≤ power n e := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ n from hn)) he.le
  have h2 : (1:ℝ) ≤ (B:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) B]
  by_cases hb : B ≤ n
  · exact (h n hb n hn le_rfl).trans (le_mul_of_one_le_left (power_nonneg _ _) h2)
  · have hp : (1:ℝ) ≤ n.totient :=
      by exact_mod_cast (show 1 ≤ n.totient from Nat.totient_pos.mpr hn)
    exact (div_le_self (Nat.cast_nonneg _) hp).trans
      (((Nat.cast_le.mpr (le_of_not_ge hb)).trans (le_add_of_nonneg_right zero_le_one)).trans
        (le_mul_of_one_le_right (by positivity) h1))

theorem kernelMu_le (Q r : ℕ) : |kernelMu Q r| ≤ 1 / r.totient := by
  unfold kernelMu normalizedMu
  split
  · rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) r.totient)]
    exact div_le_div_of_nonneg_right (mu_le _) (by positivity)
  · rw [abs_zero];positivity

theorem kernelMu_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ Q r : ℕ, 0 < r →
      power r 0.25 * (kernelMu Q r)^2 ≤ C * power r (-1.5) := by
  obtain ⟨c,hc,h⟩ := totient_ratio_global (by norm_num : (0:ℝ)<0.125)
  refine ⟨c^2,by positivity,?_⟩
  intro Q r hr
  have hk := mul_le_mul_of_nonneg_left (kernelMu_le Q r) (Nat.cast_nonneg r)
  rw [← mul_div_assoc,mul_one] at hk
  have ht := hk.trans (h r hr)
  have hu := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,mul_pow, sq_abs,power_pow hr] at hu
  have hs : (0:ℝ) < r := by positivity
  apply (mul_le_mul_iff_right₀ (show 0 < (r:ℝ)^2 by positivity)).mp
  rw [mul_left_comm ((r:ℝ)^2)]
  refine (mul_le_mul_of_nonneg_left hu (power_nonneg _ _)).trans_eq ?_
  rw [mul_left_comm (power _ _) (c^2), mul_left_comm ((r:ℝ)^2) (c^2)]
  have he : (r:ℝ)^2 = power r 2 := by simp [power]
  rw [he,power_mul hr,power_mul hr]
  norm_num

theorem ram_bound {h : ℕ} (hh : h ≠ 0) (r : ℕ) :
    |ramanujan r h| ≤ ∑ d ∈ h.divisors, if d ∣ r then (d:ℝ) else 0 := by
  have he : (r.gcd h).divisors = h.divisors.filter fun d => d ∣ r := by
    have hp := Nat.gcd_pos_of_pos_right r (Nat.pos_of_ne_zero hh)
    ext d
    simp [Nat.mem_divisors,hp.ne',hh,Nat.dvd_gcd_iff,and_comm]
  rw [← sum_filter,ramanujan,he]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun d _ => ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (mu_le _)

theorem ram_series_multiple {d : ℕ} (hd : 0 < d) (M : ℕ) :
    (∑ r ∈ Icc 1 M, power r (-1.5) * (if d ∣ r then (d:ℝ) else 0)) ≤ zetaBound := by
  simp only [mul_ite,mul_zero,← sum_filter]
  by_cases h : d ≤ M
  · have he := grid_multiples (N:=M) (s:=d) (mem_Icc.mpr ⟨hd,h⟩)
    have hi : Function.Injective fun k : ℕ => k*d := fun _ _ h => Nat.eq_of_mul_eq_mul_right hd h
    rw [he,sum_image hi.injOn]
    refine le_trans ?_ (power_sum_bound (M/d))
    refine sum_le_sum fun k _ => ?_
    have hu : power d (-1.5) * d ≤ 1 := by
      have hp := power_mono hd (by norm_num : (-1.5:ℝ)+1 ≤ 0)
      rw [← power_mul hd,show power d 1 = (d:ℝ) from Real.rpow_one _] at hp
      simpa only [power,Real.rpow_zero] using hp
    rw [power,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),mul_assoc]
    exact mul_le_of_le_one_right (power_nonneg _ _) hu
  · have he : (Icc 1 M).filter (fun r => d ∣ r) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun r hr => h
        ((Nat.le_of_dvd (mem_Icc.mp (mem_filter.mp hr).1).1 (mem_filter.mp hr).2).trans
          (mem_Icc.mp (mem_filter.mp hr).1).2)
    rw [he,sum_empty]
    exact zetaBound_nonneg

theorem ram_sum_bound {h : ℕ} (hh : h ≠ 0) (M : ℕ) :
    (∑ r ∈ Icc 1 M, power r (-1.5) * |ramanujan r h|) ≤ h.divisors.card * zetaBound := by
  have he := sum_le_sum (s:=Icc 1 M) (fun r _ =>
    mul_le_mul_of_nonneg_left (ram_bound hh r) (power_nonneg r (-1.5)))
  simp only [mul_sum] at he
  apply he.trans
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun d hd => ram_series_multiple (Nat.pos_of_mem_divisors hd) M

theorem uniform_series_prefix :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q h M : ℕ, h ≠ 0 →
      (∑ r ∈ Icc 1 M, power r 0.25 * |shortTerm Q h r|) ≤ C * h.divisors.card := by
  obtain ⟨C,hC,h⟩ := kernelMu_uniform
  refine ⟨C*zetaBound,mul_nonneg hC.le zetaBound_nonneg,?_⟩
  intro Q n M hn
  have he := mul_le_mul_of_nonneg_left (ram_sum_bound hn M) hC.le
  rw [mul_sum] at he
  refine le_trans (le_trans ?_ he) (le_of_eq (by ring))
  refine sum_le_sum fun r hr => ?_
  rw [shortTerm,abs_mul,abs_of_nonneg (sq_nonneg _),← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h Q r (mem_Icc.mp hr).1) (abs_nonneg _)

end K3
end

/-! The Ramanujan series is the Euler product of §3. The arithmetic
function is zero at zero. Its value at h=0 is handled separately. -/
noncomputable section
open Finset Filter ArithmeticFunction
open scoped Topology
namespace K3

theorem kernelMu_zero (Q : ℕ) : kernelMu Q 0 = 0 := by
  simp [kernelMu,normalizedMu,mu]

theorem short_zero (Q h : ℕ) : shortTerm Q h 0 = 0 := by
  rw [shortTerm,kernelMu_zero];ring

theorem short_one (Q h : ℕ) : shortTerm Q h 1 = 1 := by
  simp [shortTerm,kernelMu,normalizedMu,mu,ram_one]

def ramAF (Q h : ℕ) : ArithmeticFunction ℝ :=
  ⟨shortTerm Q h,short_zero Q h⟩

theorem ramAF_apply (Q h n : ℕ) : ramAF Q h n = shortTerm Q h n := rfl

theorem kernelMu_mul (Q : ℕ) {a b : ℕ} (h : a.Coprime b) :
    kernelMu Q (a*b) = kernelMu Q a * kernelMu Q b := by
  rw [kernelMu,kernelMu,kernelMu,normalized_mul h]
  split_ifs with hab ha hb ha hb hb
    <;> first | ring1 | (simp only [Nat.coprime_mul_iff_left] at *;tauto)

theorem ram_multiplicative (Q h : ℕ) : (ramAF Q h).IsMultiplicative := by
  refine ⟨short_one _ _,?_⟩
  intro a b hc
  rw [ramAF_apply,ramAF_apply,ramAF_apply,shortTerm,shortTerm,shortTerm,
    kernelMu_mul Q hc,ram_mul_of_coprime h hc]
  ring

theorem ram_short_range (Q h M : ℕ) :
    ∑ r ∈ range (M+1), shortTerm Q h r = shortSeries M Q h := by
  rw [show range (M+1) = Icc 0 M by ext;simp,
    ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),short_zero,zero_add,
    show Ioc 0 M = Icc 1 M by ext n;simp;omega]
  rfl

theorem ram_summable (Q : ℕ) {h : ℕ} (hh : h ≠ 0) :
    Summable fun n => ‖ramAF Q h n‖ := by
  obtain ⟨C,hC,hb⟩ := uniform_series_prefix
  apply summable_of_sum_range_le (c:=C*h.divisors.card) (fun _ => norm_nonneg _)
  intro M
  cases M with
  | zero => rw [range_zero,sum_empty];positivity
  | succ m =>
    rw [show range (m+1) = Icc 0 m by ext;simp,
      ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),ramAF_apply,short_zero,norm_zero,zero_add,
      show Ioc 0 m = Icc 1 m by ext n;simp;omega]
    refine le_trans (sum_le_sum (fun r hr => ?_)) (hb Q h m hh)
    rw [ramAF_apply,Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_rpow (by exact_mod_cast (mem_Icc.mp hr).1) (by norm_num))

theorem ram_powers (Q h : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑' j : ℕ, ramAF Q h (p^j) = 1 + shortTerm Q h p := by
  rw [tsum_eq_sum (s:=range 2)]
  · simp [Finset.sum_range_succ,ramAF_apply,short_one]
  · intro j hj
    rw [mem_range] at hj
    have h1 : j ≠ 0 := by omega
    have h2 : j ≠ 1 := by omega
    simp [ramAF_apply,shortTerm,kernelMu,normalizedMu,mu,
      moebius_apply_prime_pow hp h1,h2]

theorem ram_local {b : ℕ} (hb : 2 ≤ b) (h : ℕ) {p : ℕ} (hp : p.Prime) :
    1 + shortTerm (2*primorialOdd b) h p = eulerFactor (2*primorialOdd b) h p := by
  by_cases hd : p ∣ 2*primorialOdd b
  · have hc := mt hp.coprime_iff_not_dvd.mp (not_not.mpr hd)
    simp [shortTerm,kernelMu,hc,eulerFactor,hd]
  have hc := hp.coprime_iff_not_dvd.mpr hd
  have hh := (threshold_prime hb hp).mp hd
  have hr : (2:ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  have hu : (p:ℝ)-2 ≠ 0 := by linarith
  have hv : (p:ℝ)-1 ≠ 0 := by linarith
  rw [shortTerm,kernelMu,ite_eq_left hc]
  by_cases ht : p ∣ h <;>
    simp [normalizedMu,mu,ram_prime h hp,moebius_apply_prime hp,
      Nat.totient_prime hp, Nat.cast_sub hp.one_le,eulerFactor,hp,hd,ht] <;> field_simp <;> ring

theorem ram_product {b : ℕ} (hb : 2 ≤ b) (h Y : ℕ) :
    (∏ p ∈ Nat.primesBelow (Y+1), ∑' j : ℕ, ramAF (2*primorialOdd b) h (p^j)) =
      prodQ b Y h := by
  let Q := 2*primorialOdd b
  have he : Nat.primesBelow (Y+1) = (range (Y+1)).filter Nat.Prime := by
    ext p;simp [Nat.mem_primesBelow]
  rw [he,prodQ]
  calc
    _ = ∏ p ∈ (range (Y+1)).filter Nat.Prime, eulerFactor Q h p := by
      refine prod_congr rfl fun p hp => ?_
      exact (ram_powers Q h (mem_filter.mp hp).2).trans
        (ram_local hb h (mem_filter.mp hp).2)
    _ = ∏ p ∈ range (Y+1), eulerFactor Q h p := by
      refine prod_subset (filter_subset _ _) ?_
      intro p hp hn
      have h0 : ¬p.Prime := fun h => hn (mem_filter.mpr ⟨hp,h⟩)
      simp [eulerFactor,h0]
    _ = _ := by
      symm
      refine prod_subset (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hi).2)) ?_
      intro p hp hn
      have h0 : ¬ b < p := fun ht => hn
        (mem_Ioc.mpr ⟨ht,Nat.le_of_lt_succ (mem_range.mp hp)⟩)
      rw [euler_split hb]
      simp [baseline,localLoss,gain,h0]

theorem ram_series_eq {b h : ℕ} (hb : 2 ≤ b) (hh : h ≠ 0) :
    (∑' r, shortTerm (2*primorialOdd b) h r) = series (2*primorialOdd b) h := by
  have hs := (ram_multiplicative (2*primorialOdd b) h).eulerProduct
    (ram_summable _ hh)
  have hu := hs.comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def,ram_product hb] at hu
  exact tendsto_nhds_unique hu (partial_series hb hh)

end K3
end

/-! The cutoff R in (3.3) can be removed uniformly in every nonzero
shift of absolute value at most N. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace K3

theorem short_limit {b h : ℕ} (hb : 2 ≤ b) (hh : h ≠ 0) :
    Tendsto (fun M => shortSeries M (2*primorialOdd b) h) atTop
      (𝓝 (series (2*primorialOdd b) h)) := by
  have hs : Summable (shortTerm (2*primorialOdd b) h) := (ram_summable _ hh).of_norm
  have he := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,ram_short_range,ram_series_eq hb hh] using he

theorem short_difference {M R : ℕ} (h : R ≤ M) (Q n : ℕ) :
    power R 0.25 * |shortSeries R Q n - shortSeries M Q n| ≤
    ∑ j ∈ Icc 1 M, power j 0.25 * |shortTerm Q n j| := by
  have he : Icc 1 M = Ioc 0 M := by ext;simp;omega
  have hf : Icc 1 R = Ioc 0 R := by ext;simp;omega
  have hu := sum_Ioc_consecutive (shortTerm Q n) (Nat.zero_le _) h
  rw [shortSeries,shortSeries,he,hf,← hu,sub_add_cancel_left,abs_neg]
  have ha := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs (shortTerm Q n) (Ioc R M))
    (power_nonneg R 0.25)
  rw [mul_sum] at ha
  refine ha.trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (s:=Ioc R M) (f:=fun j => power j 0.25 * |shortTerm Q n j|) (Ioc_subset_Ioc (Nat.zero_le R) le_rfl)
    (fun j _ _ => mul_nonneg (power_nonneg _ _) (abs_nonneg _))))
  refine sum_le_sum fun j hj => ?_
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr (mem_Ioc.mp hj).1.le) (by norm_num)) (abs_nonneg _)

theorem short_tail :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b h R : ℕ, 2 ≤ b → h ≠ 0 →
      power R 0.25 * |shortSeries R (2*primorialOdd b) h - series (2*primorialOdd b) h| ≤
        C * h.divisors.card := by
  obtain ⟨C,hC,h⟩ := uniform_series_prefix
  refine ⟨C,hC,?_⟩
  intro b n R hb hn
  refine le_of_tendsto (((tendsto_const_nhds
    (x:=shortSeries R (2*primorialOdd b) n)).sub (short_limit hb hn)).abs.const_mul _) ?_
  filter_upwards [eventually_ge_atTop R] with M hm
  exact (short_difference hm (2*primorialOdd b) n).trans (h _ n M hn)

theorem level_lower : ∀ᶠ N : ℕ in atTop, power N 0.4 ≤ (level N:ℝ) := by
  filter_upwards [const_power 2 (by norm_num : (0:ℝ)<0.099),eventually_gt_atTop 0] with N hc hn
  have h1 : 1 ≤ power N 0.4 := Real.one_le_rpow (by exact_mod_cast
    (show 1 ≤ N from hn)) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right hc (power_nonneg N 0.4)
  rw [power_mul hn, show (0.099:ℝ)+0.4=1/2-0.001 by norm_num] at h2
  have h3 : power N (1/2-0.001) < (level N:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [h1,h2,h3]

theorem level_top : Tendsto level atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro b
  filter_upwards [level_lower,const_power b (by norm_num : (0:ℝ)<0.4)] with N hN hc
  exact Nat.cast_le.mp (hc.trans hN)

theorem uniform_short :
    ∀ᶠ N : ℕ in atTop, ∀ b h : ℕ, 2 ≤ b → 0 < h → h ≤ N →
      |shortSeries (level N) (2*primorialOdd b) h - series (2*primorialOdd b) h| ≤
        power N (-0.05) := by
  obtain ⟨C,hC,hb⟩ := short_tail
  filter_upwards [level_lower,eventually_gt_atTop 0,const_power C (by norm_num : (0:ℝ)<0.01),
    tau_uniform (by norm_num : (0:ℝ)<0.04) 1 le_rfl] with N hl hn hc ht
  intro b h h1 h2 h3
  have hu : power N 0.1 ≤ power (level N) 0.25 := by
    have ho := Real.rpow_le_rpow (power_nonneg _ _) hl (by norm_num : (0:ℝ) ≤ 0.25)
    rw [power,← Real.rpow_mul (Nat.cast_nonneg _),
      show (0.4:ℝ)*0.25=0.1 by norm_num] at ho
    exact ho
  have he := ht h h2 h3
  rw [pow_one] at he
  apply (mul_le_mul_iff_right₀ (power_pos hn 0.1)).mp
  refine (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans
    ((hb b h _ h1 h2.ne').trans ?_)
  exact (mul_le_mul hc he (Nat.cast_nonneg _) (power_nonneg _ _)).trans_eq
    (by rw [power_mul hn,power_mul hn];norm_num)

end K3
end
