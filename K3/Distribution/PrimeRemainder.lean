import K3.Distribution.PrimeEstimate

/-! # From the prime discrepancy to the sieve remainder

On the prime interval every modulus in the support is smaller
than the prime. The coprimality indicator in the expected value
is thus identically one. -/

noncomputable section
open Finset Filter K3.Rosser
open scoped Classical
namespace K3.Pair.Factors

variable {N Q a h d : ℕ} {v : Form}

def remainder (N Q a h : ℕ) : Test := fun d =>
  (Triples.defect N Q a h d:ℂ) - (logn N:ℂ)^2 * high N (centredPrimes N Q a h) d

theorem support_below : ∀ᶠ N : ℕ in atTop, power N 0.60 ≤ lowPoint N := by
  filter_upwards [absorb_log 10 1 (by norm_num : (0:ℝ)<0.40),
    logn_pos,eventually_gt_atTop 0] with N hl hp hn
  rw [one_mul] at hl
  apply (le_div_iff₀ (show 0 < logn N^10 by positivity)).mpr
  exact (mul_le_mul_of_nonneg_left hl (power_nonneg N 0.60)).trans_eq
    (by rw [power_mul hn,show (0.60:ℝ)+0.40=1 by norm_num,power_one])

theorem class_weight (N Q a : ℕ) :
    classSum 0 N Q a (P N) = ∑ _ ∈ primeSet N Q a, logn N := by
  rw [primeSet,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hm : admissible N n <;> simp [P,primeCount,logn,hm]

theorem prime_diff (hl : power N 0.60 ≤ lowPoint N) (hd : 0 < d)
    (hx : (d:ℝ) ≤ power N 0.60) (h : ℕ) {n : ℕ} (hm : admissible N n) :
    (delta h n d:ℂ) = (hits (n+h) d:ℂ) - (d.totient:ℂ)⁻¹ := by
  have ht : d < n := by exact_mod_cast (hx.trans hl).trans_lt hm.2.2
  have he := Nat.coprime_of_lt_prime hd.ne' ht hm.1
  rw [delta,if_pos he]
  simp [hits]

theorem remainder_large (hl : power N 0.60 ≤ lowPoint N) (hd : 0 < d)
    (hx : (d:ℝ) ≤ power N 0.60) (hu : switchLevel N ≤ (d:ℝ)) (a h Q : ℕ) :
    remainder N Q a h d = (logn N:ℂ) * ((classSum 0 N Q a (P N) - volume N Q : ℝ):ℂ) *
      (d.totient:ℂ)⁻¹ := by
  have he : centredPrimes N Q a h d =
      ∑ n ∈ primeSet N Q a, ((hits (n+h) d:ℂ) - (d.totient:ℂ)⁻¹) :=
    sum_congr rfl fun _ hn => prime_diff hl hd hx h (mem_filter.mp hn).2
  rw [remainder,high,ite_eq_left hu,he,Triples.defect_eq,class_weight]
  simp only [sum_sub_distrib,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_sum,Triples.average,one_div,Complex.ofReal_inv,Complex.ofReal_natCast,
    sum_const,nsmul_eq_mul]
  ring

end K3.Pair.Factors
end

noncomputable section
open Finset Filter K3.Rosser
open scoped Classical
namespace K3.Pair.Factors

variable {N Q a h d : ℕ} {v : Form}

/-- The two terms count the small moduli and the expected values,
respectively. Their coefficients are controlled by the same prime
progression estimate. -/
def allowance (N d : ℕ) : ℝ :=
  (if (d:ℝ) < switchLevel N then 1 else 0) + (d.totient:ℝ)⁻¹

theorem remainder_point (hl : power N 0.60 ≤ lowPoint N)
    (hc : underControl N Q) (hr : PrimeRange N Q a h)
    (hp : |classSum 0 N Q a (P N) - volume N Q| ≤ distCost N)
    (hd : 0 < d) (hx : (d:ℝ) ≤ power N 0.60) (hq : d.Coprime (Q*h)) :
    ‖remainder N Q a h d‖ ≤ logn N * distCost N * allowance N d := by
  have hn : 0 ≤ logn N := Real.log_natCast_nonneg _
  rcases lt_or_ge (d:ℝ) (switchLevel N) with hu|hu
  · rw [remainder,high,ite_eq_right hu.not_ge,mul_zero,sub_zero,Complex.norm_real,
      Real.norm_eq_abs,Triples.defect,Triples.average,one_div,← div_eq_mul_inv,
      abs_mul,abs_of_nonneg hn,allowance,ite_eq_left hu]
    apply (mul_le_mul_of_nonneg_left (hc a h hr.first d hd hu.le hq) hn).trans
    exact le_mul_of_one_le_right (mul_nonneg hn (by
      unfold distCost;exact mul_nonneg (by norm_num) (power_nonneg _ _)))
      (le_add_of_nonneg_right (by positivity))
  · rw [remainder_large hl hd hx hu,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hn,norm_inv,Complex.norm_natCast,
      allowance,ite_eq_right hu.not_gt,zero_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hn) (by positivity)

theorem total_allowance {X : Bag} (hx : X ⊆ Icc 1 N) (hl : 1 ≤ logn N) :
    ∑ d ∈ X, allowance N d ≤ switchLevel N + 6*logn N^2 := by
  simp only [allowance,sum_add_distrib,sum_boole]
  apply add_le_add
  · have hs : X.filter (fun d : ℕ => (d:ℝ) < switchLevel N) ⊆ Icc (1:ℕ) ⌊switchLevel N⌋₊ := by
      intro d hd
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp (hx h₁)).1,Nat.le_floor h₂.le⟩
    apply (Nat.cast_le.mpr (card_le_card hs)).trans
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (power_nonneg _ _)
  · exact (sum_le_sum_of_subset_of_nonneg hx (fun d _ _ => by positivity)).trans
      (Rosser.sum_inv_phi le_rfl hl)

theorem remainder_bound (hq : 0 < Q) (primes : ProgressionError) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a h, PrimeRange N Q a h → ∀ v,
      Control (Q*h) 0 (power N 0.60) (cap N 3) v → ‖v (remainder N Q a h)‖ ≤ ε*N := by
  filter_upwards [support_below,underControl_of_progression hq primes,prime_control primes,
    logn_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop Q,
    log_power_small 4 216 (by norm_num : (0.9996:ℝ)<1) (half_pos he),
    log_power_small 6 1296 (by norm_num : (0.5001:ℝ)<1) (half_pos he)]
    with N hl hc hp ht hN e₁ e₂ a h hr v hv
  obtain ⟨X,c,hx,hu,rfl⟩ := hv
  have hn := hq.trans_le hN
  have ha := hp _ hq hN _ hr.first 0 N le_rfl
  have hpos := zero_lt_one.trans_le ht
  have hd : 0 ≤ distCost N := mul_nonneg (by norm_num) (power_nonneg _ _)
  have hm := total_allowance (hx.bound hn (by norm_num)) ht
  have hcap := zero_lt_one.trans_le (cap_le ht 3)
  refine (norm_sum_le _ _).trans (le_trans ?_ ((mul_le_mul_of_nonneg_left hm
    (by positivity : (0:ℝ) ≤ cap N 3 * (logn N * distCost N))).trans ?_))
  · rw [mul_sum]
    refine sum_le_sum fun d h' => ?_
    rw [norm_mul,mul_assoc]
    obtain ⟨hp',hr',_,hu'⟩ := hx d h'
    exact mul_le_mul (hu d h') (remainder_point hl hc hr ha hp' hu' hr') (norm_nonneg _) hcap.le
  · refine le_trans ?_ ((add_le_add e₁ e₂).trans_eq (by ring))
    rw [show (0.9996:ℝ) = 0.5001 + 0.4995 by norm_num,← power_mul hn]
    unfold cap distCost switchLevel
    exact le_of_eq (by ring)

theorem Control.sub {L : ℕ} {W D C : ℝ} (hv : Control L W D C v) (f g : Test) :
    v (fun d => f d - g d) = v f - v g := by
  obtain ⟨_,_,_,_,rfl⟩ := hv
  simp only [series,mul_sub,sum_sub_distrib]

theorem Control.smul {L : ℕ} {W D C : ℝ} (hv : Control L W D C v) (a : ℂ) (f : Test) :
    v (fun d => a * f d) = a * v f := by
  obtain ⟨_,_,_,_,rfl⟩ := hv
  simp only [series,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

open Goldbach.Dyadic2k.HighModulus in
/-- The sum of the discrepancy on large moduli and the two elementary
remainders gives exactly the prime-pair normalization in (A.4). -/
theorem prime_law_of_shells (hq : 0 < Q) (primes : ProgressionError)
    (law : ∀ {w : ℝ}, 0 < w → ∀ k : ℕ, MR.ShellBound r6η (Fixed Q w k)) :
    PrimeLaw Q := by
  intro w hw k ε he
  filter_upwards [large_primes hq (law hw k) (half_pos he),
    remainder_bound hq primes (half_pos he)] with N hg hr a h hh v hv
  have hu := hr a h hh v hv.support
  unfold remainder at hu
  rw [hv.support.sub,hv.support.smul] at hu
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hu (hg a h hh v hv)).trans_eq (by ring))

end K3.Pair.Factors
end
