import K3.Distribution.PrimePowers

/-! # The centred discrepancy of primes in I

Only a single prime-power error is paid because we have already grouped
the moduli. The proof applies separately to the two real projections. -/

noncomputable section
open Finset Filter ArithmeticFunction Chebyshev Goldbach.Dyadic2k.HighModulus
open scoped Classical
namespace K3.Pair.Factors

variable {Q k : ℕ} {w ε : ℝ}

theorem prime_power_loss (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ Q a h, PrimeRange N Q a h → ∀ v,
    Control (Q*h) 0 (power N 0.60) (cap N 3) v →
    ∀ scalarPart : ℂ →ₗ[ℝ] ℝ, (∀ z, |scalarPart z| ≤ ‖z‖) →
    (logn N)^2 * |(∑ n ∈ Ioc (lowerEnd N) N, mangoldtSum N Q a h scalarPart v n)
      - scalarPart (v (high N (centredPrimes N Q a h)))| ≤ ε*N := by
  filter_upwards [logn_top.eventually_ge_atTop 1,large_prime_cut,eventually_gt_atTop 0,
    project_uniform,powers_small_uniform,log_power_small 5 54
    (by norm_num : (0.6001:ℝ)<1) he] with N hl hc hn hp hpow hsmall Q a h hr v hv scalarPart hpart
  let V := Ioc (lowerEnd N) N
  let K := 2*cap N 3*power N 0.1
  have hn' := zero_lt_one.trans_le hl
  have hK : 0 ≤ K := by unfold K cap power; positivity
  have h1 : ∑ n ∈ V, (vonMangoldt n-primeLog n) ≤ power N 0.5001 := by
    simp_rw [theta_diff]
    rw [←sum_filter]
    rw [psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at hpow
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _
      (Ioc_subset_Ioc_left (Nat.zero_le _))) (fun _ _ _ => vonMangoldt_nonneg)).trans hpow
  rw [clean_primes hl hc hr hv,←sum_sub_distrib]
  have bound (n) (hi : n ∈ V) :
      |mangoldtSum N Q a h scalarPart v n - (logn n)⁻¹*(primeLog n*projected N Q a h scalarPart v n)| ≤
      (vonMangoldt n - primeLog n)*K := by
    have h0 : 0 ≤ vonMangoldt n - primeLog n := by
      rw [theta_diff]; split
      · exact vonMangoldt_nonneg
      · exact le_rfl
    have hl' : 1 ≤ logn n := by
      have hu : (N:ℝ)/(Real.log N)^10 < n := (admissible_cut hi).2
      have h4 : 3 ≤ n := by exact_mod_cast hc.trans hu
      exact (by linarith only [Real.log_three_gt_d9] : (1:ℝ) ≤ Real.log 3).trans
        (Real.log_le_log (by norm_num) (by exact_mod_cast h4))
    rw [mangoldtSum,←mul_sub,←sub_mul,abs_mul,abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hl')),abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hl')).trans
      (mul_le_mul_of_nonneg_left (hp _ _ _ hr _ hv scalarPart hpart n hi) h0)
  refine le_trans (mul_le_mul_of_nonneg_left
    ((abs_sum_le_sum_abs ..).trans (sum_le_sum bound)) (sq_nonneg _)) ?_
  rw [← sum_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h1 hK) (sq_nonneg _)) (le_trans (le_of_eq ?_) hsmall)
  rw [show (0.6001:ℝ) = 0.5001+0.1 by norm_num,← power_mul hn]
  unfold K cap
  ring

theorem real_primes (hq : 0 < Q) (law : MR.ShellBound r6η (Fixed Q w k))
    (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a h, PrimeRange N Q a h → ∀ v, Factored N (Q*h) w k v →
      ∀ scalarPart : ℂ →ₗ[ℝ] ℝ, (∀ z, |scalarPart z| ≤ ‖z‖) →
      (logn N)^2 * |scalarPart (v (high N (centredPrimes N Q a h)))| ≤ ε*N := by
  filter_upwards [prime_power_loss (half_pos he),mangoldt_bound hq law (half_pos he)]
    with N herr hm a h hr v hv scalarPart hpart
  have ht := herr Q a h hr v hv.support scalarPart hpart
  have hb := hm a h hr v hv scalarPart hpart
  have hsum (s t : ℝ) : |t| ≤ |s| + |s-t| := by
    simpa only [sub_sub_cancel] using abs_sub s (s-t)
  refine le_trans (mul_le_mul_of_nonneg_left (hsum
    (∑ n ∈ Ioc (lowerEnd N) N, mangoldtSum N Q a h scalarPart v n) _) (sq_nonneg _)) ?_
  rw [mul_add]
  exact (add_le_add hb ht).trans_eq (by ring)

theorem large_primes (hq : 0 < Q) (law : MR.ShellBound r6η (Fixed Q w k)) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a h, PrimeRange N Q a h → ∀ v, Factored N (Q*h) w k v →
      ‖(logn N:ℂ)^2 * v (high N (centredPrimes N Q a h))‖ ≤ ε*N := by
  filter_upwards [real_primes hq law (half_pos he)] with N hc a h hr v hv
  have ht := hc a h hr v hv
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.log_natCast_nonneg N)]
  apply (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) (sq_nonneg _)).trans
  rw [mul_add]
  exact (add_le_add (ht Complex.reLm Complex.abs_re_le_norm)
    (ht Complex.imLm Complex.abs_im_le_norm)).trans_eq (by ring)

end K3.Pair.Factors
end
