import K3.Distribution.DyadicPrimeSum

/-! # Removing powers of primes after summing in the modulus

The discrepancy at n is bounded in terms of the divisors of n+h.
Taking the modulus sum first avoids summing a prime-power error once
for every modulus. -/

noncomputable section
open Finset Filter ArithmeticFunction Chebyshev
open scoped Classical
namespace K3.Pair.Factors

variable {N Q a h k n : ℕ} {v : Form} {scalarPart : ℂ →ₗ[ℝ] ℝ} {w : ℝ}

def centredPrimes (N Q a h : ℕ) : Test :=
  fun d => ∑ n ∈ primeSet N Q a, (delta h n d : ℂ)

theorem delta_le (h n d : ℕ) : |delta h n d| ≤
    (if d ∣ n+h then 1 else 0) + (d.totient:ℝ)⁻¹ := by
  unfold delta
  refine (abs_sub ..).trans ?_
  split_ifs <;> simp [abs_of_nonneg, inv_nonneg]

theorem projected_estimate (hn : 0 < N) (hl : 1 ≤ logn N) (hn' : 0 < n)
    (hv : Control (Q*h) 0 (power N 0.60) (cap N 3) v)
    (hpart : ∀ z, |scalarPart z| ≤ ‖z‖) :
    |projected N Q a h scalarPart v n| ≤ cap N 3 * ((↑(n+h).divisors.card:ℝ) + 6*logn N^2) := by
  have hcap := zero_le_one.trans (cap_le hl 3)
  unfold projected
  split
  · obtain ⟨X,b,hx,hb,rfl⟩ := hv
    refine (hpart _).trans ((norm_sum_le _ _).trans ?_)
    have hd : (X.filter (fun d => d ∣ n+h)).card ≤ (n+h).divisors.card := by
      apply card_le_card
      exact fun _ g => Nat.mem_divisors.mpr ⟨(mem_filter.mp g).2,(Nat.add_pos_left hn' h).ne'⟩
    have ht : ∑ d ∈ X, (d.totient:ℝ)⁻¹ ≤ 6*logn N^2 :=
      (sum_le_sum_of_subset_of_nonneg (hx.bound hn (by norm_num))
        (fun _ _ _ => by positivity)).trans (Rosser.sum_inv_phi le_rfl hl)
    have hu : (∑ d ∈ X, ((if d ∣ n+h then (1:ℝ) else 0)+(d.totient:ℝ)⁻¹)) ≤
        (↑(n+h).divisors.card:ℝ)+6*logn N^2 := by
      rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact add_le_add (Nat.cast_le.mpr hd) ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hcap)
    rw [mul_sum]
    refine sum_le_sum fun d i => ?_
    rw [norm_mul]
    apply mul_le_mul (hb d i) _ (norm_nonneg _) hcap
    unfold high
    split
    · rw [Complex.norm_real,Real.norm_eq_abs]
      exact delta_le ..
    · rw [norm_zero]
      split <;> positivity
  · rw [abs_zero]; positivity

theorem divisor_range : ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ 2*N →
    (m.divisors.card:ℝ) ≤ power N 0.1 := by
  have ht : Tendsto (fun N : ℕ => 2*N) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun _ => Nat.le_mul_of_pos_left _ (by decide)) tendsto_id
  filter_upwards [ht.eventually (tau_uniform (by norm_num : (0:ℝ)<0.05) 1 (by decide)),
    eventually_ge_atTop 2] with N h hn m hp hu
  have hv := h m hp hu
  rw [pow_one] at hv
  apply hv.trans
  have h1 : (↑(2*N:ℕ):ℝ) ≤ (N:ℝ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul_right N hn
  apply (Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0:ℝ) ≤ 0.05)).trans
  rw [←Real.rpow_natCast_mul (by positivity)]
  norm_num [power]

theorem admissible_cut (hn : n ∈ Ioc (lowerEnd N) N) : inWindow N n :=
  (window_iff N n).mpr ⟨(mem_Ioc.mp hn).2,(mem_Ioc.mp hn).1⟩

theorem project_uniform : ∀ᶠ N : ℕ in atTop, ∀ Q a h, PrimeRange N Q a h → ∀ v,
    Control (Q*h) 0 (power N 0.60) (cap N 3) v →
    ∀ scalarPart : ℂ →ₗ[ℝ] ℝ, (∀ z, |scalarPart z| ≤ ‖z‖) → ∀ n ∈ Ioc (lowerEnd N) N,
    |projected N Q a h scalarPart v n| ≤ 2*cap N 3*power N 0.1 := by
  filter_upwards [divisor_range,logn_top.eventually_ge_atTop 1,eventually_gt_atTop 0,
    absorb_log 2 6 (by norm_num : (0:ℝ)<0.1)]
    with N hd hl hn hc Q a h hr v hv scalarPart hpart n hI
  have hu : h ≤ N := Nat.cast_le (α:=ℝ) |>.mp
    (hr.small.trans (div_le_self (by positivity) (one_le_pow₀ hl)))
  have hp := Nat.zero_lt_of_lt (mem_Ioc.mp hI).1
  refine (projected_estimate hn hl hp hv hpart).trans ?_
  have hj := hd (n+h) (Nat.add_pos_left hp _) (by have := (mem_Ioc.mp hI).2;omega)
  exact (mul_le_mul_of_nonneg_left (add_le_add hj hc)
    (zero_le_one.trans (cap_le hl 3))).trans_eq (by ring)

theorem clean_primes (hl : 1 ≤ logn N) (hc : 2 < lowPoint N) (hr : PrimeRange N Q a h)
    (hv : Control (Q*h) 0 (power N 0.60) (cap N 3) v) (scalarPart : ℂ →ₗ[ℝ] ℝ) :
    scalarPart (v (high N (centredPrimes N Q a h))) =
    ∑ n ∈ Ioc (lowerEnd N) N, (logn n)⁻¹ * (primeLog n * projected N Q a h scalarPart v n) := by
  have he : primeSet N Q a = (Ioc (lowerEnd N) N).filter
      (fun n => n.Prime ∧ n%Q = a%Q) := by
    ext n
    have hj : admissible N n ↔ n.Prime ∧ n ≤ N ∧ lowerEnd N < n :=
      and_congr_right' (window_iff N n)
    rw [primeSet,mem_filter,Rosser.population,mem_filter,mem_Ioc,hj,mem_filter,mem_Ioc]
    change ((0 < n ∧ n ≤ N) ∧ n%Q = a%Q) ∧ n.Prime ∧ n ≤ N ∧ lowerEnd N < n ↔ _
    exact ⟨fun t => ⟨⟨t.2.2.2,t.2.2.1⟩,t.2.1,t.1.2⟩,
      fun t => ⟨⟨⟨Nat.zero_lt_of_lt t.1.1,t.1.2⟩,t.2.2⟩,t.2.1,t.1.2,t.1.1⟩⟩
  have eq : v (high N (centredPrimes N Q a h)) =
      ∑ n ∈ primeSet N Q a, v (high N (fun d => delta h n d)) := by
    obtain ⟨X,b,_,_,rfl⟩ := hv
    simp only [series,high,centredPrimes,mul_ite,mul_zero,mul_sum]
    rw [sum_comm (s:=primeSet N Q a)]
    refine sum_congr rfl fun d _ => ?_
    split <;> simp
  rw [eq,map_sum,he,sum_filter]
  refine sum_congr rfl fun n hi => ?_
  have hu := (admissible_cut hi).2
  have hn : 2 < n := by exact_mod_cast hc.trans hu
  have hh : h < n := Nat.cast_lt (α:=ℝ) |>.mp ((hr.small.trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (zero_lt_one.trans_le hl) 10)
      (pow_le_pow_right₀ hl (by decide : 10 ≤ 20)))).trans_lt hu)
  by_cases hp : n.Prime
  · have ht := ((Nat.coprime_of_lt_prime (by decide) hn hp).mul_right
      (Nat.coprime_of_lt_prime hr.pos.ne' hh hp)).symm
    have hl' := Real.log_pos (by exact_mod_cast (show 1<n by omega) : 1 < (n:ℝ))
    by_cases ha : n%Q = a%Q <;> simp [projected,primeLog,hp,ht,ha,logn,hl'.ne',←mul_assoc]
  simp [primeLog,hp]

end K3.Pair.Factors
end
