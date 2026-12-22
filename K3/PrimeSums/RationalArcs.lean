import K3.Transfer.Decomposition
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Rational frequencies of the divisor model and the prime sum -/

/-! Expansion (3.5) and the exact progression formula for the Fourier
transform of the model g. The fixed primes are kept separate. -/
noncomputable section
open Finset Filter
namespace K3

def omegaTerm (Q d l : ℕ) : ℝ :=
  if (l*d).Coprime Q then
    mu (l*d) * ((d:ℝ)*mu l) / ((l*d).totient:ℝ) else 0

def omegaD (R Q d : ℕ) := ∑ l ∈ Icc 1 (R/d), omegaTerm Q d l

def unscaled (R Q n : ℕ) : ℝ :=
  ∑ r ∈ (Icc 1 R).filter (fun r => r.Coprime Q), mu r * ramanujan r n / (r.totient:ℝ)

theorem coeff_expand (R Q n : ℕ) :
    unscaled R Q n = ∑ d ∈ Icc 1 R, if d ∣ n then omegaD R Q d else 0 := by
  let f := fun d l => if d ∣ n then omegaTerm Q d l else 0
  have he (r : ℕ) (hr : r ∈ Icc 1 R) :
      (if r.Coprime Q then mu r * ramanujan r n / r.totient else 0) =
        ∑ d ∈ r.divisors, f d (r/d) := by
    have hp : 0 < r := (mem_Icc.mp hr).1
    have ha : (r.gcd n).divisors = r.divisors.filter fun d => d ∣ n := by
      have hg := Nat.gcd_pos_of_pos_left n hp
      ext d
      simp [Nat.mem_divisors,hp.ne',hg.ne',Nat.dvd_gcd_iff]
    rw [ramanujan,ha,mul_sum,sum_div]
    unfold f
    rw [← sum_filter]
    by_cases hc : r.Coprime Q
    · rw [ite_eq_left hc]
      refine sum_congr rfl fun d hd => ?_
      rw [omegaTerm,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1),
        ite_eq_left hc]
    · rw [ite_eq_right hc]
      symm
      refine sum_eq_zero fun d hd => ?_
      rw [omegaTerm,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1),
        ite_eq_right hc]
  rw [unscaled,sum_filter,sum_congr rfl he,divisor_grid R f]
  exact sum_congr rfl fun d _ => by unfold f omegaD;split <;> simp_all only [sum_const_zero]

theorem omega_zero {R Q d : ℕ} (h : ¬ d.Coprime Q) : omegaD R Q d = 0 := by
  apply sum_eq_zero
  intro l _
  exact ite_eq_right (fun hu : (l*d).Coprime Q =>
    h (hu.of_dvd_left (dvd_mul_left _ _)))

theorem level_le (N : ℕ) : level N ≤ N := by
  by_cases hn : 0 < N
  · exact Nat.floor_le_of_le ((power_mono hn (by norm_num : (1/2:ℝ)-0.001 ≤ 1)).trans_eq
      (Real.rpow_one _))
  have h : N=0 := by omega
  rw [h,level,Nat.cast_zero,Real.zero_rpow (by norm_num),Nat.floor_zero]

theorem level_real (N : ℕ) : (level N:ℝ) ≤ power N 0.499 := by
  unfold level
  rw [show (1/2:ℝ)-0.001=0.499 by norm_num]
  exact Nat.floor_le (power_nonneg _ _)

theorem model_point {N n : ℕ} (q : ℕ) (hn : n ∈ Icc 1 N) :
    model N q n =
      ((↑(2*q:ℕ):ℝ)/(↑(2*q:ℕ).totient:ℝ)) *
        (if n.Coprime (2*q) then 1 else 0) * unscaled (level N) (2*q) n := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  by_cases h : n.Coprime (2*q) <;> simp [model,h1,h2,h,unscaled]

theorem model_mobius {N n : ℕ} (q : ℕ) [NeZero q] (hn : n ∈ Icc 1 N) :
    model N q n =
    ((↑(2*q:ℕ):ℝ)/(↑(2*q:ℕ).totient:ℝ)) *
      ∑ t ∈ (2*q).divisors, ∑ d ∈ Icc 1 (level N),
        if d*t ∣ n then mu t * omegaD (level N) (2*q) d else 0 := by
  have hq : 0 < 2*q := by have := NeZero.pos q;positivity
  rw [model_point q hn,← coprime_mu hq, coeff_expand,mul_assoc,sum_mul]
  apply congrArg (fun v : ℝ => ((↑(2*q:ℕ):ℝ)/(↑(2*q:ℕ).totient:ℝ))*v)
  refine sum_congr rfl fun t ht => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d.Coprime (2*q)
  · have hc := hd.of_dvd_right (Nat.dvd_of_mem_divisors ht)
    have he : d*t ∣ n ↔ d ∣ n ∧ t ∣ n :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩,
        fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases h1 : t ∣ n <;> by_cases h2 : d ∣ n <;> simp [he,h1,h2]
  · simp [omega_zero hd]

def modelLine (N q t : ℕ) (x : Torus) : ℂ :=
  ∑ d ∈ Icc 1 (level N), (omegaD (level N) (2*q) d:ℂ) * block (d*t) (N/(d*t)) x

theorem model_poly (N q : ℕ) [NeZero q] (x : Torus) :
    poly N (model N q) x = (((↑(2*q:ℕ):ℝ)/(↑(2*q:ℕ).totient:ℝ):ℝ):ℂ) *
      ∑ t ∈ (2*q).divisors, (mu t:ℂ) * modelLine N q t x := by
  let c : ℂ := (((↑(2*q:ℕ):ℝ)/(↑(2*q:ℕ).totient:ℝ):ℝ):ℂ)
  let a := fun n t d => if d*t ∣ n then mu t * omegaD (level N) (2*q) d else (0:ℝ)
  have he (n : ℕ) (hn : n ∈ Icc 1 N) :
      (model N q n:ℂ)*wave n x =
        c*(∑ t ∈ (2*q).divisors, ∑ d ∈ Icc 1 (level N), (a n t d:ℂ)*wave n x) := by
    rw [model_mobius q hn]
    simp only [a,c,Complex.ofReal_mul,Complex.ofReal_sum,mul_assoc,sum_mul]
  rw [poly,show range (N+1) = Icc 0 N by ext;simp,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)]
  have h0 : model N q 0 = 0 := by simp [model]
  rw [h0,Complex.ofReal_zero,zero_mul,zero_add,show Ioc 0 N = Icc 1 N by ext n;simp;omega,
    sum_congr rfl he,← mul_sum, sum_comm]
  refine congrArg (fun z : ℂ => c*z) ?_
  refine sum_congr rfl fun t ht => ?_
  rw [sum_comm,modelLine,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [← multiples_sum _ _ (Nat.mul_pos (mem_Icc.mp hd).1 (Nat.pos_of_mem_divisors ht)),
    mul_sum,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  unfold a
  split <;> push_cast <;> ring

end K3
end

/-! The fixed-modulus Ramanujan expansion. The prime-power calculation
in coprime_ram_sum is adapted from A. D. Droll, DigitsRamanujanAuxModel,
revision b9a1090c, Apache 2.0 (vendor/Orders-LICENSE). The argument here
starts with the real divisor formula K3.ramanujan. -/
noncomputable section
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace K3

theorem ram_by_divisors (q n : ℕ) :
    ramanujan q n = ∑ d ∈ q.divisors,
      if d ∣ n then (d:ℝ) * mu (q/d) else 0 := by
  by_cases h : q=0
  · subst q
    simp [ramanujan,mu]
  have he : (q.gcd n).divisors = q.divisors.filter fun d => d ∣ n := by
    have hg := Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero h)
    ext d
    simp [Nat.mem_divisors,h,hg.ne',Nat.dvd_gcd_iff]
  rw [ramanujan,he,sum_filter]

def hit (n : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun d => if d ∣ n then (d:ℤ) else 0,by simp⟩

theorem hit_multiplicative (n : ℕ) : (hit n).IsMultiplicative := by
  refine ⟨by simp [hit],?_⟩
  intro a b h
  have hd : a*b ∣ n ↔ a ∣ n ∧ b ∣ n :=
    ⟨fun g => ⟨(dvd_mul_right _ _).trans g,(dvd_mul_left _ _).trans g⟩,
      fun g => h.mul_dvd_of_dvd_of_dvd g.1 g.2⟩
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> simp [hit,hd,ha,hb]

theorem ram_arith (q n : ℕ) :
    ramanujan q n = (((hit n * μ) q : ℤ):ℝ) := by
  rw [ram_by_divisors, ArithmeticFunction.mul_apply,
     Nat.sum_divisorsAntidiagonal (fun x y => hit n x * μ y),Int.cast_sum]
  apply sum_congr rfl
  intro d _
  simp only [hit,ArithmeticFunction.coe_mk,mu,Int.cast_mul]
  split <;> simp

theorem ram_mul_of_coprime (n : ℕ) {d t : ℕ} (hdt : d.Coprime t) :
    ramanujan (d*t) n = ramanujan d n * ramanujan t n := by
  rw [ram_arith,((hit_multiplicative n).mul isMultiplicative_moebius).map_mul_of_coprime hdt,
    Int.cast_mul,← ram_arith,← ram_arith]

theorem ram_one (n : ℕ) : ramanujan 1 n = 1 := by simp [ram_by_divisors,mu]

theorem ram_prime (n : ℕ) {p : ℕ} (hp : p.Prime) :
    ramanujan p n = (if p ∣ n then (p:ℝ) else 0) - 1 := by
  rw [ram_by_divisors,hp.divisors,sum_insert (by simp [hp.ne_one.symm]),sum_singleton]
  by_cases h : p ∣ n <;>
    simp [mu,h,Nat.div_self hp.pos,moebius_apply_prime hp]
  ring


/-- The Möbius-weighted Ramanujan sum over all divisors of the modulus. -/
lemma coprime_ram_sum (t res : ℕ) :
    (∑ q ∈ t.divisors, (μ q : ℝ) / (q.totient : ℝ) * ramanujan q res) =
      if res.Coprime t then (t : ℝ) / t.totient else 0 := by
  let coeff : ArithmeticFunction ℝ :=
    ⟨fun q => (μ q : ℝ) / (q.totient : ℝ) * ramanujan q res, by simp⟩
  let total : ArithmeticFunction ℝ := coeff * (ζ : ArithmeticFunction ℝ)
  let units : ArithmeticFunction ℝ :=
    ⟨fun q => if res.Coprime q then (q : ℝ) / q.totient else 0, by simp⟩
  have hone : coeff 1 = 1 := by simp [coeff, ram_one]
  have hc : coeff.IsMultiplicative := by
    refine ⟨hone, ?_⟩
    intro d q h
    change (μ (d * q) : ℝ) / ((d * q).totient : ℝ) * ramanujan (d * q) res = _
    rw [isMultiplicative_moebius.map_mul_of_coprime h, Nat.totient_mul h,
      ram_mul_of_coprime res h, Int.cast_mul, Nat.cast_mul]
    simp only [coeff, ArithmeticFunction.coe_mk, div_eq_mul_inv, mul_inv]
    ring
  have htotal : total.IsMultiplicative := hc.mul (isMultiplicative_zeta.natCast (R := ℝ))
  have hu : units.IsMultiplicative := by
    refine ⟨by simp [units], ?_⟩
    intro d q h
    change (if res.Coprime (d * q) then (↑(d * q) : ℝ) / ((d * q).totient : ℝ) else 0) = _
    simp only [units, ArithmeticFunction.coe_mk, Nat.coprime_mul_iff_right]
    by_cases hd : res.Coprime d
    · by_cases hq : res.Coprime q
      · rw [ite_eq_left ⟨hd, hq⟩, ite_eq_left hd, ite_eq_left hq, Nat.totient_mul h, Nat.cast_mul,
          Nat.cast_mul, mul_div_mul_comm]
      · rw [ite_eq_right (fun h : res.Coprime d ∧ res.Coprime q => hq h.2), ite_eq_right hq, mul_zero]
    · rw [ite_eq_right (fun h : res.Coprime d ∧ res.Coprime q => hd h.1), ite_eq_right hd, zero_mul]
  have heq : total = units := by
    refine (IsMultiplicative.eq_iff_eq_on_prime_powers total htotal units hu).mpr ?_
    intro p k hp
    cases k with
    | zero => simp only [pow_zero, htotal.map_one, hu.map_one]
    | succ i =>
      have hzero : (∑ j ∈ range i, coeff (p ^ (j + 1 + 1))) = 0 := by
        refine sum_eq_zero fun j _ => ?_
        have hne : j + 1 + 1 ≠ 0 := by omega
        simp [coeff, moebius_apply_prime_pow hp hne]
      have hsum : total (p ^ (i + 1)) = 1 + coeff p := by
        change (coeff * (ζ : ArithmeticFunction ℝ)) (p ^ (i + 1)) = _
        rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ',
          sum_range_succ', hzero, pow_zero, pow_one, hone]
        ring
      have hpower : (p : ℝ) ^ i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hunit : res.Coprime (p ^ (i + 1)) ↔ ¬ p ∣ res := by
        rw [Nat.coprime_pow_right_iff (by omega),
          (show res.Coprime p ↔ p.Coprime res from Nat.coprime_comm), hp.coprime_iff_not_dvd]
      have hpφ : (p : ℝ) - 1 ≠ 0 := by
        have h : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
        linarith
      change total (p ^ (i + 1)) =
        if res.Coprime (p ^ (i + 1)) then (↑(p ^ (i + 1)) : ℝ) / ((p ^ (i + 1)).totient : ℝ)
        else 0
      rw [hsum]
      simp only [hunit, Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow]
      rw [pow_succ, mul_div_mul_left _ _ hpower]
      change 1 + (μ p : ℝ) / (p.totient : ℝ) * ramanujan p res = _
      rw [moebius_apply_prime hp, ram_prime res hp, Nat.totient_prime hp, Nat.cast_sub hp.one_le]
      by_cases h : p ∣ res <;> simp [h] <;> field_simp <;> ring
  change (∑ q ∈ t.divisors, coeff q) = units t
  rw [← coe_mul_zeta_apply]
  exact congrArg (fun G : ArithmeticFunction ℝ => G t) heq


end K3
end

/-! Uniform bounds for the coefficients in (3.5). The factor of d
in ω_d is cancelled before the harmonic sum is taken. -/
noncomputable section
open Finset
namespace K3

theorem totient_log {N n : ℕ} (h1 : 0 < n) (h2 : n ≤ N) (hn : 1 ≤ logn N) :
    (n:ℝ)/n.totient ≤ 3 * logn N := by
  have hu : Real.log n ≤ logn N :=
    Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hp : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hv : Real.log n / Real.log 2 ≤ 2 * logn N := by
    rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
    nlinarith only [hn,hu,mul_le_mul_of_nonneg_left hp (show 0 ≤ logn N by linarith)]
  exact (LinnikK3Outside.SteppedVariance.totient_ratio_le n h1).trans
    (by linarith only [hn,hv])

theorem omega_term_bound {N d l : ℕ} (Q : ℕ) (hd : 0 < d) (hl : 0 < l)
    (hv : l*d ≤ N) (hn : 1 ≤ logn N) :
    |omegaTerm Q d l| ≤ (3*logn N)*(l:ℝ)⁻¹ := by
  have hp := zero_lt_one.trans_le hn
  unfold omegaTerm
  split
  · rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (l*d).totient)]
    have ht := totient_log (Nat.mul_pos hl hd) hv hn
    have h1 : |mu (l*d)| * ((d:ℝ) * |mu l|) ≤ d :=
      (mul_le_of_le_one_left (by positivity) (mu_le _)).trans
        (mul_le_of_le_one_right (Nat.cast_nonneg _) (mu_le _))
    refine (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)).trans ?_
    refine le_trans (b:= ((↑(l*d:ℕ):ℝ)/(↑(l*d:ℕ).totient:ℝ))*(l:ℝ)⁻¹)
      ?_ (mul_le_mul_of_nonneg_right ht (by positivity))
    rw [Nat.cast_mul,mul_comm (l:ℝ),div_mul_eq_mul_div,mul_assoc,
      mul_inv_cancel₀ (by positivity),mul_one]
  · rw [abs_zero];positivity

theorem harmonic_le_log {N m : ℕ} (hm : m ≤ N) (hn : 1 ≤ logn N) :
    ∑ l ∈ Icc 1 m, (l:ℝ)⁻¹ ≤ 2*logn N := by
  have he := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at he
  apply (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hm)
    (fun _ _ _ => by positivity)).trans
  linarith only [hn,he]

theorem omega_bound {N R d : ℕ} (Q : ℕ) (hd : 0 < d) (hr : R ≤ N)
    (hn : 1 ≤ logn N) :
    |omegaD R Q d| ≤ 6*(logn N)^2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  have h (l : ℕ) (hl : l ∈ Icc 1 (R/d)) :=
    omega_term_bound Q hd (mem_Icc.mp hl).1
      (((Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp hl).2).trans hr) hn
  apply (sum_le_sum h).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (harmonic_le_log ((Nat.div_le_self _ d).trans hr) hn)
    (by have := zero_lt_one.trans_le hn;positivity)).trans_eq (by ring)

theorem dilation_B (N t : ℕ) (ht : 0 < t) (x : Torus) :
    arcB N x ≤ (t:ℝ)*arcB N (t • x) := by
  obtain ⟨d,hd,he⟩ := B_attained N (t • x)
  have hu := B_le N (d*t) (Nat.mul_pos hd ht) x
  rw [Nat.cast_mul,mul_smul] at hu
  have hv := le_mul_of_one_le_left
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (norm_nonneg (d • t • x)))
    (by exact_mod_cast (show 1 ≤ t from ht) : (1:ℝ) ≤ t)
  rw [he,price]
  linarith only [hu,hv]

theorem dilation_ratio (N t : ℕ) (ht : 0 < t) (x : Torus) :
    (N:ℝ)/arcB N (t • x) ≤ t*((N:ℝ)/arcB N x) := by
  rw [← mul_div_assoc,div_le_div_iff₀ (B_pos N _) (B_pos N _)]
  exact (mul_le_mul_of_nonneg_left (dilation_B N t ht x) (Nat.cast_nonneg _)).trans_eq (by ring)

theorem block_dilate (d t H : ℕ) (x : Torus) :
    block (d*t) H x = block d H (t • x) := by
  rw [block_rep,block_rep d,mul_smul]

theorem line_bound {N : ℕ} (hn : 0 < N) (hl : 1 ≤ logn N) (q t : ℕ)
    (ht : 0 < t) (x : Torus) :
    ‖modelLine N q t x‖ ≤
      366 * (logn N)^3 * ((level N:ℝ) + t*((N:ℝ)/arcB N x)) := by
  have hlog := zero_lt_one.trans_le hl
  let H := fun d => N / (d*t)
  have ha (d : ℕ) (hd : d ∈ Icc 1 (level N)) : d * H d ≤ N := by
    have hu : d ≤ d*t := Nat.le_mul_of_pos_right _ ht
    exact (Nat.mul_le_mul_right (H d) hu).trans (Nat.mul_div_le _ _)
  have he := block_sum_le hn hl (t • x) H ha
  apply (norm_sum_le _ _).trans
  have h1 (d : ℕ) (hd : d ∈ Icc 1 (level N)) :
      ‖(omegaD (level N) (2*q) d:ℂ)*block (d*t) (H d) x‖ ≤
        (6*logn N^2)*‖block d (H d) (t • x)‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,block_dilate]
    exact mul_le_mul_of_nonneg_right
      (omega_bound _ (mem_Icc.mp hd).1 (level_le N) hl) (norm_nonneg _)
  apply (sum_le_sum h1).trans
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  have hu := mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (level N:ℝ)) (dilation_ratio N t ht x))
    (show 0 ≤ 366 * (logn N)^3 by positivity)
  exact le_trans (le_of_eq (by ring)) hu

end K3
end

/-! The Ramanujan expansion with the primes of Q separated. At a
frequency of order r ≤ R there is just one possible factorization
r = t l, t | Q, gcd(l,Q) = 1, if the coefficient is nonzero. -/
noncomputable section
open Finset
namespace K3

def normalizedMu (r : ℕ) := mu r / (r.totient:ℝ)

def harmonics (R Q : ℕ) := (Icc 1 R).filter fun r => r.Coprime Q

def modelWeight (Q R n : ℕ) : ℝ :=
  (if n.Coprime Q then (Q:ℝ)/(Q.totient:ℝ) else 0) * unscaled R Q n

theorem model_agrees {N n : ℕ} (q : ℕ) (hn : n ∈ Icc 1 N) :
    model N q n = modelWeight (2*q) (level N) n := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  by_cases h : n.Coprime (2*q) <;> simp [model,modelWeight,h,h1,h2,unscaled]

theorem normalized_mul {a b : ℕ} (h : a.Coprime b) :
    normalizedMu (a*b) = normalizedMu a * normalizedMu b := by
  rw [normalizedMu,normalizedMu,normalizedMu,mu,mu,mu,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h,
    Int.cast_mul,Nat.totient_mul h,Nat.cast_mul,div_mul_div_comm]

theorem model_harmonics (Q R n : ℕ) :
    modelWeight Q R n =
      ∑ t ∈ Q.divisors, ∑ l ∈ harmonics R Q, normalizedMu (t*l) * ramanujan (t*l) n := by
  rw [modelWeight,← coprime_ram_sum,unscaled,sum_mul]
  apply sum_congr rfl
  intro t ht
  rw [mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have h : t.Coprime l := ((mem_filter.mp hl).2.of_dvd_right
    (Nat.dvd_of_mem_divisors ht)).symm
  rw [normalized_mul h,ram_mul_of_coprime _ h]
  unfold normalizedMu mu
  ring

theorem harmonic_unique {t l Q : ℕ} (ht : t ∣ Q) (hl : l.Coprime Q) :
    Nat.gcd Q (t*l) = t := by
  rw [hl.gcd_mul_right_cancel_right]
  exact Nat.gcd_eq_right ht

theorem harmonic_exists {R Q u : ℕ} (hq : 0 < Q) (hu : 0 < u) (hr : u ≤ R)
    (hf : Squarefree u) :
    ∃ t ∈ Q.divisors, ∃ l ∈ harmonics R Q, t*l = u := by
  let t := Nat.gcd Q u
  let l := u/t
  have ht : t ∣ u := Nat.gcd_dvd_right _ _
  have hp : 0 < t := Nat.gcd_pos_of_pos_left _ hq
  have he : t*l = u := Nat.mul_div_cancel' ht
  have hc : l.Coprime t := (Nat.squarefree_mul_iff.mp (he.symm ▸ hf)).1.symm
  have hd : l.Coprime (Q/t) := (Nat.coprime_div_gcd_div_gcd hp).symm
  have hf' : l.Coprime Q := by
    have h := hc.mul_right hd
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at h
  have h1 : 0 < l := Nat.div_pos (Nat.le_of_dvd hu ht) hp
  exact ⟨t,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hq.ne'⟩,l,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,(Nat.div_le_self _ _).trans hr⟩,hf'⟩,he⟩

theorem normalized_zero {u : ℕ} (hf : ¬Squarefree u) : normalizedMu u = 0 := by
  simp [normalizedMu,mu,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hf]

theorem harmonic_select {R Q u : ℕ} (hq : 0 < Q) (hu : 0 < u) (hr : u ≤ R) :
    (∑ t ∈ Q.divisors, ∑ l ∈ harmonics R Q,
       if u=t*l then normalizedMu (t*l) else 0) = normalizedMu u := by
  have he (t l : ℕ) : (if u=t*l then normalizedMu (t*l) else (0:ℝ)) =
      if u=t*l then normalizedMu u else 0 := by split <;> simp_all
  simp_rw [he]
  by_cases hf : Squarefree u
  case neg => simp [normalized_zero hf]
  obtain ⟨t,ht,l,hl,h⟩ := harmonic_exists hq hu hr hf
  rw [sum_eq_single_of_mem t ht, sum_eq_single_of_mem l hl,ite_eq_left h.symm]
  · intro k _ hk
    exact ite_eq_right (fun h' => hk (Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_mem_divisors ht) (h'.symm.trans h.symm)))
  · intro b hb hbt
    refine sum_eq_zero (fun a ha => ite_eq_right (fun h' => hbt ?_))
    exact ((harmonic_unique (Nat.dvd_of_mem_divisors hb) (mem_filter.mp ha).2).symm.trans
      (congrArg (Nat.gcd Q) (h'.symm.trans h.symm))).trans
        (harmonic_unique (Nat.dvd_of_mem_divisors ht) (mem_filter.mp hl).2)

theorem ram_selection {q u : ℕ} (hq : 0 < q) (hu : 0 < u) :
    (∑ d ∈ q.divisors, if u ∣ d then mu (q/d) else 0) =
      if u=q then 1 else 0 := by
  by_cases hd : u ∣ q
  · have he : u ∈ q.divisors := Nat.mem_divisors.mpr ⟨hd,hq.ne'⟩
    have hi : Function.Injective fun l : ℕ => l*u := fun _ _ h =>
      Nat.eq_of_mul_eq_mul_right hu h
    rw [← sum_filter,divisor_outer he,sum_image hi.injOn]
    simp_rw [show ∀ d, q/(d*u) = q/u/d from fun d => by rw [Nat.div_div_eq_div_mul,mul_comm]]
    rw [Nat.sum_div_divisors,mu_sum]
    have h1 : q/u = 1 ↔ u=q := by
      refine ⟨fun h => ?_,fun h => by subst q; exact Nat.div_self hu⟩
      have hr := Nat.div_mul_cancel hd
      rw [h,one_mul] at hr
      exact hr
    simp only [h1]
  · rw [ite_eq_right (by rintro rfl;exact hd (dvd_refl _))]
    exact sum_eq_zero fun d h => ite_eq_right fun ha => hd (ha.trans (Nat.dvd_of_mem_divisors h))

end K3
end

/-! Exponential sums at a point of finite order in the circle. -/
noncomputable section
open Finset
namespace K3

theorem wave_eq_one (d : ℕ) (x : Torus) :
    wave d x = 1 ↔ addOrderOf x ∣ d := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,wave,fourier_apply,natCast_zsmul]
  constructor
  · intro h
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    rw [AddCircle.toCircle_zero]
    exact h
  · intro h
    rw [h,AddCircle.toCircle_zero,Circle.coe_one]

theorem wave_pow_order (d : ℕ) (x : Torus) :
    wave d x ^ addOrderOf x = 1 := by
  rw [← wave_nat_pow, ← Nat.cast_mul,wave_eq_one]
  exact dvd_mul_right _ _

theorem wave_period (n k : ℕ) (x : Torus) :
    wave ((n + k * addOrderOf x:ℕ):ℤ) x = wave n x := by
  have hu : wave ((k*addOrderOf x:ℕ):ℤ) x = 1 :=
    (wave_eq_one _ _).mpr (dvd_mul_left _ _)
  rw [Nat.cast_add,show wave ((n:ℤ)+↑(k*addOrderOf x:ℕ)) x =
    wave n x * wave ((k*addOrderOf x:ℕ):ℤ) x from fourier_add,hu,mul_one]

theorem wave_mod (n : ℕ) (x : Torus) :
    wave n x = wave ((n%addOrderOf x:ℕ):ℤ) x := by
  have hu := wave_period (n%addOrderOf x) (n/addOrderOf x) x
  rw [mul_comm,Nat.mod_add_div] at hu
  exact hu

theorem block_full {x : Torus} {d : ℕ} (h : addOrderOf x ∣ d) (H : ℕ) :
    block d H x = (H:ℂ) := by
  rw [block_shift,block_geom,(wave_eq_one _ _).mpr h]
  simp

theorem block_cycle {x : Torus} {d : ℕ} (h : ¬addOrderOf x ∣ d) :
    block0 d (addOrderOf x) x = 0 := by
  have h1 := mt (wave_eq_one _ _).mp h
  have he : block0 d (addOrderOf x) x * (wave d x - 1) = 0 := by
    rw [block_geom,geom_sum_mul,wave_pow_order,sub_self]
  exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h1)

theorem block_mod {x : Torus} {d : ℕ} (h : ¬addOrderOf x ∣ d) (H : ℕ) :
    block0 d H x = block0 d (H%addOrderOf x) x := by
  have he (k : ℕ) : block0 d (addOrderOf x*k) x = 0 := by
    rw [block_geom,geom_product,← block_geom d _ x,block_cycle h,zero_mul]
  have ht := he (H/addOrderOf x)
  rw [block_geom] at ht
  rw [block_geom,block_geom]
  conv_lhs => rw [← Nat.mod_add_div H (addOrderOf x),geom_split,ht,mul_zero,add_zero]

theorem block_order_bound {x : Torus} {d : ℕ} (hp : 0 < addOrderOf x)
    (hd : ¬addOrderOf x ∣ d) (H : ℕ) : ‖block d H x‖ ≤ (addOrderOf x:ℝ) := by
  rw [block_norm, block_mod hd,← block_norm]
  exact (block_bound _ _ _).trans (by exact_mod_cast (Nat.mod_lt H hp).le)

theorem block_rational {x : Torus} (hp : 0 < addOrderOf x) (X d : ℕ) (hd : 0 < d) :
    ‖(d:ℂ)*block d (X/d) x - (if addOrderOf x ∣ d then (X:ℂ) else 0)‖ ≤
      (d:ℝ) * addOrderOf x := by
  by_cases h : addOrderOf x ∣ d
  · rw [block_full h,ite_eq_left h,← Nat.cast_mul]
    have hv : ((↑(d*(X/d):ℕ):ℂ) - X) = -((X%d:ℕ):ℂ) := by
      have he := congrArg (fun n : ℕ => (n:ℂ)) (Nat.mod_add_div X d)
      rw [Nat.cast_add] at he
      linear_combination he
    rw [hv,norm_neg,Complex.norm_natCast]
    exact_mod_cast (Nat.mod_lt X hd).le.trans (Nat.le_mul_of_pos_right _ hp)
  · rw [ite_eq_right h,sub_zero,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (block_order_bound hp h _) (Nat.cast_nonneg _)

def phaseSum (X : ℕ) (a : ℕ → ℝ) (x : Torus) : ℂ :=
  ∑ n ∈ Icc 1 X, (a n:ℂ)*wave n x

theorem ram_phase (X r : ℕ) (x : Torus) :
    phaseSum X (ramanujan r) x =
      ∑ d ∈ r.divisors, (mu (r/d):ℂ) * ((d:ℂ)*block d (X/d) x) := by
  simp only [phaseSum, ram_by_divisors, Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← multiples_sum _ _ (Nat.pos_of_mem_divisors hd),mul_sum,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  split <;> push_cast <;> ring

theorem ram_phase_main {x : Torus} (hp : 0 < addOrderOf x) (X r : ℕ) (hr : 0 < r) :
    (∑ d ∈ r.divisors, (mu (r/d):ℂ) * (if addOrderOf x ∣ d then (X:ℂ) else 0)) =
      if addOrderOf x=r then (X:ℂ) else 0 := by
  have he := congrArg (fun v : ℝ => (v:ℂ)*X) (ram_selection hr hp)
  simpa only [Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero,Complex.ofReal_one,
    sum_mul,ite_mul,mul_ite,one_mul,mul_zero,zero_mul] using he

theorem ram_phase_error {x : Torus} (hp : 0 < addOrderOf x) (X r : ℕ) (hr : 0 < r) :
    ‖phaseSum X (ramanujan r) x - (if addOrderOf x=r then (X:ℂ) else 0)‖ ≤
      (r.divisors.card:ℝ) * ((r:ℝ)*addOrderOf x) := by
  rw [ram_phase,← ram_phase_main hp _ _ hr,← sum_sub_distrib, ← nsmul_eq_mul,← sum_const]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun d hd => ?_
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (norm_nonneg _) (mu_le _)).trans
  exact (block_rational hp X d (Nat.pos_of_mem_divisors hd)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_dvd hr (Nat.dvd_of_mem_divisors hd))) (Nat.cast_nonneg _))

end K3
end

/-! Uniform rational prefix sums of g, with the exact local factor
μ(r)/φ(r) at every frequency of small order r. -/
noncomputable section
open Filter Finset
namespace K3

def phaseMain (X : ℕ) (x : Torus) := (normalizedMu (addOrderOf x):ℂ) * X

theorem phaseModel {N X : ℕ} (hX : X ≤ N) (q : ℕ) (x : Torus) :
    phaseSum X (model N q) x = ∑ t ∈ (2*q).divisors, ∑ l ∈ harmonics (level N) (2*q),
      (normalizedMu (t*l):ℂ) * phaseSum X (ramanujan (t*l)) x := by
  have he (n) (hn : n ∈ Icc 1 X) :
      (model N q n:ℂ) * wave n x =
        ∑ t ∈ (2*q).divisors, ∑ l ∈ harmonics (level N) (2*q),
        (normalizedMu (t*l):ℂ) * ((ramanujan (t*l) n:ℂ) * wave n x) := by
    rw [model_agrees q ((Icc_subset_Icc le_rfl hX) hn),model_harmonics]
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_assoc]
  rw [phaseSum,sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [phaseSum,mul_sum]

theorem phaseModel_main {N : ℕ} (q : ℕ) [NeZero q] {x : Torus}
    (hp : 0 < addOrderOf x) (hr : addOrderOf x ≤ level N) (X : ℕ) :
    (∑ t ∈ (2*q).divisors, ∑ l ∈ harmonics (level N) (2*q),
      (normalizedMu (t*l):ℂ) * (if addOrderOf x=t*l then (X:ℂ) else 0)) = phaseMain X x := by
  have h := congrArg (fun v : ℝ => (v:ℂ)*X)
    (harmonic_select (show 0 < 2*q from Nat.mul_pos (by decide) (NeZero.pos q)) hp hr)
  simpa only [Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero,sum_mul,ite_mul,
    mul_ite,zero_mul,mul_zero,phaseMain] using h

theorem single_rational {x : Torus} (hp : 0 < addOrderOf x) {r : ℕ} (hr : 0 < r) (X : ℕ) :
    ‖(normalizedMu r:ℂ)*phaseSum X (ramanujan r) x -
      (normalizedMu r:ℂ)*(if addOrderOf x=r then (X:ℂ) else 0)‖ ≤
       (r.divisors.card:ℝ)*((r:ℝ)/r.totient)*addOrderOf x := by
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,normalizedMu,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) r.totient)]
  exact (mul_le_mul (div_le_div_of_nonneg_right (mu_le r) (Nat.cast_nonneg _))
    (ram_phase_error hp X r hr) (norm_nonneg _) (by positivity)).trans_eq (by ring)

def SmallOrder (N : ℕ) (x : Torus) : Prop :=
  0 < addOrderOf x ∧ (addOrderOf x:ℝ) ≤ power N 0.02

def ModelOnRationals (q : ℕ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ X ≤ N, ∀ x : Torus, SmallOrder N x →
    ‖phaseSum X (model N q) x - phaseMain X x‖ ≤ power N 0.55

theorem smallOrder_le_level {N : ℕ} (hn : 0 < N) {x : Torus} (h : SmallOrder N x) :
    addOrderOf x ≤ level N :=
  Nat.le_floor (h.2.trans (power_mono hn (by norm_num)))

theorem model_on_rationals (q : ℕ) [NeZero q] : ModelOnRationals q := by
  have ha : (0:ℝ) < 0.01 := by norm_num
  unfold ModelOnRationals
  filter_upwards [tau_uniform ha 1 le_rfl,totient_uniform ha,const_power (2*q:ℕ) ha,
    eventually_gt_atTop 0] with N ht hv hq hn
  intro X hX x hx
  rw [phaseModel hX,← phaseModel_main q hx.1 (smallOrder_le_level hn hx) X,← sum_sub_distrib]
  have hu (t : ℕ) (ht' : t ∈ (2*q).divisors) (l : ℕ)
      (hl : l ∈ harmonics (level N) (2*q)) :
      ‖(normalizedMu (t*l):ℂ)*phaseSum X (ramanujan (t*l)) x -
        (normalizedMu (t*l):ℂ)*(if addOrderOf x=t*l then (X:ℂ) else 0)‖ ≤ power N 0.04 := by
    have h1 := Nat.pos_of_mem_divisors ht'
    have h2 : l ∈ Icc 1 (level N) := (mem_filter.mp hl).1
    have hp := Nat.mul_pos h1 (mem_Icc.mp h2).1
    have htl : t*l ≤ N := by
      have hd := Nat.le_of_dvd (Nat.mul_pos (by decide : 0<2) (NeZero.pos q))
        (Nat.dvd_of_mem_divisors ht')
      have hs := mul_le_mul ((Nat.cast_le.mpr hd).trans hq)
        ((Nat.cast_le.mpr (mem_Icc.mp h2).2).trans (level_real N)) (Nat.cast_nonneg _)
        (power_nonneg _ _)
      rw [← Nat.cast_mul,power_mul hn] at hs
      exact_mod_cast hs.trans ((power_mono hn (by norm_num : (0.01:ℝ)+0.499 ≤ 1)).trans_eq
        (Real.rpow_one _))
    have hb := ht (t*l) hp htl
    rw [pow_one] at hb
    refine (single_rational hx.1 hp X).trans ?_
    have h3 := mul_le_mul hb (hv _ hp htl) (by positivity) (power_nonneg _ _)
    exact (mul_le_mul h3 hx.2 (Nat.cast_nonneg _) (mul_nonneg (power_nonneg _ _)
      (power_nonneg _ _))).trans_eq
        (by rw [power_mul hn,power_mul hn]; norm_num)
  have hc : ((harmonics (level N) (2*q)).card:ℝ) ≤ power N 0.499 := by
    refine le_trans ?_ (level_real N)
    have h := card_filter_le (Icc 1 (level N)) (fun l => l.Coprime (2*q))
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h
    exact Nat.cast_le.mpr h
  have hs : (((2*q).divisors.card:ℕ):ℝ) ≤ power N 0.01 :=
    (Nat.cast_le.mpr (Nat.card_divisors_le_self _)).trans hq
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _t ∈ (2*q).divisors, ∑ _l ∈ harmonics (level N) (2*q), power N 0.04 := by
      refine sum_le_sum fun t ht' => ?_
      rw [← sum_sub_distrib]
      exact (norm_sum_le _ _).trans (sum_le_sum (hu t ht'))
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      refine (mul_le_mul hs (mul_le_mul_of_nonneg_right hc (power_nonneg _ _))
        (mul_nonneg (Nat.cast_nonneg _) (power_nonneg _ _)) (power_nonneg _ _)).trans ?_
      rw [power_mul hn,power_mul hn]
      exact power_mono hn (by norm_num)

end K3
end

/-! The sum of e(ax) over the reduced residues modulo the order of x.
This calculation starts with the same coprimality indicator as g. -/
noncomputable section
open Finset
namespace K3

theorem full_dilated {x : Torus} {d : ℕ} (hp : 0 < addOrderOf x)
    (hd : d ∣ addOrderOf x) :
    block d (addOrderOf x / d) x = if d=addOrderOf x then 1 else 0 := by
  by_cases he : d=addOrderOf x
  · subst d
    rw [block_full (dvd_refl _),Nat.div_self hp,Nat.cast_one,ite_eq_left rfl]
  rw [ite_eq_right he,block_shift,block_geom]
  have hn : wave d x ≠ 1 :=
    fun h => he (Nat.dvd_antisymm hd ((wave_eq_one _ _).mp h))
  have hv : wave d x ^ (addOrderOf x/d) = 1 := by
    rw [← wave_nat_pow,← Nat.cast_mul,Nat.div_mul_cancel hd,wave_eq_one]
  have h0 : (∑ j ∈ range (addOrderOf x/d), wave d x ^j) * (wave d x-1) = 0 := by
    rw [geom_sum_mul,hv,sub_self]
  rw [(mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hn),mul_zero]

theorem unit_wave_Icc {x : Torus} (hp : 0 < addOrderOf x) :
    (∑ n ∈ Icc 1 (addOrderOf x), if n.Coprime (addOrderOf x) then wave n x else 0) =
      (mu (addOrderOf x):ℂ) := by
  let p := addOrderOf x
  have he (n : ℕ) :
      (if n.Coprime p then wave n x else 0) =
      ∑ d ∈ p.divisors, (mu d:ℂ) * (if d ∣ n then wave n x else 0) := by
    have hu := congrArg (fun c : ℝ => (c:ℂ)*wave n x) (coprime_mu hp n)
    change (↑(∑ d ∈ p.divisors, if d ∣ n then mu d else 0) * wave n x) =
      ((if n.Coprime p then (1:ℝ) else 0:ℝ):ℂ) * wave n x at hu
    simpa only [Complex.ofReal_sum, apply_ite Complex.ofReal,Complex.ofReal_zero,
      Complex.ofReal_one,ite_mul,one_mul,zero_mul,sum_mul,mul_ite,mul_zero] using hu.symm
  change (∑ n ∈ Icc 1 p, if n.Coprime p then wave n x else 0) = _
  simp_rw [he]
  rw [sum_comm]
  have ha : p ∈ p.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hp.ne'⟩
  rw [sum_eq_single_of_mem p ha]
  · rw [← mul_sum,multiples_sum _ _ hp,full_dilated hp (dvd_refl _),ite_eq_left rfl,mul_one]
  · intro d hd hn
    rw [← mul_sum,multiples_sum _ _ (Nat.pos_of_mem_divisors hd),
      full_dilated hp (Nat.dvd_of_mem_divisors hd),ite_eq_right hn,mul_zero]

theorem rotate_range {R : Type*} [AddCommGroup R] (f : ℕ → R) (p : ℕ) (he : f p = f 0) :
    ∑ n ∈ range p, f n = ∑ n ∈ Icc 1 p, f n := by
  have ht : Icc 1 p = Ico 1 (p+1) := by ext k;simp
  have h := sum_range_succ' f p
  rw [sum_range_succ,he] at h
  rw [ht,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simpa only [add_comm 1] using add_right_cancel h

theorem unit_wave {x : Torus} (hp : 0 < addOrderOf x) :
    (∑ n ∈ range (addOrderOf x), if n.Coprime (addOrderOf x) then wave n x else 0) =
      (mu (addOrderOf x):ℂ) := by
  refine (rotate_range _ _ ?_).trans (unit_wave_Icc hp)
  simp only [Nat.coprime_self,Nat.coprime_zero_left,(wave_eq_one _ _).mpr
    (dvd_refl (addOrderOf x)),Nat.cast_zero,show wave 0 x = 1 from fourier_zero]

def apMain (p a X : ℕ) : ℝ :=
  if a.Coprime p then (X:ℝ) / (p.totient:ℝ) else 0

theorem apMain_sum (p X : ℕ) (hp : 0 < p) :
    (∑ a ∈ range p, apMain p a X) = X := by
  have h := Nat.totient_pos.mpr hp
  have ht : ((range p).filter (fun a => a.Coprime p)).card = p.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    exact filter_congr fun a _ => Nat.coprime_comm
  rw [show (∑ a ∈ range p, apMain p a X) =
      ∑ a ∈ (range p).filter (fun a => a.Coprime p), (X:ℝ)/p.totient by rw [sum_filter];rfl]
  rw [sum_const,ht,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

theorem apMain_phase (X : ℕ) {x : Torus} (hp : 0 < addOrderOf x) :
    (∑ a ∈ range (addOrderOf x), (apMain (addOrderOf x) a X:ℂ)*wave a x) =
      phaseMain X x := by
  have h := congrArg (fun v : ℂ => (((X:ℝ)/(addOrderOf x).totient:ℝ):ℂ) * v)
    (unit_wave hp)
  rw [mul_sum] at h
  simp only [mul_ite,mul_zero] at h
  apply Eq.trans _ (h.trans ?_)
  · apply sum_congr rfl
    intro a _
    rw [apMain]
    split <;> simp
  · rw [phaseMain,normalizedMu]
    push_cast
    ring

end K3
end

/-! The progression estimate, uniform for all prefix lengths up to N.
Discarding nonunits in total follows by subtracting the unit classes
from the progression of modulus 1. -/
noncomputable section
open Finset Filter ArithmeticFunction
namespace K3

def apMass (p a X : ℕ) (f : ℕ → ℝ) :=
  ∑ n ∈ (range (X+1)).filter (fun n => n % p = a), f n

def dirichletMass (p a X : ℕ) := apMass p a X vonMangoldt

theorem apMass_sum (p X : ℕ) (hp : 0 < p) (f : ℕ → ℝ) :
    ∑ a ∈ range p, apMass p a X f = ∑ n ∈ range (X+1), f n :=
  sum_fiberwise_of_maps_to (g:=fun n => n % p) (s:=range (X+1)) (t:=range p)
    (fun n _ => mem_range.mpr (Nat.mod_lt n hp)) f

theorem dirichletMass_nonneg (p a X : ℕ) : 0 ≤ dirichletMass p a X := by
  unfold dirichletMass apMass
  exact sum_nonneg fun n _ => vonMangoldt_nonneg (n:=n)

theorem mass_total (p X : ℕ) (hp : 0 < p) :
    ∑ a ∈ range p, dirichletMass p a X = dirichletMass 1 0 X := by
  unfold dirichletMass
  rw [apMass_sum p X hp]
  simp [apMass,Nat.mod_one]

def ClassError (N : ℕ) (D : ℝ) : Prop :=
  ∀ p : ℕ, 0 < p → p ≤ N → ∀ X ≤ N, ∀ a ∈ range p, a.Coprime p →
    |dirichletMass p a X - apMain p a X| ≤ D

theorem short_AP {p X : ℕ} (ha : X < 2) (a : ℕ) :
    |dirichletMass p a X - apMain p a X| ≤ 1 := by
  have h0 : dirichletMass p a X = 0 := by
    unfold dirichletMass apMass
    apply sum_eq_zero
    intro n hn
    have h := mem_range.mp (mem_filter.mp hn).1
    have hn' : n ≤ 1 := by omega
    interval_cases n <;> simp
  rw [h0,zero_sub,abs_neg,apMain]
  split
  · have hu : 0 < p.totient ∨ p.totient = 0 := by omega
    rcases hu with hp|hp
    · rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
      exact_mod_cast (show X ≤ p.totient by omega)
    · rw [hp,Nat.cast_zero,div_zero,abs_zero];norm_num
  · simp

theorem progression_uniform (h : ProgressionError) {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ClassError N (power N (1/2+e)) := by
  obtain ⟨C,hC,h⟩ := h
  filter_upwards [absorb_log 2 (C*16) he,logScale4_le,eventually_gt_atTop 0]
    with N hc hl hn
  intro p hp hpn X hX a ha hcop
  by_cases hx : 2 ≤ X
  case neg =>
    exact (short_AP (lt_of_not_ge hx) a).trans
      (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N from hn)) (by positivity))
  have h1 := h p a X hp hcop hx
  rw [Nat.mod_eq_of_lt (mem_range.mp ha)] at h1
  rw [apMain,ite_eq_left hcop]
  apply h1.trans
  have ht : 1 ≤ 2*(p:ℝ)*X := by
    exact_mod_cast (show 1 ≤ 2*p*X from Nat.mul_pos (Nat.mul_pos (by decide) hp) (by omega))
  have hv : 2*(p:ℝ)*X ≤ 2*(N:ℝ)^2 := by
    rw [sq,← mul_assoc]
    gcongr
  have hl' : Real.log (2*(p:ℝ)*X) ≤ 4*logn N :=
    (Real.log_le_log (zero_lt_one.trans_le ht) hv).trans
      ((le_add_of_nonneg_left zero_le_one).trans hl)
  have h2 := pow_le_pow_left₀ (Real.log_nonneg ht) hl' 2
  have h3 := Real.sqrt_le_sqrt (Nat.cast_le.mpr hX)
  calc
    _ ≤ C * Real.sqrt N * (4*logn N)^2 := by gcongr
    _ = Real.sqrt N * (C*16*logn N^2) := by ring
    _ ≤ Real.sqrt N * power N e := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_eq_rpow];exact power_mul hn _ _

theorem abs_cost (p X : ℕ) (hp : 0 < p) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ a ∈ range p, a.Coprime p → |dirichletMass p a X - apMain p a X| ≤ D)
    (ht : |dirichletMass 1 0 X - X| ≤ D) :
    ∑ a ∈ range p, |dirichletMass p a X - apMain p a X| ≤ 3*p*D := by
  have hu (a : ℕ) (ha : a ∈ range p) :
      |dirichletMass p a X - apMain p a X| ≤ dirichletMass p a X - apMain p a X + 2*D := by
    by_cases hc : a.Coprime p
    · have h1 := h a ha hc
      linarith only [h1,(abs_le.mp h1).1]
    · rw [apMain,ite_eq_right hc,sub_zero,abs_of_nonneg (dirichletMass_nonneg _ _ _)]
      linarith only [hD]
  apply (sum_le_sum hu).trans
  rw [sum_add_distrib,sum_sub_distrib,mass_total p X hp,apMain_sum p X hp,
    sum_const,card_range,nsmul_eq_mul]
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from hp)
  linarith only [(abs_le.mp ht).2,mul_le_mul_of_nonneg_right h1 hD]

theorem all_classes {N : ℕ} {D : ℝ} (hD : 0 ≤ D) (h : ClassError N D)
    (p X : ℕ) (hp : 0 < p) (hpN : p ≤ N) (hX : X ≤ N) :
    ∑ a ∈ range p, |dirichletMass p a X - apMain p a X| ≤ 3*p*D := by
  have h1 := h 1 Nat.one_pos (le_trans hp hpN) X hX 0 (by decide) (by decide)
  exact abs_cost p X hp hD (h p hp hpN X hX) (by simpa [apMain] using h1)

end K3
end

/-! Rational values of the prime sum and cancellation of the principal
terms at all rational points of small order. -/
noncomputable section
open Filter Finset ArithmeticFunction
namespace K3

theorem phase_range {a : ℕ → ℝ} (h : a 0=0) (X : ℕ) (x : Torus) :
    phaseSum X a x = ∑ n ∈ range (X+1), (a n:ℂ)*wave n x := by
  rw [phaseSum,show range (X+1) = Icc 0 X by ext;simp,← add_sum_Ioc_eq_sum_Icc
    (Nat.zero_le _),h,Complex.ofReal_zero,zero_mul,zero_add,
    show Ioc 0 X = Icc 1 X by ext n;simp;omega]

theorem phase_classes {x : Torus} (hp : 0 < addOrderOf x) (X : ℕ) :
    phaseSum X vonMangoldt x = ∑ a ∈ range (addOrderOf x),
      (dirichletMass (addOrderOf x) a X:ℂ)*wave a x := by
  have hm : ∀ n ∈ range (X+1), n%addOrderOf x ∈ range (addOrderOf x) :=
    fun n _ => mem_range.mpr (Nat.mod_lt _ hp)
  rw [phase_range (by simp : vonMangoldt 0=0),← sum_fiberwise_of_maps_to
    (g:=fun n => n%addOrderOf x) hm]
  apply sum_congr rfl
  intro a _
  rw [dirichletMass,apMass,Complex.ofReal_sum,sum_mul]
  exact sum_congr rfl fun n hn => by rw [wave_mod n x,(mem_filter.mp hn).2]

theorem lambda_rational {N : ℕ} {D : ℝ} (hD : 0 ≤ D) (h : ClassError N D)
    {x : Torus} (hp : 0 < addOrderOf x) (hr : addOrderOf x ≤ N)
    {X : ℕ} (hX : X ≤ N) :
    ‖phaseSum X vonMangoldt x - phaseMain X x‖ ≤ 3*(addOrderOf x:ℝ)*D := by
  rw [phase_classes hp, ← apMain_phase X hp, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (all_classes hD h _ _ hp hr hX)
  exact sum_le_sum fun a _ => by
    rw [← sub_mul,← Complex.ofReal_sub,norm_mul,wave_norm,mul_one,
      Complex.norm_real,Real.norm_eq_abs]

def LambdaOnRationals : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ X ≤ N, ∀ x : Torus, SmallOrder N x →
    ‖phaseSum X vonMangoldt x - phaseMain X x‖ ≤ power N 0.55

theorem lambda_on_rationals (h : ProgressionError) : LambdaOnRationals := by
  unfold LambdaOnRationals
  filter_upwards [progression_uniform h (by norm_num : (0:ℝ)<0.01),
    const_power 3 (by norm_num : (0:ℝ)<0.01),eventually_gt_atTop 0]
    with N hu hc hn
  intro X hX x hx
  have hr := (smallOrder_le_level hn hx).trans (level_le N)
  apply (lambda_rational (power_nonneg _ _) hu hx.1 hr hX).trans
  have ht := mul_le_mul hc hx.2 (Nat.cast_nonneg _) (power_nonneg _ _)
  apply (mul_le_mul_of_nonneg_right ht (power_nonneg _ _)).trans
  rw [power_mul hn,power_mul hn]
  exact power_mono hn (by norm_num)

def RationalGap (q : ℕ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ X ≤ N, ∀ x : Torus, SmallOrder N x →
    ‖phaseSum X (fun n => vonMangoldt n - model N q n) x‖ ≤ 2*power N 0.55

theorem rational_gap (q : ℕ) [NeZero q] (h : ProgressionError) : RationalGap q := by
  unfold RationalGap
  filter_upwards [lambda_on_rationals h,model_on_rationals q] with N hN hM
  intro X hX x hx
  have he : phaseSum X (fun n => vonMangoldt n - model N q n) x =
      (phaseSum X vonMangoldt x - phaseMain X x) - (phaseSum X (model N q) x - phaseMain X x) := by
    simp only [phaseSum,Complex.ofReal_sub,sub_mul,sum_sub_distrib];ring
  rw [he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hN X hX x hx) (hM X hX x hx))

end K3
end

/-! Circle measure and the width of an arc defined by ‖d • x‖.
A chosen rational center need not be given by a reduced fraction. -/
noncomputable section
open MeasureTheory Filter Finset
namespace K3

def strip (d : ℕ) (w : ℝ) : Set Torus := {x | ‖d • x‖ ≤ w}

theorem strip_meas (d : ℕ) (w : ℝ) : MeasurableSet (strip d w) :=
  measurableSet_le (continuous_nsmul _).norm.measurable measurable_const

theorem haar_eq_volume : haar = volume := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one,one_smul]

theorem dilation_preserve {d : ℕ} (hd : 0 < d) :
    MeasurePreserving (fun x : Torus => d • x) haar haar := by
  simpa only [natCast_zsmul] using
    MeasureTheory.Measure.measurePreserving_zsmul haar
      (show (d:ℤ) ≠ 0 by positivity)

theorem strip_mass {d : ℕ} (hd : 0 < d) {w : ℝ} (hw : 0 ≤ w) :
    haar.real (strip d w) ≤ 2*w := by
  have he : strip d w = (fun x : Torus => d • x) ⁻¹' (Metric.closedBall 0 w) := by
    ext x; simp [strip,Metric.mem_closedBall]
  rw [he,(dilation_preserve hd).measureReal_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
    haar_eq_volume,Measure.real,AddCircle.volume_closedBall, ENNReal.toReal_ofReal
      (le_min zero_le_one (by positivity))]
  exact min_le_right _ _

theorem strip_rotate {q : ℕ} [NeZero q] (j : ZMod q) (x : Torus) (w : ℝ) :
    x+shift j ∈ strip q w ↔ x ∈ strip q w := by
  simp only [strip,Set.mem_ofPred_eq,smul_add,shift_q,add_zero]

theorem B_small_cover {N : ℕ} (hn : 0 < N) :
    smallArc N ⊆ ⋃ d ∈ Icc 1 ⌊power N 0.01⌋₊, strip d (power N 0.01/N) := by
  intro x hx
  have h : arcB N x ≤ power N 0.01 := by
    change arcB N x ≤ (N:ℝ)^((1:ℝ)/100) at hx
    rwa [show (1:ℝ)/100 = 0.01 by norm_num] at hx
  obtain ⟨d,hd,he⟩ := B_attained N x
  rw [he,price] at h
  have hu := mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (norm_nonneg (d • x))
  have hm : (d:ℝ) ≤ power N 0.01 := by linarith only [h,hu]
  refine Set.mem_iUnion.mpr ⟨d,Set.mem_iUnion.mpr ⟨mem_Icc.mpr ⟨hd,Nat.le_floor hm⟩,?_⟩⟩
  change ‖d • x‖ ≤ power N 0.01 / N
  rw [le_div_iff₀ (by positivity : (0:ℝ) < N)]
  linarith only [h,Nat.cast_nonneg (α:=ℝ) d]

theorem smallArc_mass {N : ℕ} (hn : 0 < N) :
    haar.real (smallArc N) ≤ 2*power N 0.01*(power N 0.01 / N) := by
  apply (measureReal_mono (B_small_cover hn) (measure_ne_top haar _)).trans
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hp := power_pos hn 0.01
  calc
    _ ≤ ∑ _d ∈ Icc 1 ⌊power N 0.01⌋₊, 2*(power N 0.01/N) :=
      sum_le_sum fun d hd => strip_mass (mem_Icc.mp hd).1 (by positivity)
    _ ≤ _ := by
      rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.floor_le hp.le) (by positivity)).trans_eq (by ring)

theorem rational_center {d : ℕ} (hd : 0 < d) (x : Torus) :
    ∃ y z : Torus, x = y+z ∧ 0 < addOrderOf y ∧ addOrderOf y ≤ d ∧ ‖z‖ ≤ ‖d • x‖ := by
  obtain ⟨t,ht,ha,hb⟩ := short_rep (d • x)
  let z := ((t/d:ℝ):Torus)
  have hz : d • z = d • x := by
    unfold z
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity),ht]
  have hy : addOrderOf (x-z) ∣ d := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,smul_sub,hz,sub_self]
  refine ⟨x-z,z,(sub_add_cancel _ _).symm,Nat.pos_of_dvd_of_pos hy hd,Nat.le_of_dvd hd hy,?_⟩
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  have hr : |t/(d:ℝ)| ≤ |t| := by
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
    exact div_le_self (abs_nonneg _) h1
  unfold z
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by rw [abs_one]; exact hr.trans hb),← ha]
  exact hr

theorem small_center {N : ℕ} {x : Torus} (hx : arcB N x ≤ power N 0.02) :
    ∃ y z : Torus, x = y+z ∧ SmallOrder N y ∧ (N:ℝ)*‖z‖ ≤ power N 0.02 := by
  obtain ⟨d,hd,he⟩ := B_attained N x
  obtain ⟨y,z,hx',hp,hy,hz⟩ := rational_center hd x
  rw [he,price] at hx
  have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (norm_nonneg (d • x))
  exact ⟨y,z,hx',⟨hp,(Nat.cast_le.mpr hy).trans (by linarith only [hx,h])⟩,
    (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans
      (by linarith only [hx,Nat.cast_nonneg (α:=ℝ) d])⟩

end K3
end
