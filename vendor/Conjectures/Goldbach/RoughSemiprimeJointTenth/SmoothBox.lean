import Mathlib
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part017

/-! Fourier completion of the smooth bilinear sums. -/

section
/-! A uniform common-divisor average on the multiples of a level. -/

open Finset Real
open scoped Classical
noncomputable section
namespace JointTenth.Gram

def multiples (P C : ℕ) := (Icc 1 C).filter fun n => P ∣ n

lemma inv_sqrt_step (n : ℕ) :
    (√((n:ℝ)+1))⁻¹ ≤ 2*(√((n:ℝ)+1) - √(n:ℝ)) := by
  have h : 0 < √((n:ℝ)+1) := by positivity
  rw [inv_le_iff_one_le_mul₀ h]
  have hb := sq_nonneg (√((n:ℝ)+1) - √(n:ℝ))
  nlinarith only [hb,Real.sq_sqrt (show (0:ℝ) ≤ n from by positivity),
    Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 from by positivity)]

lemma sum_inv_sqrt (n : ℕ) : ∑ k ∈ Icc 1 n, (√(k:ℝ))⁻¹ ≤ 2*√(n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),Nat.cast_succ]
    linarith only [ih,inv_sqrt_step n]

variable {P C d j : ℕ}

lemma sum_multiples (hp : 0 < P) (C : ℕ) (f : ℕ → ℝ) :
    ∑ c ∈ multiples P C, f c = ∑ r ∈ Icc 1 (C/P), f (r*P) := by
  symm
  refine sum_bij' (fun r _ => r*P) (fun c _ => c/P) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    obtain ⟨hl,hu⟩ := mem_Icc.mp hr
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hl hp,(Nat.le_div_iff_mul_le hp).mp hu⟩,
      dvd_mul_left _ _⟩
  · intro c hc
    obtain ⟨h,h'⟩ := mem_filter.mp hc
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hp).mpr (by simpa using Nat.le_of_dvd hl h'),
      Nat.div_le_div_right hu⟩
  · intro r _
    exact Nat.mul_div_cancel _ hp
  · intro c hc
    exact Nat.div_mul_cancel (mem_filter.mp hc).2

lemma sqrt_sum_multiples (hp : 0 < P) (C : ℕ) :
    ∑ c ∈ multiples P C, (√(c:ℝ))⁻¹ ≤ 2*√(C:ℝ)/P := by
  rw [sum_multiples hp]
  simp only [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),mul_inv,
    ← sum_mul]
  have hP : (0:ℝ) < P := by exact_mod_cast hp
  have hc : ((C/P:ℕ):ℝ)*P ≤ (C:ℝ) := by exact_mod_cast Nat.div_mul_le_self C P
  have h₁ := Real.sqrt_le_sqrt hc
  rw [Real.sqrt_mul (by positivity)] at h₁
  refine (mul_le_mul_of_nonneg_right (sum_inv_sqrt (C/P))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans ?_
  rw [le_div_iff₀ hP,mul_assoc,mul_assoc,← div_eq_inv_mul,Real.div_sqrt]
  linarith only [h₁]

lemma gcd_divisor_cover (hj : 0 < j) (P C : ℕ) :
    ∑ c ∈ multiples P C, √((c.gcd j):ℝ)*(√(c:ℝ))⁻¹ ≤
      ∑ d ∈ j.divisors, √(d:ℝ) * ∑ c ∈ multiples (P.lcm d) C, (√(c:ℝ))⁻¹ := by
  have he (d : ℕ) :
      multiples (P.lcm d) C = (multiples P C).filter fun c => d ∣ c := by
    ext c
    simp only [multiples,mem_filter,Nat.lcm_dvd_iff,and_assoc]
  simp only [he,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s := j.divisors)]
  apply sum_le_sum
  intro c hc
  have hd : c.gcd j ∈ j.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hj.ne'⟩
  refine le_trans ?_ (single_le_sum (f := fun d : ℕ =>
    if d ∣ c then √(d:ℝ)*(√(c:ℝ))⁻¹ else 0) (fun _ _ => ?_) hd)
  · rw [ite_eq_left (Nat.gcd_dvd_left _ _)]
  · split <;> positivity

lemma lcm_sqrt (hp : 0 < P) (hj : 0 < j) (hd : d ∈ j.divisors) :
    √(d:ℝ)/(P.lcm d) ≤ √(P.gcd j:ℝ)/P := by
  have hd' := Nat.pos_of_mem_divisors hd
  have hP : 0 < (P:ℝ) := by exact_mod_cast hp
  have h₁ : 0 < (P.lcm d:ℝ) := by exact_mod_cast Nat.lcm_pos hp hd'
  have h₂ : 0 < (d:ℝ) := by exact_mod_cast hd'
  have ha : (P.gcd d:ℝ) ≤ P.gcd j := by
    exact_mod_cast Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_right P hj) (Nat.gcd_dvd_gcd_of_dvd_right P (Nat.mem_divisors.mp hd).1)
  have hb : (P.gcd d:ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd hd' (Nat.gcd_dvd_right P d)
  have he : (P.gcd d:ℝ)*(P.lcm d) = (P:ℝ)*d := by exact_mod_cast Nat.gcd_mul_lcm P d
  have h₃ : (P.gcd d:ℝ) ≤ √(P.gcd j:ℝ)*√(d:ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul ha hb (by positivity) (by positivity))
  rw [div_le_div_iff₀ h₁ hP]
  apply le_of_mul_le_mul_right _ (show 0 < √(d:ℝ) by positivity)
  calc
    _ = (P.gcd d:ℝ)*P.lcm d := by
      rw [he,mul_comm (√(d:ℝ)),mul_assoc,Real.mul_self_sqrt h₂.le]
    _ ≤ _ := (mul_le_mul_of_nonneg_right h₃ h₁.le).trans_eq (by ring)

theorem divisor_average (hp : 0 < P) (hj : 0 < j) (C : ℕ) :
    ∑ c ∈ multiples P C, √((c.gcd j):ℝ)*(√(c:ℝ))⁻¹ ≤
      j.divisors.card * (2*√(C:ℝ)*√(P.gcd j:ℝ)/P) := by
  rw [← nsmul_eq_mul,← sum_const]
  refine (gcd_divisor_cover hj P C).trans (sum_le_sum fun d hd => ?_)
  have hm := Nat.lcm_pos hp (Nat.pos_of_mem_divisors hd)
  calc
    _ ≤ √(d:ℝ) * (2*√(C:ℝ)/(P.lcm d)) :=
      mul_le_mul_of_nonneg_left (sqrt_sum_multiples hm C) (Real.sqrt_nonneg _)
    _ = 2*√(C:ℝ) * (√(d:ℝ)/(P.lcm d)) := by ring
    _ ≤ 2*√(C:ℝ) * (√(P.gcd j:ℝ)/P) :=
      mul_le_mul_of_nonneg_left (lcm_sqrt hp hj hd) (by positivity)
    _ = _ := by ring

end JointTenth.Gram

end
end

section
open Finset Real Goldbach.Dyadic2k.HighModulus
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
noncomputable section
namespace JointTenth.Box

open Gram

variable {d q k : ℕ}

lemma gcd_rev (hk : k ≤ q) : q.gcd (q-k) = q.gcd k := by
  have h := Nat.gcd_sub_self_right (show q-k ≤ q by omega)
  rw [Nat.sub_sub_self hk] at h
  rw [Nat.gcd_comm q,← h,Nat.gcd_sub_self_left hk]

lemma inverse_multiples (hd : 0 < d) (q : ℕ) :
    ∑ k ∈ multiples d q, (d:ℝ)*(k:ℝ)⁻¹ ≤ 1+Real.log q := by
  rw [sum_multiples hd]
  have ht (i : ℕ) : (d:ℝ)*((i*d:ℕ):ℝ)⁻¹ = (i:ℝ)⁻¹ := by
    rw [Nat.cast_mul,mul_inv]
    have hh : (d:ℝ) ≠ 0 := by positivity
    field_simp
  simp_rw [ht]
  refine le_trans ?_ (harmonic_le_one_add_log q)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum]
  simp only [Rat.cast_inv,Rat.cast_natCast]
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self q d))
    (fun _ _ _ => by positivity)

lemma gcd_harmonic (hq : 0 < q) :
    ∑ k ∈ Ico 1 q, (q.gcd k:ℝ) * (k:ℝ)⁻¹ ≤ (q.divisors.card:ℝ)*(1+Real.log q) := by
  calc
    _ ≤ ∑ k ∈ Icc 1 q, (q.gcd k:ℝ)*(k:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (fun _ hk => mem_Icc.mpr
        ⟨(mem_Ico.mp hk).1,(mem_Ico.mp hk).2.le⟩) (fun _ _ _ => by positivity)
    _ ≤ ∑ d ∈ q.divisors, ∑ k ∈ multiples d q, (d:ℝ)*(k:ℝ)⁻¹ := by
      simp only [multiples,sum_filter]
      rw [sum_comm (s:=q.divisors)]
      refine sum_le_sum fun k _ => ?_
      have hd := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q k,hq.ne'⟩
      refine le_trans ?_ (single_le_sum (f:=fun d : ℕ =>
        if d ∣ k then (d:ℝ)*(k:ℝ)⁻¹ else 0) (fun _ _ => ?_) hd)
      · rw [ite_eq_left (Nat.gcd_dvd_right _ _)]
      · split <;> positivity
    _ ≤ _ := by
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_le_sum (s:=q.divisors) (fun d hd => inverse_multiples (Nat.pos_of_mem_divisors hd) q))

lemma gcd_rev_harmonic (hq : 0 < q) :
    ∑ k ∈ Ico 1 q, (q.gcd k:ℝ) * ((q-k:ℕ):ℝ)⁻¹ ≤
      (q.divisors.card:ℝ)*(1+Real.log q) := by
  refine le_trans (le_of_eq ?_) (gcd_harmonic hq)
  have he := sum_Ico_reflect (fun n : ℕ => (q.gcd n:ℝ)*(n:ℝ)⁻¹) 1
    (m:=q) (n:=q) (by omega)
  simp only [Nat.add_sub_cancel_left,Nat.add_sub_cancel_right] at he
  refine Eq.trans ?_ he
  exact sum_congr rfl fun i hi => by rw [gcd_rev (mem_Ico.mp hi).2.le]

end JointTenth.Box

end
end

section
open Finset Real Goldbach.Dyadic2k.HighModulus
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
noncomputable section
namespace JointTenth.Box

variable {q k : ℕ} [NeZero q]

def wave (A B : ℕ) (m : ZMod q) : ℂ :=
  ∑ x ∈ Ioc A B, ZMod.stdAddChar (m*(x:ZMod q))

def size (m : ZMod q) : ℝ := q.gcd m.val
def loss (q : ℕ) := 2*(q.divisors.card:ℝ)*(1+Real.log q)
def active (q : ℕ) [NeZero q] : Finset (ZMod q) := univ.erase 0

lemma size_pos (m : ZMod q) : 1 ≤ size m := by
  unfold size
  exact_mod_cast (show 1 ≤ q.gcd m.val from Nat.gcd_pos_of_pos_left _ (NeZero.pos q))

lemma size_neg (m : ZMod q) : size (-m) = size m := by
  by_cases hm : m = 0
  · simp [hm]
  have : NeZero m := ⟨hm⟩
  rw [size,size,ZMod.val_neg_of_ne_zero,gcd_rev m.val_lt.le]

lemma loss_nn (q : ℕ) [NeZero q] : 0 ≤ loss q := by
  have := Real.log_nonneg (by exact_mod_cast NeZero.pos q : (1:ℝ) ≤ q)
  unfold loss;positivity

lemma wave_eq (A B : ℕ) (m : ZMod q) :
    wave A B m = intervalFourier q (A+1:ℕ) (B-A) m := by
  rw [wave,show Ioc A B = Ico (A+1) (B+1) by ext; simp only [mem_Ico,mem_Ioc];omega,sum_Ico_eq_sum_range,intervalFourier]
  simp [Nat.succ_sub_succ_eq_sub,Nat.cast_add]

lemma active_sum {α : Type*} [AddCommMonoid α] (g : ZMod q → α) :
    (∑ m ∈ active q, g m) = ∑ k ∈ Ico 1 q, g (k : ZMod q) := by
  symm
  refine sum_bij' (fun k _ => (k:ZMod q)) (fun m _ => m.val) ?_ ?_ ?_
    (fun m _ => ZMod.natCast_zmod_val _) (fun _ _ => rfl)
  · intro k hk
    obtain ⟨hp,hl⟩ := mem_Ico.mp hk
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro he
    have h := ZMod.val_natCast_of_lt hl
    rw [he,ZMod.val_zero] at h
    omega
  · intro m hm
    exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun e =>
      (mem_erase.mp hm).1 (by simpa [e] using (ZMod.natCast_zmod_val m).symm)),m.val_lt⟩
  · exact fun _ hk => ZMod.val_natCast_of_lt (mem_Ico.mp hk).2

theorem weighted_lone (q : ℕ) [NeZero q] (A B : ℕ) :
    ∑ m ∈ active q, size m * ‖wave A B m‖ ≤ (q:ℝ)*loss q := by
  rw [active_sum]
  have hq := NeZero.pos q
  calc
    _ ≤ ∑ k ∈ Ico 1 q, (q:ℝ)*((q.gcd k:ℝ)*(k:ℝ)⁻¹ +
        (q.gcd k:ℝ)*((q-k:ℕ):ℝ)⁻¹) := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
      rw [wave_eq,size,ZMod.val_natCast_of_lt h₂]
      refine (mul_le_mul_of_nonneg_left
        (intervalFourier_norm_le_reciprocals _ _ k h₁ h₂) (by positivity)).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,loss]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [gcd_harmonic hq,gcd_rev_harmonic hq]

end JointTenth.Box

end
end

section
open Finset Real Goldbach.Dyadic2k.HighModulus
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
noncomputable section
namespace JointTenth.Box

variable {q : ℕ} [NeZero q]

def hit (c : (ZMod q)ˣ) (x y : ℕ) : ℝ :=
  if (x:ZMod q)*(y:ZMod q) = (c:ZMod q) then 1 else 0

def fiber (A B C D : ℕ) (c : (ZMod q)ˣ) :=
  ∑ x ∈ Ioc A B, ∑ y ∈ Ioc C D, hit c x y

def delta (x : ℕ) (u : ZMod q) : ℂ := if (x:ZMod q) = u then 1 else 0

lemma hit_split (c : (ZMod q)ˣ) (x y : ℕ) :
    (hit c x y : ℂ) =
      ∑ u : (ZMod q)ˣ, delta x (↑u : ZMod q) * delta y ((c:ZMod q)*(↑u⁻¹:ZMod q)) := by
  by_cases hx : IsUnit (x:ZMod q)
  · let v := hx.unit
    have hv : (v:ZMod q) = x := hx.unit_spec
    rw [sum_eq_single v]
    · have he : (x:ZMod q)*(y:ZMod q) = c ↔ (y:ZMod q) = c*(↑v⁻¹:ZMod q) := by
        rw [← hv]
        constructor
        · intro h
          rw [← h,mul_comm (v:ZMod q),mul_assoc,show (v:ZMod q)*(↑v⁻¹:ZMod q)=1 from v.val_inv,mul_one]
        · intro h
          rw [h,mul_comm _ ((c:ZMod q)*_),mul_assoc,show (↑v⁻¹:ZMod q)*(v:ZMod q)=1 from v.inv_val,mul_one]
      have h₀ : (x:ZMod q) = v := hv.symm
      simp only [hit,delta,ite_eq_left h₀,one_mul,he,apply_ite Complex.ofReal,
        Complex.ofReal_one,Complex.ofReal_zero]
    · intro w _ hw
      have hn : (x:ZMod q) ≠ w := fun h => hw (Units.ext (hv.trans h).symm)
      simp [delta,hn]
    exact fun hn => (hn (mem_univ _)).elim
  have hn : (x:ZMod q)*(y:ZMod q) ≠ (c:ZMod q) :=
    fun e => hx (isUnit_of_mul_isUnit_left (y:=(y:ZMod q)) (e.symm ▸ c.isUnit))
  rw [hit,ite_eq_right_iff.mpr (fun h => (hn h).elim),Complex.ofReal_zero]
  symm
  refine sum_eq_zero fun u _ => ?_
  have hu : (x:ZMod q) ≠ u := fun e => hx (e.symm ▸ u.isUnit)
  simp [delta,hu]

lemma delta_sum (A B : ℕ) (u : ZMod q) :
    ∑ x ∈ Ioc A B, delta x u =
      (q:ℂ)⁻¹ * ∑ m : ZMod q, wave A B m * ZMod.stdAddChar ((-m)*u) := by
  have orth (x : ℕ) : delta x u =
      (q:ℂ)⁻¹ * ∑ m : ZMod q, ZMod.stdAddChar (m*(x:ZMod q)) *
          ZMod.stdAddChar ((-m)*u) := by
    have he (m : ZMod q) : m*(x:ZMod q)+(-m)*u = m*((x:ZMod q)-u) := by ring
    simp_rw [← AddChar.map_add_eq_mul,he]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),ZMod.card]
    by_cases hx : (x:ZMod q) = u
    · simp [delta,hx,NeZero.ne q]
    simp [delta,hx,sub_ne_zero.mpr hx]
  simp_rw [orth,wave]
  rw [← mul_sum,sum_comm]
  simp only [sum_mul]

def spectrum (c : (ZMod q)ˣ) (m n : ZMod q) :=
  kloostermanSum q (-m) ((c:ZMod q)*(-n))

lemma fiber_expansion (A B C D : ℕ) (c : (ZMod q)ˣ) :
    (fiber A B C D c : ℂ) =
      ((q:ℂ)⁻¹)^2 * ∑ m : ZMod q, ∑ n : ZMod q,
        (wave A B m * wave C D n) * spectrum c m n := by
  have he : (fiber A B C D c : ℂ) = ∑ u : (ZMod q)ˣ,
      (∑ x ∈ Ioc A B, delta x (u:ZMod q)) *
        (∑ y ∈ Ioc C D, delta y ((c:ZMod q)*(↑u⁻¹:ZMod q))) := by
    simp only [fiber,Complex.ofReal_sum,hit_split,sum_mul]
    rw [sum_comm (s:=univ)]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    simp only [mul_sum]
  rw [he]
  simp_rw [delta_sum]
  simp only [spectrum,kloostermanSum,AddChar.map_add_eq_mul]
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  refine sum_congr rfl fun u _ => ?_
  rw [show (-m)*((c:ZMod q)*(↑u⁻¹:ZMod q)) = (c:ZMod q)*(-m)*(↑u⁻¹:ZMod q) by ring]
  ring

end JointTenth.Box

end
end

section
open Finset Real Goldbach.Dyadic2k.HighModulus
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
noncomputable section
namespace JointTenth.Box

variable {q : ℕ} [NeZero q]

def scale (q : ℕ) : ℝ := (q.divisors.card:ℝ) * √(q:ℝ)
def error (q : ℕ) : ℝ := 2 * scale q * (loss q)^2

lemma scale_nn (q : ℕ) : 0 ≤ scale q := by unfold scale;positivity
lemma error_nn (q : ℕ) : 0 ≤ error q := by unfold error scale;positivity

lemma weil (m n : ZMod q) : ‖kloostermanSum q m n‖ ≤ scale q * size m := by
  have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left m.val (NeZero.pos q))
    (Nat.gcd_dvd_gcd_of_dvd_right q (Nat.gcd_dvd_left m.val (n.val:ℤ).natAbs))
  have ht : √(q.gcd (m.val.gcd (n.val:ℤ).natAbs):ℝ) ≤ size m := by
    have hh : (q.gcd (m.val.gcd (n.val:ℤ).natAbs):ℝ) ≤ size m :=
      Nat.cast_le.mpr hg
    have hl := size_pos m
    exact (Real.sqrt_le_iff.mpr ⟨by linarith,hh.trans (by nlinarith)⟩)
  have hw := norm_kloostermanSum_le_weil q m (n.val:ℤ)
  rw [Int.cast_natCast,ZMod.natCast_zmod_val] at hw
  rw [scale,mul_right_comm]
  exact hw.trans (by gcongr)

lemma spectrum_bound (c : (ZMod q)ˣ) (m n : ZMod q) :
    ‖spectrum c m n‖ ≤ scale q * (size m * size n) := by
  refine (weil _ _).trans ?_
  rw [size_neg]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (zero_le_one.trans (size_pos _)) (size_pos _)) (scale_nn q)

lemma zero_left (c : (ZMod q)ˣ) (n : ZMod q) :
    spectrum c 0 n = kloostermanSum q 0 (-n) := by
  rw [spectrum,neg_zero,kloostermanSum_transfer_unit,mul_zero]

lemma difference (A B C D : ℕ) (c t : (ZMod q)ˣ) :
    (↑(fiber A B C D c - fiber A B C D t) : ℂ) =
      ((q:ℂ)⁻¹)^2 * ∑ m ∈ active q, ∑ n ∈ active q,
        (wave A B m * wave C D n) * (spectrum c m n - spectrum t m n) := by
  rw [Complex.ofReal_sub,fiber_expansion,fiber_expansion,← mul_sub,
    ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib,← mul_sub]
  refine congrArg (_ * ·) ?_
  rw [active,← add_sum_erase _ _ (mem_univ (0:ZMod q))]
  simp only [zero_left,sub_self,mul_zero,sum_const_zero,zero_add]
  refine sum_congr rfl fun m _ => ?_
  rw [← add_sum_erase _ _ (mem_univ (0:ZMod q))]
  simp [spectrum]

lemma summand (A B C D : ℕ) (c t : (ZMod q)ˣ) (m n : ZMod q) :
    ‖wave A B m * wave C D n * (spectrum c m n - spectrum t m n)‖ ≤
      2*scale q * ((size m * ‖wave A B m‖)*(size n*‖wave C D n‖)) := by
  rw [norm_mul,norm_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
    (add_le_add (spectrum_bound c m n) (spectrum_bound t m n))) (by positivity)).trans_eq ?_
  ring

end JointTenth.Box

end
end

section
open Finset Real Goldbach.Dyadic2k.HighModulus
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
noncomputable section
namespace JointTenth.Box

variable {q : ℕ} [NeZero q]

theorem fiber_bound (A B C D : ℕ) (c t : (ZMod q)ˣ) :
    |fiber A B C D c - fiber A B C D t| ≤ error q := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,difference,norm_mul,norm_pow,
    norm_inv,Complex.norm_natCast]
  have hp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have ht := loss_nn q
  have hs := scale_nn q
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans
    (sum_le_sum (fun m _ => (norm_sum_le ..).trans
      (sum_le_sum (fun n _ => summand A B C D c t m n))))) (by positivity)) ?_
  simp only [← mul_sum]
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul (weighted_lone q A B) (weighted_lone q C D)
        (sum_nonneg fun n _ => mul_nonneg (zero_le_one.trans (size_pos n)) (norm_nonneg _))
        (by positivity)) (by positivity : 0 ≤ 2*scale q)) (by positivity)).trans_eq ?_
  unfold error
  field_simp

lemma hit_total (x y : ℕ) :
    ∑ c : (ZMod q)ˣ, hit c x y = if (x*y).Coprime q then 1 else 0 := by
  have he : (x*y).Coprime q ↔ IsUnit ((x:ZMod q)*(y:ZMod q)) := by
    rw [← Nat.cast_mul,ZMod.isUnit_iff_coprime]
  by_cases h : (x*y).Coprime q
  · let c := (he.mp h).unit
    have hc : (c:ZMod q) = (x:ZMod q)*(y:ZMod q) := (he.mp h).unit_spec
    rw [ite_eq_left h,sum_eq_single c]
    · simp [hit,hc]
    · intro v _ hv
      have hn : (x:ZMod q)*(y:ZMod q) ≠ v := fun e => hv (Units.ext (hc.trans e).symm)
      simp [hit,hn]
    exact fun ha => (ha (mem_univ _)).elim
  rw [ite_eq_right h]
  refine sum_eq_zero fun c _ => ?_
  have hn : (x:ZMod q)*(y:ZMod q) ≠ c := fun e => h (he.mpr (e.symm ▸ c.isUnit))
  simp [hit,hn]

def centered (c : (ZMod q)ˣ) (x y : ℕ) :=
  hit c x y - (if (x*y).Coprime q then (q.totient:ℝ)⁻¹ else 0)

lemma total_centered (c : (ZMod q)ˣ) (x y : ℕ) :
    (q.totient:ℝ) * centered c x y = ∑ t : (ZMod q)ˣ, (hit c x y - hit t x y) := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,ZMod.card_units_eq_totient,
    hit_total,centered,mul_sub]
  have hp : (q.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  split <;> simp [hp]

theorem rectangle (A B C D : ℕ) (c : (ZMod q)ˣ) :
    |∑ x ∈ Ioc A B, ∑ y ∈ Ioc C D, centered c x y| ≤ error q := by
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp]
  have h : (q.totient:ℝ)*(∑ x ∈ Ioc A B, ∑ y ∈ Ioc C D, centered c x y) =
      ∑ t : (ZMod q)ˣ, (fiber A B C D c - fiber A B C D t) := by
    simp_rw [mul_sum,total_centered,fiber,← sum_sub_distrib]
    rw [sum_comm (s:=univ)]
    exact sum_congr rfl fun x _ => sum_comm
  rw [h]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [sum_const,nsmul_eq_mul,card_univ,ZMod.card_units_eq_totient] using
    (sum_le_sum (s:=univ) (fun t _ => fiber_bound A B C D c t))

end JointTenth.Box

end
end

section
open Finset Real Goldbach.Dyadic2k.HighModulus
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
noncomputable section
namespace JointTenth.Box

open private Goldbach.Dyadic2k.HighModulus.r3_prefix_sum from
  Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part008

variable {q L : ℕ}

lemma vanish (hL : L.Coprime q) {u n : ℕ} (hu : ¬ u.Coprime q) :
    hbKernel L q (u*n) = 0 := by
  have hn : ¬ (u*n).Coprime q := fun h => hu (Nat.coprime_mul_iff_left.mp h).1
  have he : (u*n) % q ≠ L % q := by
    intro h
    apply hn
    rw [← ZMod.isUnit_iff_coprime,(ZMod.natCast_eq_natCast_iff' _ _ _).mpr h,
      ZMod.isUnit_iff_coprime]
    exact hL
  simp [hbKernel,hn,he]

lemma center_eq [NeZero q] (hL : L.Coprime q) {u : ℕ} (hu : u.Coprime q) :
    ∃ c : (ZMod q)ˣ, ∀ x y : ℕ, hbKernel L q (u*(x*y)) = centered c x y := by
  let a := ((ZMod.isUnit_iff_coprime L q).mpr hL).unit
  let b := ((ZMod.isUnit_iff_coprime u q).mpr hu).unit
  have ha : (a : ZMod q) = L := rfl
  have hb : (b : ZMod q) = u := rfl
  refine ⟨b⁻¹*a,fun x y => ?_⟩
  have he : u*(x*y) % q = L % q ↔ (x:ZMod q)*(y:ZMod q) = ↑(b⁻¹*a) := by
    rw [← ZMod.natCast_eq_natCast_iff',Nat.cast_mul,Nat.cast_mul,← ha,← hb,Units.val_mul]
    constructor
    · intro h
      rw [← h,← mul_assoc,show (↑b⁻¹:ZMod q)*↑b = 1 from b.inv_val,one_mul]
    intro h
    rw [h,← mul_assoc,show (↑b:ZMod q)*(↑b⁻¹:ZMod q) = 1 from b.val_inv,one_mul]
  simp only [centered,hit,hbKernel,he,Nat.coprime_mul_iff_left]
  split_ifs <;> first | rfl | tauto

theorem plain_pair (hq : 0 < q) (hL : L.Coprime q) (u A B C D : ℕ) :
    |∑ x ∈ Ioc A B, ∑ y ∈ Ioc C D, hbKernel L q (u*(x*y))| ≤ error q := by
  let : NeZero q := ⟨hq.ne'⟩
  by_cases hu : u.Coprime q
  · obtain ⟨c,hc⟩ := center_eq hL hu
    simp_rw [hc]
    exact rectangle _ _ _ _ _
  simp only [vanish hL hu,sum_const_zero,abs_zero]
  exact error_nn q

theorem plain_one (hq : 0 < q) (hL : L.Coprime q) (u A B : ℕ) :
    |∑ x ∈ Ioc A B, hbKernel L q (u*x)| ≤ 4 := by
  let : NeZero q := ⟨hq.ne'⟩
  by_cases h : A ≤ B
  · have he : Ioc A B = Ico (A+1) (B+1) := by
      ext x; simp only [mem_Ico,mem_Ioc];omega
    rw [he,sum_Ico_eq_sub _ (by omega)]
    exact (abs_sub ..).trans ((add_le_add (Goldbach.Dyadic2k.HighModulus.r3_prefix_sum hL (B+1) u)
      (Goldbach.Dyadic2k.HighModulus.r3_prefix_sum hL (A+1) u)).trans_eq (by norm_num))
  simp [Ioc_eq_empty_of_le (le_of_not_ge h)]

end JointTenth.Box

end
end

section
open Finset Real Goldbach.Dyadic2k.HighModulus
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
noncomputable section
namespace JointTenth.Box

open scoped ArithmeticFunction.Moebius

def gate (L n : ℕ) : ℝ := if n.Coprime L then 1 else 0

variable {q L d : ℕ} {B : ℝ}

lemma mobius (h : 0 < L) (n : ℕ) :
    gate L n = ∑ d ∈ L.divisors, if d ∣ n then (μ d:ℝ) else 0 := by
  apply Complex.ofReal_injective
  simpa only [gate,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_intCast,
    Complex.ofReal_one,Complex.ofReal_zero] using
    (WideZero.sum_moebius_gcd_eq_coprime n L h.ne').symm

lemma multiples (hd : 0 < d) (a b : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ Ioc a b with d ∣ x, f x = ∑ i ∈ Ioc (a/d) (b/d), f (d*i) := by
  symm
  refine sum_bij' (fun i _ => d*i) (fun x _ => x/d) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd).mp ha,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hb⟩,dvd_mul_right _ _⟩
  · intro x hx
    obtain ⟨hc,hdx⟩ := mem_filter.mp hx
    rw [mem_Ioc,Nat.div_lt_iff_lt_mul hd,Nat.div_mul_cancel hdx]
    exact ⟨(mem_Ioc.mp hc).1,Nat.div_le_div_right (mem_Ioc.mp hc).2⟩
  · exact fun _ _ => Nat.mul_div_cancel_left _ hd
  · exact fun _ hx => Nat.mul_div_cancel' (mem_filter.mp hx).2

lemma mask (h : 0 < L) (a b : ℕ) (f : ℕ → ℝ)
    (hf : ∀ d i j : ℕ, |∑ x ∈ Ioc i j, f (d*x)| ≤ B) :
    |∑ x ∈ Ioc a b, gate L x * f x| ≤ (L.divisors.card:ℝ)*B := by
  simp_rw [mobius h,sum_mul]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hu (d) (hd : d ∈ L.divisors) :
      |∑ x ∈ Ioc a b, (if d ∣ x then (μ d:ℝ) else 0)*f x| ≤ B := by
    simp only [ite_mul,zero_mul,← sum_filter,← mul_sum,multiples (Nat.pos_of_mem_divisors hd)]
    rw [abs_mul]
    have hm : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (hf d _ _)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hu

theorem clean_one (h : 0 < L) (hq : 0 < q) (hL : L.Coprime q) (u a b : ℕ) :
    |∑ x ∈ Ioc a b, gate L x * hbKernel L q (u*x)| ≤ (L.divisors.card:ℝ)*4 := by
  apply mask h
  intro d i j
  simp only [← mul_assoc]
  exact plain_one hq hL _ _ _

theorem clean_pair (h : 0 < L) (hq : 0 < q) (hL : L.Coprime q)
    (u a b c e : ℕ) :
    |∑ x ∈ Ioc a b, gate L x * ∑ y ∈ Ioc c e, gate L y * hbKernel L q (u*(x*y))| ≤
      (L.divisors.card:ℝ)*((L.divisors.card:ℝ)*error q) := by
  apply mask h
  intro d i j
  rw [sum_comm]
  simp only [← mul_sum]
  apply mask h
  intro t v w
  rw [sum_comm]
  simp only [show ∀ x y : ℕ, u*(d*x*(t*y)) = (u*d*t)*(x*y) from fun _ _ => by ring]
  exact plain_pair hq hL _ _ _ _ _

end JointTenth.Box

end
end

section
open Finset Real Goldbach.Dyadic2k.HighModulus
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
noncomputable section
namespace JointTenth.Box

variable {q L H : ℕ} {A B : ArithmeticFunction ℝ}

def height (H : ℕ) := 1 + Real.log H

lemma height_pos (H : ℕ) : 0 < height H := add_pos_of_pos_of_nonneg one_pos (Real.log_natCast_nonneg H)

lemma parts {a b : ℕ} (hb : b ≤ H) (ha : R3Increasing A)
    {T : ℝ} (ht : 0 ≤ T) (f : ℕ → ℝ)
    (hf : ∀ i j, |∑ x ∈ Ioc i j, f x| ≤ T) :
    |∑ x ∈ Ioc a b, A x*f x| ≤ height H*T := by
  let Δ (i : ℕ) := A (i+1)-A i
  have hp (i : ℕ) : 0 ≤ Δ i := sub_nonneg.mpr (ha.1 (Nat.le_succ _))
  have hs (j : ℕ) : ∑ i ∈ range j, Δ i = A j := by
    rw [show (∑ i ∈ range j, Δ i) = _ from sum_range_sub (fun i => A i) j]
    simp
  have he : (∑ x ∈ Ioc a b, A x*f x) =
      ∑ i ∈ range b, Δ i * ∑ x ∈ Ioc (max a i) b, f x := by
    have heq (i : ℕ) : Ioc (max a i) b = (Ioc a b).filter (i < ·) := by
      ext x; simp only [mem_Ioc,mem_filter,max_lt_iff];tauto
    simp_rw [heq,sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm (s:=range b)]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_filter,show (range b).filter (· < x) = range x from by
      ext i; simp only [mem_filter,mem_range];have := mem_Ioc.mp hx;omega,← sum_mul,hs]
  rw [he]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => ?_)).trans
    ((sum_mul (s:=range b) (f:=Δ) (a:=T)).ge.trans ?_))
  · rw [abs_mul,abs_of_nonneg (hp i)]
    exact mul_le_mul_of_nonneg_left (hf _ _) (hp _)
  rw [hs]
  exact mul_le_mul_of_nonneg_right ((ha.1 hb).trans (ha.2 H)) ht

theorem single (h : 0 < L) (hq : 0 < q) (hL : L.Coprime q) (u a b : ℕ)
    (hb : b ≤ H) (ha : R3Increasing A) :
    |∑ x ∈ Ioc a b, A x * (gate L x * hbKernel L q (u*x))| ≤ height H*((L.divisors.card:ℝ)*4) :=
  parts hb ha (by positivity) _ (clean_one h hq hL u)

def gap (L q : ℕ) := (L.divisors.card:ℝ)*((L.divisors.card:ℝ)*error q)

theorem double (h : 0 < L) (hq : 0 < q) (hL : L.Coprime q)
    (u a b c d : ℕ) (hb : b ≤ H) (hd : d ≤ H) (ha : R3Increasing A) (hc : R3Increasing B) :
    |∑ x ∈ Ioc a b, A x * (gate L x *
      ∑ y ∈ Ioc c d, B y * (gate L y * hbKernel L q (u*(x*y))))| ≤
      height H*(height H*gap L q) := by
  have hg : 0 ≤ gap L q := by have := error_nn q; unfold gap;positivity
  apply parts hb ha (mul_nonneg (height_pos _).le hg)
  intro i j
  simp only [mul_sum]
  rw [sum_comm]
  have he (x y : ℕ) : gate L x * (B y * (gate L y * hbKernel L q (u*(x*y)))) =
      B y * (gate L x * (gate L y * hbKernel L q (u*(x*y)))) := mul_left_comm ..
  simp_rw [he,← mul_sum]
  apply parts hd hc hg
  intro s t
  rw [sum_comm]
  simpa only [gap,mul_sum] using clean_pair h hq hL u i j s t

end JointTenth.Box

end
end
