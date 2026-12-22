import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Identity
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MixedMoment
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part014

section

/-!
Level .565 variants of the moving-residue estimates from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.
Unchanged data and estimates use the original declarations.
-/
open private Goldbach.Dyadic2k.HighModulus.r5_mix_cancel from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part018
open private Goldbach.Dyadic2k.HighModulus.r5_mix_cancel_right from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part018
open private Goldbach.Dyadic2k.HighModulus.r5_mix_nroot from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part018
open private Goldbach.Dyadic2k.HighModulus.r5_tiny from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part018


/- R6DispScales from Part015. -/

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {H M N Q D R P J e : ℕ} {A A₀ : ℕ → ℝ} {δ : ℝ}
theorem r6_R2565 (hH : (1:ℝ) ≤ H) (hp : R4Physical H P M N A₀ A)
    (hs : R4Scale565 H (r4X H N) Q D R) :
    (R:ℝ)^2 ≤ (H:ℝ)^(47/100:ℝ) := by
  have hx : 332/1000 ≤ r4X H N :=
    (hbSplit_admissible565 (by linarith [hp.exponent.1]) hp.exponent.2).1
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hs.rmax 2).trans ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  apply Real.rpow_le_rpow_of_exponent_le hH
  norm_num
  linarith

theorem r6_freq_cap565 (hH : (1:ℝ) ≤ H) (hx : 2000 ≤ (H:ℝ)^(1/1000:ℝ))
    (hn : (N:ℝ) ≤ (H:ℝ)^(1/2:ℝ)) (hr : (R:ℝ)^2 ≤ (H:ℝ)^(47/100:ℝ))
    (_hd : 0 < δ) (hu : δ ≤ (H:ℝ)^(1/1000:ℝ)) :
    16 * (3*(N:ℝ) + 96*δ*R^2) * R^2 ≤ H := by
  have h : 0 < (H:ℝ) := zero_lt_one.trans_le hH
  have h₁ : δ*(R:ℝ)^2 ≤ (H:ℝ)^(1/2:ℝ) := by
    refine (mul_le_mul hu hr (sq_nonneg _) (by positivity)).trans ?_
    rw [← Real.rpow_add h]
    exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  calc
    _ ≤ 1584*(H:ℝ)^(1/2:ℝ) * (H:ℝ)^(47/100:ℝ) :=
      mul_le_mul (by linarith only [hn,h₁]) hr (sq_nonneg _) (by positivity)
    _ ≤ (H:ℝ)^(1/1000:ℝ)*(H:ℝ)^(1/2:ℝ)*(H:ℝ)^(47/100:ℝ) := by
      gcongr
      linarith
    _ ≤ _ := by
      rw [← Real.rpow_add h,← Real.rpow_add h]
      exact Real.rpow_le_self_of_one_le hH (by norm_num)

theorem r6_second_cap565 (hH : (1:ℝ) ≤ H) (hx : 2000 ≤ (H:ℝ)^(1/1000:ℝ))
    (hr : (R:ℝ)^2 ≤ (H:ℝ)^(47/100:ℝ)) (he : e ∈ r4Aux H N)
    (_hd : 0 < δ) (hu : δ ≤ (H:ℝ)^(1/1000:ℝ)) :
    24*δ*e*R^2 ≤ (H:ℝ) := by
  have h : 0 < (H:ℝ) := zero_lt_one.trans_le hH
  calc
    _ ≤ 24*(H:ℝ)^(1/1000:ℝ)*(4*(H:ℝ)^(1/1000:ℝ))*(H:ℝ)^(47/100:ℝ) := by
      have he' := r6_e_upper hH he
      gcongr
    _ = 96*(H:ℝ)^(1/1000:ℝ)*(H:ℝ)^(1/1000:ℝ)*(H:ℝ)^(47/100:ℝ) := by ring
    _ ≤ (H:ℝ)^(1/1000:ℝ)*(H:ℝ)^(1/1000:ℝ)*(H:ℝ)^(1/1000:ℝ)*(H:ℝ)^(47/100:ℝ) := by
      gcongr
      linarith
    _ ≤ _ := by
      repeat rw [← Real.rpow_add h]
      exact Real.rpow_le_self_of_one_le hH (by norm_num)

end
end Goldbach.Dyadic2k.HighModulus
end


/- R6DispSupport from Part015. -/

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {H M N Q D R P E e ρ σ : ℕ} {A A₀ : ℕ → ℝ} {δ : ℝ}
theorem r6_height_cap565 (hH : (1:ℝ) ≤ H) (hx : 2000 ≤ (H:ℝ)^(1/1000:ℝ))
    (hp : R4Physical H P M N A₀ A) (hs : R4Scale565 H (r4X H N) Q D R)
    (h₀ : Q*D*E ≤ N) (he : 0 < E)
    (hd : 0 < δ) (hu : δ ≤ (H:ℝ)^(1/1000:ℝ)) (s : Bool) :
    4*r6DispF N Q D E*r6DispB M Q D R δ*r5WSize s R*(4*(r5WSize (!s) R)^2) ≤ H := by
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  let F := r6DispF N Q D E
  let B := r6DispB M Q D R δ
  have hf := r6_fb_upper hn hp.order hs.qpos hs.dpos he h₀ hd R
  have hv := (r6_T_size s hs.rpos).2.2
  have hx' : 16*((F:ℝ)*B)*((r5WSize s R:ℝ)*(r5WSize (!s) R:ℝ)^2) ≤ (H:ℝ) := by
    refine LE.le.trans ?_ (r6_freq_cap565 hH hx hp.half (r6_R2565 hH hp hs) hd hu)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hf (by norm_num))
      (by exact_mod_cast hv) (by positivity) (by positivity)
  have hy : 16*(F*B)*(r5WSize s R*(r5WSize (!s) R)^2) ≤ H := by exact_mod_cast hx'
  refine le_trans (le_of_eq ?_) hy
  unfold F B
  ring

end
end Goldbach.Dyadic2k.HighModulus
end


/- R6DispChoice from Part015. -/

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
structure R6DispRanges565 (H M N Q D R : ℕ) (δ : ℝ) : Prop where
  nlarge : 20 ≤ N*r5WSize (r5DispShort H N) R
  f_lower : 2*N ≤ Q*D*r4ZeroE H N*r6DispF N Q D (r4ZeroE H N)
  f_upper : (r6DispF N Q D (r4ZeroE H N):ℝ) ≤ 3*N/((Q:ℝ)*D*r4ZeroE H N)
  first : δ*r5LengthCap M Q D R ≤ r6DispB M Q D R δ
  height : 4*r6DispF N Q D (r4ZeroE H N)*r6DispB M Q D R δ*r5WSize (r5DispShort H N) R*
    (4*(r5WSize (!(r5DispShort H N)) R)^2) ≤ H
  second : ∀ e ∈ r4Aux H N, ∀ C ∈ r5Centers (N*r5WSize (r5DispShort H N) R),
    r6DispM N e C (r5WSize (!(r5DispShort H N)) R) δ ≤ H
  qde : Q*D*r4ZeroE H N ≤ N
  rmax : 2*R ≤ H

theorem r6_disp_ranges565 :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (A₀ A : ℕ → ℝ),
    R4Physical H P M N A₀ A → R4Scale565 H (r4X H N) Q D R →
    ∀ δ : ℝ, 0 < δ → δ ≤ (H:ℝ)^(1/1000:ℝ) → R6DispRanges565 H M N Q D R δ := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [r4_zero_scales565,ht.eventually_ge_atTop 1,
    ht.eventually ((tendsto_rpow_atTop (show 0 < (1/1000:ℝ) by norm_num)).eventually_ge_atTop 2000),
    ht.eventually ((tendsto_rpow_atTop (show 0 < (1/1000000:ℝ) by norm_num)).eventually_ge_atTop 20)]
    with H hscale hH hx hy P M N Q D R A₀ A hp hs δ hd hu
  change (1:ℝ) ≤ H at hH
  change 2000 ≤ (H:ℝ)^(1/1000:ℝ) at hx
  change 20 ≤ (H:ℝ)^(1/1000000:ℝ) at hy
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  obtain ⟨hf,hr⟩ := hscale N Q D R hn hp.exponent hs
  have he := r4_zero_e_pos (by exact_mod_cast hH : 0 < H) N
  have hprod : 0 < Q*D*r4ZeroE H N := Nat.mul_pos (Nat.mul_pos hs.qpos hs.dpos) he
  have hf' : Q*D*r4ZeroE H N ≤ N := by
    exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith :
      1 ≤ (H:ℝ)^(1/1000000:ℝ))).trans hf
  have hn' : 20 ≤ N := by
    have h : (1:ℝ) ≤ ((Q*D*r4ZeroE H N:ℕ):ℝ) := by exact_mod_cast hprod
    exact_mod_cast hy.trans ((le_mul_of_one_le_left (by positivity) h).trans hf)
  have hx' := hn'.trans (Nat.le_mul_of_pos_right N (r5_wsize_pos (r5DispShort H N) hs.rpos))
  refine ⟨hx',r6_f_lower hs.qpos hs.dpos he N,r6_f_upper hs.qpos hs.dpos he hf',
    Nat.le_ceil _,r6_height_cap565 hH hx hp hs hf' he hd hu _,?_,hf',hr⟩
  · intro e he' C hc
    have h := r6_second_length (e := e) _ hn hs.rpos hd (r5_centers_range hx' hc).2.2
    exact Nat.cast_le.mp (h.trans (r6_second_cap565 hH hx (r6_R2565 hH hp hs) he' hd hu))

end
end Goldbach.Dyadic2k.HighModulus
end


/- R5BadScale from Part018. -/

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r5_bad_scale565 (a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ),
      R4Physical H P M N B A → R4Scale565 H (r4X H N) Q D R → R5BadScale H N Q D R a := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [r4_zero_scales565,eventually_ge_atTop 6,hlog.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 1000,
    ht.eventually (abl_eventually_roughPrime_omega_budget 2 a)]
    with H hs hH hL hU hw P M N Q D R B A hp h
  change 2 ≤ Real.log H at hL
  change 1000 ≤ Real.log (Real.log H) at hU
  have h₀ : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hz : (ablRoughPrimeBound H:ℝ) ≤ (H:ℝ)^(1/1000000:ℝ) := by
    refine (Nat.floor_le (show 0 ≤ ablRoughCutoff H by unfold ablRoughCutoff; positivity)).trans ?_
    rw [ablRoughCutoff,Real.rpow_def_of_pos h₀,Real.exp_le_exp]
    have hh : 0 < Real.log (Real.log H) := by linarith
    rw [div_le_iff₀ (pow_pos hh 2),mul_assoc]
    refine le_mul_of_one_le_right (by linarith) ?_
    nlinarith
  have hn := hp.short
  obtain ⟨hu,hr⟩ := hs N Q D R (by omega) hp.exponent h
  refine ⟨hH,hL,h.qpos,h.dpos,h.rpos,by omega,
    (Nat.mul_le_mul_right N (show 2 ≤ M by have := hp.order; omega)).trans hp.upper,
    hr,hw.1,?_,?_⟩
  · unfold r5Y
    exact_mod_cast (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans hu
  · intro j hj hu
    exact hw.2 j hj (by exact_mod_cast hu.trans (show 6*H ≤ H^2 by nlinarith))

end
end Goldbach.Dyadic2k.HighModulus
end


/- R5BadZBound from Part018. -/

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {H N Q D R a P M J : ℕ} {A B : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
theorem r5_bad_z_bound565 : R5Bound565 r5BadZCost := by
  intro J P a
  let b := r5BadZPow J+r4EnergyPow J
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (r5_bad_scale565 (b+(a+1))),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop
      (32*r5Integral)] with k hu hl H M N B A hp Q D R hs ell hℓ
  have h := hu P M N Q D R B A hp hs
  have hQ := h.hQ
  have hD := h.hD
  have hL : 0 < Real.log H := zero_lt_two.trans_le h.hL
  refine (h.z_sum hp hℓ).trans (le_trans (le_of_eq ?_) (r5_pay (H := H) M N Q D a hl hL))
  unfold r4V0
  rw [pow_add (Real.log H) b (a+1)]
  unfold b
  field_simp; rfl

end
end Goldbach.Dyadic2k.HighModulus
end


/- R5MixScale from Part018. -/

section
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped SchwartzMap
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
structure R5MixScale565 (H M N Q D R : ℕ) (U : ℝ) : Prop where
  big : 8 ≤ U
  base : U^10000 = (H:ℝ)
  long : (H:ℝ) ≤ U * ((M:ℝ)*N)
  upper : (N:ℝ) ≤ U^5000
  lower : U^3330 ≤ (N:ℝ)
  qlow : (N:ℝ) ≤ (Q:ℝ)*U^655
  qhigh : 2*Q ≤ N
  qr : (Q:ℝ)*R ≤ U^5650
  small : (D:ℝ) ≤ U
  bd : R5BadScale H N Q D R 0
  aux : 2*r4ZeroE H N ≤ N
  tau : ∀ a : ℕ, 0 < a → a ≤ H^3 → (a.divisors.card:ℝ)*(3 + 2*Real.log a) ≤ U
  log : 1+Real.log H ≤ U
  profile : ∀ b : ℝ, |b| ≤ U → 5*r5C r5Fourier b ≤ U^3
  tail : r5Tail 10000 (U^654) (U^8) ≤ 1/U^70000

end
end Goldbach.Dyadic2k.HighModulus
end


/- R5MixEndDefs from Part018. -/

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
def R5MixTailNum565 : Prop :=
  ∀ (H M N Q D R r : ℕ) (U : ℝ), R5MixScale565 H M N Q D R U → 0 < M → M ≤ H →
    r ∈ r4Rs H R → Q * ((r:ℝ)*r5Tail 10000 (U^654) (U^8)) ≤
      (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*U)/2

def R5MixFreqNum565 : Prop :=
  ∀ (H M N Q D R n d a : ℕ) (U : ℝ), R5MixScale565 H M N Q D R U →
    0 < M → M ≤ H → n ∈ Ioc N (2*N) → d ∈ r4Ds H D → 0 < a → a ≤ H^3 →
    (M:ℝ)/d * (∑ t ∈ r5Frequencies (U^662),
      (5*r5C r5Fourier ((H:ℝ)/((M:ℝ)*n))/(Q:ℝ)^2) * r5Prefix n d a (2*Q) t) ≤
      (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*U)/2

end
end Goldbach.Dyadic2k.HighModulus
end


/- R5MixPower from Part018. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r5_mix_tail_large565 :
    ∀ᶠ U : ℝ in atTop, r5Tail 10000 (U^654) (U^8) ≤ 1/U^70000 := by
  filter_upwards [eventually_ge_atTop (r5Tail 10000 1 1),eventually_ge_atTop 1] with U hu h1
  have h₀ := zero_lt_one.trans_le h1
  have h : r5Tail 10000 (U^654) (U^8) = r5Tail 10000 1 1 * U^654 / U^80000 := by
    unfold r5Tail r3TailCost
    rw [← pow_mul,one_pow,div_one]
    norm_num only [Nat.reduceMul]
    ring
  rw [h]
  calc
    _ ≤ U * U^654 / U^80000 := by gcongr
    _ = U^655 / U^80000 := by rw [mul_comm,pow_succ U 654]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
      exact pow_le_pow_right₀ h1 (by decide)

theorem r5_mix_q_lower565 {Q D R N : ℕ} {U : ℝ} (hu : 8 ≤ U) (hd : (D:ℝ) ≤ U)
    (hr : (R:ℝ)*N ≤ U^5652) (h : U^4999 ≤ 8*(Q:ℝ)*D*R) :
    (N:ℝ) ≤ Q*U^655 := by
  have h₀ : 0 < U := by linarith
  have step (i j k : ℕ) (hij : i+2 = j+k) (hr' : (R:ℝ)*N ≤ U^i) (h' : U^j ≤ 8*(Q:ℝ)*D*R) :
      (N:ℝ) ≤ Q*U^k := by
    refine Goldbach.Dyadic2k.HighModulus.r5_mix_cancel hu hd hr' h' (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_
    rw [← pow_add,← hij,pow_add];ring
  exact step 5652 4999 655 (by decide) hr h

theorem r5_mix_sizes565 {H Q D R N : ℕ} (hh : 1 < (H:ℝ)) (hu : 8 ≤ r5U H)
    (hn : 0 < N) (hv : 333/1000 ≤ Real.log N / Real.log H)
    (hs : R4Scale565 H (r4X H N) Q D R) :
    r5U H^3330 ≤ (N:ℝ) ∧ (Q:ℝ)*R ≤ r5U H^5650 ∧
    (D:ℝ) ≤ r5U H ∧ (N:ℝ) ≤ Q*r5U H^655 := by
  have hH := zero_lt_one.trans hh
  let ν := Real.log N / Real.log H
  let x := r4X H N
  have hn' : (H:ℝ)^ν = N := Real.rpow_logb hH hh.ne' (by positivity)
  have hd : (D:ℝ) ≤ r5U H := hs.dmax.trans (Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num))
  have hr : (R:ℝ)*N ≤ r5U H^5652 := by
    rw [r5_u_pow,← hn']
    refine (mul_le_mul_of_nonneg_right hs.rmax (by positivity)).trans ?_
    rw [← Real.rpow_add hH]
    apply Real.rpow_le_rpow_of_exponent_le hh.le
    change 565/1000-hbSplit ν+ν ≤ _
    unfold hbSplit
    split <;> norm_num <;> linarith
  have hl : r5U H^4999 ≤ 8*(Q:ℝ)*D*R := by
    rw [r5_u_pow]
    exact (Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num : (1/10000:ℝ)*(4999:ℕ) ≤ 49999/100000)).trans hs.lower.le
  refine ⟨?_,?_,hd,r5_mix_q_lower565 hu hd hr hl⟩
  · rw [r5_u_pow,← hn']
    exact Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num;exact hv)
  · refine (mul_le_mul hs.qmax hs.rmax (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hH,add_sub_cancel,r5_u_pow]
    norm_num

end
end Goldbach.Dyadic2k.HighModulus
end


/- R5MixRegime from Part018. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r5_mix_scale565 (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (M N Q D R : ℕ) (B A : ℕ → ℝ),
    R4Physical H P M N B A → R4Scale565 H (r4X H N) Q D R →
    R5MixScale565 H M N Q D R (r5U H) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [r5_u_large.eventually_ge_atTop 8,r5_u_large.eventually r5_mix_profile_large,
    r5_u_large.eventually r5_mix_tail_large565,r5_tau_small,r5_bad_scale565 0,r5_energy_ranges565,
    ht.eventually (abl_eventually_logPower_mul_le_rpow P (C := 4) (η := 1/10000)
      (by norm_num) (by norm_num)),
    ht.eventually (abl_eventually_logPower_mul_le_rpow 1 (C := 2) (η := 1/10000)
      (by norm_num) (by norm_num)),
    ht.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1000000)).eventually_ge_atTop 2),
    r4_zero_scales565] with H hu hC hT hτ hb he hpw hlg hz h₁ M N Q D R B A hp hs
  have h := hb P M N Q D R B A hp hs
  have hh : 1 < (H:ℝ) := by exact_mod_cast (show 1 < H by have := h.hH;omega)
  obtain ⟨hl,hqr,hd,hq⟩ := r5_mix_sizes565 hh hu h.hN hp.exponent.1 hs
  have hN : (N:ℝ) ≤ r5U H^5000 := by rw [r5_u_pow];norm_num;exact hp.half
  have hQ : 2*Q ≤ N := by
    have hw := (h₁ N Q D R h.hN hp.exponent hs).1
    have hg := Nat.le_mul_of_pos_right Q hs.dpos
    have hf := Nat.le_mul_of_pos_right (Q*D) (r4_zero_e_pos (zero_lt_one.trans
      (show 1 < H by exact_mod_cast hh)) N)
    have hl' : Q*D*r4ZeroE H N*2 ≤ N :=
      by exact_mod_cast (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans hw
    omega
  have hx : (H:ℝ) ≤ r5U H*((M:ℝ)*N) := calc
    _ ≤ 4*(M:ℝ)*N*(Real.log H)^P := hp.lower
    _ = 4*(Real.log H)^P*((M:ℝ)*N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpw (by positivity)
  have hv : 1+Real.log H ≤ r5U H := by
    change 2*(Real.log H)^1 ≤ r5U H at hlg
    rw [pow_one] at hlg
    linarith [h.hL]
  exact ⟨hu,r5_u_eq H,hx,hN,hl,hq,hQ,hqr,hd,h,(he P M N Q D R B A hp hs).1,hτ,hv,hC,hT⟩

end
end Goldbach.Dyadic2k.HighModulus
end


/- R5MixTiny from Part018. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r5_mix_tail_num565 : R5MixTailNum565 := by
  intro H M N Q D R r U h hm _ hr
  have hU : 1 ≤ U := by linarith [h.big]
  have hH := h.bd.hH
  have hq := h.bd.hQ
  have hd := h.bd.hD
  have hQ : Q ≤ H := by have := h.qhigh;have := h.bd.hNH;omega
  have hD : D ≤ H := by have := h.bd.hDH;omega
  have hrH := (r4_zero_r_range hr).2.2.trans h.bd.hRH
  have hu : U ≤ (H:ℝ) := by rw [← h.base];exact le_self_pow₀ hU (by decide)
  have he : U^70000 = (H:ℝ)^7 := by rw [← h.base,← pow_mul]
  have ht := h.tail
  rw [he] at ht
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg r))
    (Nat.cast_nonneg Q)).trans ?_
  exact Goldbach.Dyadic2k.HighModulus.r5_tiny (by exact_mod_cast (show 2 ≤ H by omega)) (by exact_mod_cast hm)
    (by positivity) (by positivity) (by positivity) (by linarith) (by exact_mod_cast hQ)
    (by exact_mod_cast hD) hu (by exact_mod_cast hrH)

end
end Goldbach.Dyadic2k.HighModulus
end


/- R5MixFreq from Part018. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
theorem r5_mix_count565 {U : ℝ} (hu : 8 ≤ U) :
    ((r5Frequencies (U^662)).card:ℝ) ≤ U^663 := by
  have hu₀ : 0 < U := by linarith
  have h : r5Frequencies (U^662) = r3SignedFrequencies ⌊U^662⌋₊ := by
    unfold r5Frequencies r3SignedFrequencies
    rw [Int.natCast_floor_eq_floor (by positivity)]
  rw [h,r3_card_freq,Nat.cast_mul,Nat.cast_ofNat,pow_succ' U 662]
  exact mul_le_mul (by linarith) (Nat.floor_le (by positivity)) (by positivity) hu₀.le

theorem r5_mix_gcd565 {U : ℝ} (hu : 8 ≤ U) {t : ℤ} (ht : t ∈ r5Frequencies (U^662)) (n : ℕ) :
    Real.sqrt (n.gcd t.natAbs) ≤ U^331 := by
  have hu₀ : 0 < U := by linarith
  obtain ⟨ht₀,ht⟩ := mem_erase.mp ht
  obtain ⟨hl,hr⟩ := mem_Icc.mp ht
  have h₁ : (t.natAbs:ℤ) ≤ ⌊U^662⌋ := by omega
  have h₂ := Nat.le_of_dvd (Int.natAbs_pos.mpr ht₀) (Nat.gcd_dvd_right n t.natAbs)
  apply (Real.sqrt_le_iff).mpr
  rw [← pow_mul]
  refine ⟨by positivity, (Nat.cast_le.mpr h₂).trans ?_⟩
  exact (show (t.natAbs:ℝ) ≤ (⌊U^662⌋:ℤ) by rw [← Int.cast_natCast];exact Int.cast_le.mpr h₁).trans (Int.floor_le _)

private theorem r5_pay_prefix565 {U N Q : ℝ} (hu : 8 ≤ U) (h : N ≤ Q*U^655) :
    1 * (U^2 * (U * (U * U^331 * (U*N/U^1665)))) ≤ Q / U^674 := by
  have hu₀ : 0 < U := by linarith
  calc
    _ ≤ 1 * (U^2 * (U * (U * U^331 * (U*(Q*U^655)/U^1665)))) := by gcongr
    _ = _ := by field_simp

theorem R5MixScale565.initialSegment {H M N Q D R n d a : ℕ} {U : ℝ}
    (h : R5MixScale565 H M N Q D R U) (hn : n ∈ Ioc N (2*N))
    (hd : d ∈ r4Ds H D) (ha : 0 < a) (ha' : a ≤ H^3)
    {t : ℤ} (ht : t ∈ r5Frequencies (U^662)) :
    r5Prefix n d a (2*Q) t ≤ Q / U^674 := by
  have hu : 0 < U := by linarith [h.big]
  have hd₁ : 1 ≤ (d.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  have hn₀ := h.bd.hN.trans (mem_Ioc.mp hn).1
  have hnH := (mem_Ioc.mp hn).2.trans h.bd.hNH
  have hh : H ≤ H^3 := Nat.le_self_pow (by decide) _
  have hc : (a.divisors.card:ℝ) ≤ U := by
    have hl := Real.log_natCast_nonneg a
    exact (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 3+2*Real.log a)).trans
      (h.tau a ha ha')
  have hq := h.bd.hQ
  have hqH : 2*Q ≤ H := h.qhigh.trans ((mem_Ioc.mp hn).1.le.trans hnH)
  have hl := Real.log_le_log (by positivity : (0:ℝ)<↑(2*Q:ℕ))
    (show ((2*Q:ℕ):ℝ) ≤ H by exact_mod_cast hqH)
  have hL := Real.log_natCast_nonneg (2*Q)
  have hl' := (add_le_add_right hl (1:ℝ)).trans h.log
  have hN := h.bd.hN
  have hs := Goldbach.Dyadic2k.HighModulus.r5_mix_nroot h.big (by positivity : (0:ℝ)<N) h.lower
    (show (n:ℝ) ≤ 2*N by exact_mod_cast (mem_Ioc.mp hn).2)
  have hw : r5Weil n t ≤ U * U^331 * (U*N/U^1665) := by
    have hl₀ := Real.log_natCast_nonneg n
    rw [r5Weil,← mul_assoc,← mul_assoc,mul_comm (3 + 2*Real.log n)]
    exact mul_le_mul (mul_le_mul (h.tau n hn₀ (hnH.trans hh)) (r5_mix_gcd565 h.big ht n)
      (by positivity) hu.le) hs (by positivity) (by positivity)
  unfold r5Prefix
  refine le_trans ?_ (r5_pay_prefix565 h.big h.qlow)
  have hw₀ := r5_weil_nn n t
  exact mul_le_mul (inv_le_one_of_one_le₀ hd₁)
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hl' _) (mul_le_mul hc hw hw₀ hu.le)
      (by positivity) (by positivity)) (by positivity) zero_le_one

end
end Goldbach.Dyadic2k.HighModulus
end


/- R5MixEnd from Part018. -/

section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {H M N Q D R d e q r v : ℕ} {U : ℝ}
theorem R5MixScale565.m_lower (h : R5MixScale565 H M N Q D R U) : U^4999 ≤ (M:ℝ) := by
  have hU : 0 < U := lt_of_lt_of_le (by norm_num : (0:ℝ) < 8) h.big
  have step (i j : ℕ) (hb : U^(i+(j+1)) = (H:ℝ)) (hn : (N:ℝ) ≤ U^j) :
      U^i ≤ (M:ℝ) := by
    refine Goldbach.Dyadic2k.HighModulus.r5_mix_cancel_right (pow_pos hU (j+1)) ?_
    calc
      U^i * U^(j+1) = (H:ℝ) := by rw [← pow_add]; exact hb
      _ ≤ U * ((M:ℝ)*N) := h.long
      _ ≤ U * ((M:ℝ)*U^j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)) hU.le
      _ = (M:ℝ)*U^(j+1) := by rw [pow_succ' U j,mul_left_comm]
  exact step 4999 5000 h.base h.upper

theorem R5MixScale565.x_bound (h : R5MixScale565 H M N Q D R U) (hm : 0 < M)
    (hd : d ∈ r4Ds H D) (hr : r ∈ r4Rs H R) (hq : q ∈ Ico Q (2*Q)) :
    ((q*d*r:ℕ):ℝ)/M ≤ U^654 := by
  have hU : 1 ≤ U := le_trans (by norm_num : (1:ℝ) ≤ 8) h.big
  have h₀ := zero_lt_one.trans_le hU
  rw [div_le_iff₀ (by positivity : 0 < (M:ℝ))]
  have hd' := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).2.le
  have hqr : q*d*r ≤ 8*D*(Q*R) :=
    (Nat.mul_le_mul (Nat.mul_le_mul (mem_Ico.mp hq).2.le hd') (r4_zero_r_range hr).2.2).trans_eq
      (by ring)
  calc
    _ ≤ 8*(D:ℝ)*((Q:ℝ)*R) := by exact_mod_cast hqr
    _ ≤ U*U*U^5650 := mul_le_mul (mul_le_mul h.big h.small (Nat.cast_nonneg _) h₀.le)
      h.qr (by positivity) (by positivity)
    _ = U^5652 := by rw [← sq,← pow_add]
    _ ≤ U^654*U^4999 := by rw [← pow_add]; exact pow_le_pow_right₀ hU (by decide)
    _ ≤ _ := mul_le_mul_of_nonneg_left h.m_lower (by positivity)

theorem R5MixScale565.mask_range (h : R5MixScale565 H M N Q D R U)
    (he : e ∈ r4Aux H N) (hv : v ∈ Ioc N (2*N)) : 0 < 2*e*v ∧ 2*e*v ≤ H^3 := by
  have he₀ := r4_aux_pos he
  have heH := ((r4_zero_aux_mem he).2.trans h.aux).trans
    ((show N ≤ 2*N by omega).trans h.bd.hNH)
  have hvH := (mem_Ioc.mp hv).2.trans h.bd.hNH
  have hv₀ := h.bd.hN.trans (mem_Ioc.mp hv).1
  have hh : 2 ≤ H := le_trans (by decide : 2 ≤ 6) h.bd.hH
  exact ⟨by positivity,(Nat.mul_le_mul (Nat.mul_le_mul hh heH) hvH).trans_eq (by ring)⟩

end
end Goldbach.Dyadic2k.HighModulus
end


/- R5MixTotal from Part019. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
private theorem r5_mix_freq_pay565 {U M Q D : ℝ} (hu : 8 ≤ U) (hM : 0 ≤ M)
    (hQ : 0 < Q) (hD : 0 < D) (hd : D ≤ U) :
    M*(U^663*(U^3/Q^2*(Q/U^674))) ≤ M/(Q*D^2*U)/2 := by
  have hu₀ : 0 < U := by linarith
  have h : Q*D^2*U*2 ≤ Q*U^8 := calc
    _ ≤ Q*U^2*U*U := by gcongr; linarith
    _ = Q*U^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ U) (by decide)) hQ.le
  rw [div_div]
  refine le_trans ?_ (div_le_div_of_nonneg_left hM (by positivity) h)
  exact le_of_eq (by field_simp)

theorem r5_mix_freq_num565 : R5MixFreqNum565 := by
  intro H M N Q D R n d a U h hm _ hn hd ha ha'
  have hu : 0 < U := by linarith [h.big]
  have hq := h.bd.hQ
  have hd₀ := h.bd.hD
  have hN := h.bd.hN
  have hn₁ := (mem_Ioc.mp hn).1
  have hn₀ := hN.trans hn₁
  have h₁ : |(H:ℝ)/((M:ℝ)*n)| ≤ U := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    refine h.long.trans ?_
    gcongr
  have hw := h.profile _ h₁
  have hmd : (M:ℝ)/d ≤ M := div_le_self (by positivity)
    (by exact_mod_cast (mem_filter.mp (mem_filter.mp hd).1).2.1.pos)
  refine le_trans ?_ (r5_mix_freq_pay565 h.big (Nat.cast_nonneg M)
    (by exact_mod_cast hq : (0:ℝ) < Q) (by exact_mod_cast hd₀ : (0:ℝ) < D) h.small)
  have hc := r5C_nonneg r5Fourier ((H:ℝ)/((M:ℝ)*n))
  have hterm (t : ℤ) (ht : t ∈ r5Frequencies (U^662)) :
      5*r5C r5Fourier ((H:ℝ)/((M:ℝ)*n))/(Q:ℝ)^2 * r5Prefix n d a (2*Q) t ≤
        U^3/(Q:ℝ)^2*((Q:ℝ)/U^674) := by
    have hv := r5_weil_nn n t
    exact mul_le_mul (div_le_div_of_nonneg_right hw (sq_nonneg _))
      (h.initialSegment hn hd ha ha' ht) (by unfold r5Prefix;positivity) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity : 0 ≤ (M:ℝ)/d)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul hmd (mul_le_mul_of_nonneg_right (r5_mix_count565 h.big) (by positivity))
    (by positivity) (Nat.cast_nonneg _)

end
end Goldbach.Dyadic2k.HighModulus
end


/- R6LogAxis from Part019. -/

set_option maxHeartbeats 1000000 in
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
structure R6Axis565 where
  n : ℝ
  q : ℝ
  d : ℝ
  r : ℝ
  w : ℝ
  t : ℝ
  a : ℝ
  u : ℝ
  nr : 333/1000 ≤ n ∧ n ≤ 1/2
  q0 : 0 ≤ q
  d0 : 0 ≤ d
  r0 : 0 ≤ r
  q1 : q ≤ hbSplit n
  d1 : d ≤ r6η
  r1 : r ≤ 565/1000 - hbSplit n
  high : 49999/100000 ≤ r6ι + q + d + r
  cut : (n < 4399/10000 ∧ w = r ∧ t = 0 ∧ a = 0 ∧ u = 11*r6η) ∨
    (4399/10000 ≤ n ∧ w = 0 ∧ t = r ∧ a = 4*r6η ∧ u = 0)

def R6Axis565.f (x : R6Axis565) := x.n-x.q-x.d-x.a+2*r6ι

def R6Axis565.b (x : R6Axis565) := x.q+x.d+2*x.r+x.n-1+r6η+x.u+5*r6ι

def R6Axis565.y (x : R6Axis565) := r6η+x.a+x.r+x.t+5*r6ι

def R6Axis565.l (x : R6Axis565) := 1/10000+2*(x.n+x.w-x.r)/9+2*r6ι

def R6Axis565.z (x : R6Axis565) := 2*x.n+4*x.r-x.d-x.a-x.w

def R6Axis565.v (x : R6Axis565) := 1+x.n-x.q-x.d

variable (x : R6Axis565)
theorem R6Axis565.wt : x.w + x.t = x.r := by
  have hq := R6Axis565.q1 x
  have hr := R6Axis565.r1 x
  have hd := R6Axis565.d1 x
  have hn := R6Axis565.nr x
  have hq' := R6Axis565.q0 x
  have hr' := R6Axis565.r0 x
  have hd' := R6Axis565.d0 x
  have hs := R6Axis565.high x
  rcases R6Axis565.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis565.w0 : 0 ≤ x.w := by
  have hq := R6Axis565.q1 x
  have hr := R6Axis565.r1 x
  have hd := R6Axis565.d1 x
  have hn := R6Axis565.nr x
  have hq' := R6Axis565.q0 x
  have hr' := R6Axis565.r0 x
  have hd' := R6Axis565.d0 x
  have hs := R6Axis565.high x
  rcases R6Axis565.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis565.t0 : 0 ≤ x.t := by
  have hq := R6Axis565.q1 x
  have hr := R6Axis565.r1 x
  have hd := R6Axis565.d1 x
  have hn := R6Axis565.nr x
  have hq' := R6Axis565.q0 x
  have hr' := R6Axis565.r0 x
  have hd' := R6Axis565.d0 x
  have hs := R6Axis565.high x
  rcases R6Axis565.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis565.a0 : 0 ≤ x.a := by
  have hq := R6Axis565.q1 x
  have hr := R6Axis565.r1 x
  have hd := R6Axis565.d1 x
  have hn := R6Axis565.nr x
  have hq' := R6Axis565.q0 x
  have hr' := R6Axis565.r0 x
  have hd' := R6Axis565.d0 x
  have hs := R6Axis565.high x
  rcases R6Axis565.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis565.u0 : 0 ≤ x.u := by
  have hq := R6Axis565.q1 x
  have hr := R6Axis565.r1 x
  have hd := R6Axis565.d1 x
  have hn := R6Axis565.nr x
  have hq' := R6Axis565.q0 x
  have hr' := R6Axis565.r0 x
  have hd' := R6Axis565.d0 x
  have hs := R6Axis565.high x
  rcases R6Axis565.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis565.a1 : x.a ≤ 4*r6η := by
  have hq := R6Axis565.q1 x
  have hr := R6Axis565.r1 x
  have hd := R6Axis565.d1 x
  have hn := R6Axis565.nr x
  have hq' := R6Axis565.q0 x
  have hr' := R6Axis565.r0 x
  have hd' := R6Axis565.d0 x
  have hs := R6Axis565.high x
  rcases R6Axis565.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis565.n1 : x.n-x.a ≥ 0 := by
  have hq := R6Axis565.q1 x
  have hr := R6Axis565.r1 x
  have hd := R6Axis565.d1 x
  have hn := R6Axis565.nr x
  have hq' := R6Axis565.q0 x
  have hr' := R6Axis565.r0 x
  have hd' := R6Axis565.d0 x
  have hs := R6Axis565.high x
  rcases R6Axis565.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis565.q2 : x.q ≤ 1/2 := by
  have hq := R6Axis565.q1 x
  have hr := R6Axis565.r1 x
  have hd := R6Axis565.d1 x
  have hn := R6Axis565.nr x
  have hq' := R6Axis565.q0 x
  have hr' := R6Axis565.r0 x
  have hd' := R6Axis565.d0 x
  have hs := R6Axis565.high x
  rcases R6Axis565.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis565.r2 : x.r ≤ 1/4 := by
  have hq := R6Axis565.q1 x
  have hr := R6Axis565.r1 x
  have hd := R6Axis565.d1 x
  have hn := R6Axis565.nr x
  have hq' := R6Axis565.q0 x
  have hr' := R6Axis565.r0 x
  have hd' := R6Axis565.d0 x
  have hs := R6Axis565.high x
  rcases R6Axis565.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis565.f2 : x.f ≤ 1 := by
  have hq := R6Axis565.q1 x
  have hr := R6Axis565.r1 x
  have hd := R6Axis565.d1 x
  have hn := R6Axis565.nr x
  have hq' := R6Axis565.q0 x
  have hr' := R6Axis565.r0 x
  have hd' := R6Axis565.d0 x
  have hs := R6Axis565.high x
  rcases R6Axis565.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis565.f,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis565.f,r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis565.b0 : r6ι ≤ x.b := by
  have hq := R6Axis565.q1 x
  have hr := R6Axis565.r1 x
  have hd := R6Axis565.d1 x
  have hn := R6Axis565.nr x
  have hq' := R6Axis565.q0 x
  have hr' := R6Axis565.r0 x
  have hd' := R6Axis565.d0 x
  have hs := R6Axis565.high x
  rcases R6Axis565.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis565.b,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis565.b,r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis565.z0 : 1/2 ≤ x.z := by
  have hq := R6Axis565.q1 x
  have hr := R6Axis565.r1 x
  have hd := R6Axis565.d1 x
  have hn := R6Axis565.nr x
  have hq' := R6Axis565.q0 x
  have hr' := R6Axis565.r0 x
  have hd' := R6Axis565.d0 x
  have hs := R6Axis565.high x
  rcases R6Axis565.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis565.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis565.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis565.v0 : 1/2 ≤ x.v - x.d - x.a := by
  have hq := R6Axis565.q1 x
  have hr := R6Axis565.r1 x
  have hd := R6Axis565.d1 x
  have hn := R6Axis565.nr x
  have hq' := R6Axis565.q0 x
  have hr' := R6Axis565.r0 x
  have hd' := R6Axis565.d0 x
  have hs := R6Axis565.high x
  rcases R6Axis565.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis565.v,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis565.v,r6ι,r6η] at *
    linarith [hn.1,hn.2]

end
end Goldbach.Dyadic2k.HighModulus
end


/- R6LogFit from Part019. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
structure R6Fit565 (H M N Q D R : ℕ) (s : Bool) (x : R6Axis565) : Prop where
  n : (H:ℝ)^x.n = N
  q : (H:ℝ)^x.q = Q
  d : (H:ℝ)^x.d = D
  r : (H:ℝ)^x.r = R
  w : (H:ℝ)^x.w = r5WSize s R
  t : (H:ℝ)^x.t = r5WSize (!s) R
  e : (H:ℝ)^x.a ≤ r4ZeroE H N
  e' : R6Up H (r4ZeroE H N) (x.a+r6ι)
  ml : (H:ℝ)^(1-x.n-r6ι) ≤ M
  mu : R6Up H M (1-x.n)

variable {H M N P Q D R : ℕ} {s : Bool} {x : R6Axis565} {A₀ A : ℕ → ℝ}
  [hh : R6Large H]
include hh in
theorem r6_fit565 (hp : R4Physical H P M N A₀ A) (hs : R4Scale565 H (r4X H N) Q D R)
    (hl : 4*(Real.log H)^P ≤ (H:ℝ)^r6ι) :
    ∃ x : R6Axis565, R6Fit565 H M N Q D R (r5DispShort H N) x := by
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hN := r6_log_eq (H := H) hn
  have hQ := r6_log_eq (H := H) hs.qpos
  have hD := r6_log_eq (H := H) hs.dpos
  have hR := r6_log_eq (H := H) hs.rpos
  have hq := r6_exp_le (hQ.le.trans hs.qmax)
  have hd := r6_exp_le (hD.le.trans hs.dmax)
  have hr := r6_exp_le (hR.le.trans hs.rmax)
  have ht := (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).times
    (r6_up hs.qpos)).times (r6_up hs.dpos)).times (r6_up hs.rpos)
  have hhigh := r6_exp_le (hs.lower.le.trans ht.le)
  have hm : (H:ℝ)^(1-r6Log H N-r6ι) ≤ M := by
    rw [Real.rpow_sub r6_pos,Real.rpow_sub r6_pos,Real.rpow_one,hN]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos r6_pos _)).mpr
    apply (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr
    exact hp.lower.trans (by
      rw [show 4*(M:ℝ)*N*(Real.log H)^P = M*(4*(Real.log H)^P)*N by ring]
      gcongr)
  have hm' : R6Up H M (1-r6Log H N) := by
    refine ⟨by positivity,?_⟩
    rw [Real.rpow_sub r6_pos,Real.rpow_one,hN,le_div_iff₀ (by positivity : 0 < (N:ℝ))]
    exact_mod_cast hp.upper
  by_cases ht' : Real.log N / Real.log H < 4399/10000
  · let y : R6Axis565 := ⟨r6Log H N,r6Log H Q,r6Log H D,r6Log H R,r6Log H R,0,0,11*r6η,
      hp.exponent,r6_log_nn hs.qpos,r6_log_nn hs.dpos,r6_log_nn hs.rpos,hq,hd,hr,hhigh,
      Or.inl ⟨ht',rfl,rfl,rfl,rfl⟩⟩
    refine ⟨y,hN,hQ,hD,hR,?_,?_,?_,?_,hm,hm'⟩
    · simpa [r5DispShort,ht',r5WSize,y] using hR
    · simp [r5DispShort,ht',r5WSize,y]
    · simp [r4ZeroE,ht',y]
    · simp only [r4ZeroE,ht',↓reduceIte,y,Nat.cast_one,zero_add]
      exact r6_cst zero_le_one (by norm_num)
  · let y : R6Axis565 := ⟨r6Log H N,r6Log H Q,r6Log H D,r6Log H R,0,r6Log H R,4*r6η,0,
      hp.exponent,r6_log_nn hs.qpos,r6_log_nn hs.dpos,r6_log_nn hs.rpos,hq,hd,hr,hhigh,
      Or.inr ⟨le_of_not_gt ht',rfl,rfl,rfl,rfl⟩⟩
    refine ⟨y,hN,hQ,hD,hR,?_,?_,?_,?_,hm,hm'⟩
    · simp [r5DispShort,ht',r5WSize,y]
    · simpa [r5DispShort,ht',r5WSize,y] using hR
    · simp only [r4ZeroE,r4E,ht',↓reduceIte,y,r6η]
      rw [show (4:ℝ)*(1/1000000) = 4/1000000 by norm_num]
      exact Nat.le_ceil _
    · simp only [r4ZeroE,r4E,ht',↓reduceIte,y,r6η]
      rw [show (4:ℝ)*(1/1000000) = 4/1000000 by norm_num]
      exact ((r6_exact H (4/1000000)).plus (r6_unit H) le_rfl (by norm_num)).of_le
        (by positivity) (Nat.ceil_lt_add_one (by positivity)).le

end
end Goldbach.Dyadic2k.HighModulus
end


/- R6LogLengths from Part019. -/

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {H M N Q D R e C : ℕ} {s : Bool} {x : R6Axis565}
  [hh : R6Large H]
theorem r6_fit_e565 (h : R6Fit565 H M N Q D R s x) (he : e ∈ r4Aux H N) :
    (H:ℝ)^x.a ≤ e ∧ R6Up H e (x.a+2*r6ι) := by
  have ha := r4_zero_aux_mem he
  refine ⟨h.e.trans (Nat.cast_le.mpr ha.1),?_⟩
  have ht := (r6_cst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times h.e'
  exact (ht.of_le (Nat.cast_nonneg e) (by exact_mod_cast ha.2)).raise (by linarith)

theorem r6_fit_F565 (h : R6Fit565 H M N Q D R s x) (hg : R6DispRanges565 H M N Q D R ((H:ℝ)^r6η)) :
    R6Up H (r6DispF N Q D (r4ZeroE H N)) x.f := by
  have hc := (r6_cst (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).times (r6_from_eq h.n)
  have hv := hc.over (r6_lower_mul (r6_lower_mul h.q.le h.d.le) h.e)
  exact (hv.of_le (by positivity) hg.f_upper).raise (by unfold R6Axis565.f r6ι;linarith)

theorem r6_fit_B565 (h : R6Fit565 H M N Q D R s x) :
    R6Up H (r6DispB M Q D R ((H:ℝ)^r6η)) x.b := by
  have hc := (r6_cst (by norm_num : (0:ℝ) ≤ 32) (by norm_num)).times (r6_from_eq h.q)
  have hv := (r6_exact H r6η).times
    ((((hc.times (r6_from_eq h.d)).times (r6_from_eq h.r)).times (r6_from_eq h.r)).over h.ml)
  have h' := hv.plus (r6_unit H) (c := x.b-r6ι)
    (by unfold R6Axis565.b; linarith [x.u0,show 0 < r6ι by unfold r6ι; norm_num])
    (by linarith [x.b0])
  exact (h'.of_le (Nat.cast_nonneg _) (Nat.ceil_lt_add_one hv.nn).le).raise (by linarith)

end
end Goldbach.Dyadic2k.HighModulus
end


/- R6CostPhys from Part019. -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {H M N Q D R F B K T e C k J : ℕ} {s : Bool} {x : R6Axis565}
  [hh : R6Large H]
variable {Z : ℝ} {d : ℕ}
theorem r6_disp_uv565 (hl : R6Slow H k J) (h : R6Fit565 H M N Q D R s x) :
    R6Up H ((r5DispU H N)^2*(r5DispV J D R)^2) (24*r6ι) := by
  have hn := hl.tau (2*N) (by push_cast; exact (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r6_from_eq h.n)).raise (by unfold r6ι; linarith [x.nr.2]))
  have hd := hl.tauJ (2*D) (by push_cast; exact (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r6_from_eq h.d)).raise (by have := x.d1;unfold r6η at this;unfold r6ι;linarith))
  have hr := hl.tauJ (2*R) (by push_cast; exact (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r6_from_eq h.r)).raise (by unfold r6ι;linarith [x.r2]))
  have hu := (r6_unit H).plus ((hl.log.times hn).power 4)
    (by norm_num;linarith [r6_ιpos]) le_rfl
  have hv := (r6_unit H).plus (hd.times hr) (by linarith [r6_ιpos]) le_rfl
  exact ((hu.power 2).times (hv.power 2)).raise (by norm_num;linarith)

theorem r6_cost_cs565 (hl : R6Slow H k J) (h : R6Fit565 H M N Q D R s x)
    (hf : R6Up H F x.f) (hd : d ∈ r4Ds H D) (hz : R6Up H Z (x.z-1591*r6ι)) :
    R6Up H (r5CSCost (4*N*r5WSize s R) d M ((R:ℝ)*r5WSize (!s) R) ((Q:ℝ)*r5WSize s R)
      ((H:ℝ)/((M:ℝ)*N)) Z (Icc 1 F) (r4Band Q) (Ioc N (2*N)) (r5W s H R))
      (x.v-x.d-x.a-780*r6ι) := by
  have hN := r6_from_eq h.n
  have hW := r6_from_eq h.w
  have hτ := hl.tau (4*N*r5WSize s R)
    (by push_cast;exact ((((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num))).times hN).times hW).raise (by unfold r6ι;linarith [x.nr.2,x.wt,x.t0,x.r2]))
  have h₁ := hf.of_le (Nat.cast_nonneg (Icc 1 F).card)
    (Nat.cast_le.mpr (by rw [Nat.card_Icc];omega))
  have h₂ := (r6_from_eq h.q).of_le (Nat.cast_nonneg (r4Band Q).card)
    (Nat.cast_le.mpr (r6_band_card Q))
  have h₃ := hN.of_le (Nat.cast_nonneg (Ioc N (2*N)).card)
    (Nat.cast_le.mpr (by rw [Nat.card_Ioc];omega))
  have h₄ := hW.of_le (Nat.cast_nonneg (r5W s H R).card)
    (Nat.cast_le.mpr (r6_slot_card s H R))
  have h₅ := ((((h₁.times h₂).times h₃).times h₄).times (hτ.times hz)).root
  have hD : (H:ℝ)^x.d ≤ d :=
    h.d.le.trans (Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).1)
  have h₆ := h.mu.over (r6_lower_mul hD (r6_lower_mul h.r.le h.t.le))
  have hH : R6Up H H 1 := ⟨by positivity,by simp⟩
  have hY := (hH.over (r6_lower_mul h.ml h.n.le)).raise (b := r6ι) (by linarith)
  have h₇ := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 5) (by norm_num)).plus
    (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times hY) (by linarith [r6_ιpos]) le_rfl
  have h₈ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (h₇.over (r6_lower_mul h.q.le h.w.le))
  exact ((h₆.times h₈).times h₅).raise (by
    unfold R6Axis565.v R6Axis565.f R6Axis565.z
    linarith only [x.wt,r6_ιpos])

theorem r6_cost_phys565 (hl : R6Slow H k J) (h : R6Fit565 H M N Q D R s x)
    (hf : R6Up H F x.f) (hd : d ∈ r4Ds H D) (hz : R6Up H Z (x.z-1591*r6ι)) :
    R6Up H (2*r6PhysCost s H M N Q R d F (r5DispU H N) (r5DispV J D R)
      (1/(H:ℝ)^2) Z) (x.v-x.d-x.a-750*r6ι) := by
  have h₁ := r6_cost_cs565 hl h hf hd hz
  have h₂ : R6Up H (1/(H:ℝ)^2) (0-2) :=
    (r6_unit H).over (by norm_num : (H:ℝ)^(2:ℝ) ≤ (H:ℝ)^2)
  have h₃ := h₁.plus h₂ le_rfl (by unfold r6ι;linarith [x.v0])
  exact (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times ((r6_disp_uv565 hl h).times h₃)).raise (by linarith only [r6_ιpos])

end
end Goldbach.Dyadic2k.HighModulus
end


/- R6CostTotal from Part019. -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {H M N Q D R F B K T e C k J : ℕ} {s : Bool} {x : R6Axis565}
  [hh : R6Large H]
variable {P a : ℕ} {A₀ A : ℕ → ℝ}
theorem r6_cost_pay565 (h : R6Fit565 H M N Q D R s x)
    (ha : (Real.log H)^a ≤ (H:ℝ)^r6ι) : (H:ℝ)^(x.v-740*r6ι) ≤ r4V0 H M N Q D a := by
  have hQ := r6_from_eq h.q
  have hD := r6_from_eq h.d
  have hL : R6Up H ((Real.log H)^a) r6ι := ⟨pow_nonneg (Real.log_pos hh.large).le _,ha⟩
  have hv := (r6_exact H (x.v-740*r6ι)).times ((hQ.times hD).times hL)
  have hN := r6_lower_mul h.n.le h.n.le
  have hQ' := (Real.rpow_pos_of_pos r6_pos _).trans_eq h.q
  have hD' := (Real.rpow_pos_of_pos r6_pos _).trans_eq h.d
  have hL' := Real.log_pos hh.large
  unfold r4V0
  apply (le_div_iff₀ (by positivity : 0 < (Q:ℝ)*D*(Real.log H)^a)).mpr
  rw [sq]
  exact hv.le.trans ((r6_mono (by unfold R6Axis565.v;linarith only [r6_ιpos])).trans
    (r6_lower_mul h.ml hN))

end
end Goldbach.Dyadic2k.HighModulus
end

end

section

/-!
Physical dispersion cost at the enlarged modulus level.
The right box may have arbitrary dyadic coordinates W and T.
The cutoff and phase costs are unchanged.
-/

noncomputable section
namespace WangS1.Pay565
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

def z (x : R6Axis565) (w : ℝ) := 2*x.n+4*x.r-x.d-x.a-w

structure Box (x : R6Axis565) (w t : ℝ) : Prop where
  w0 : 0 ≤ w
  t0 : 0 ≤ t
  lo : x.r ≤ r6ι+w+t
  hi : w+t ≤ r6ι+x.r

variable {x : R6Axis565} {w t : ℝ}

variable {H M N Q D R F B k J e L W T : ℕ} {s : Bool} [hh : R6Large H]

theorem make_box (h : R6Fit565 H M N Q D R s x) (hw : 0 < W) (ht : 0 < T)
    (hlo : R ≤ 4*W*T) (hhi : W*T ≤ 2*R) : Box x (r6Log H W) (r6Log H T) := by
  have h₀ : (0:ℝ) < Real.log H := Real.log_pos hh.large
  refine ⟨div_nonneg (Real.log_natCast_nonneg W) h₀.le,
    div_nonneg (Real.log_natCast_nonneg T) h₀.le,?_,?_⟩
  · apply r6_exp_le (H := H)
    refine h.r.le.trans ((Nat.cast_le.mpr hlo).trans ?_)
    push_cast
    exact (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).times
      (r6_up hw)).times (r6_up ht)).le
  · apply r6_exp_le (H := H)
    rw [Real.rpow_add r6_pos,r6_log_eq hw,r6_log_eq ht,← Nat.cast_mul]
    refine (Nat.cast_le.mpr hhi).trans ?_
    push_cast
    exact ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times
      (r6_from_eq h.r)).le

theorem n_eq_log (h : R6Fit565 H M N Q D R s x) : x.n = r6Log H N := by
  have hn : 0 < N := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.n)
  apply le_antisymm
  · exact r6_exp_le (h.n.trans (r6_log_eq hn).symm).le
  · exact r6_exp_le ((r6_log_eq hn).trans h.n.symm).le


end WangS1.Pay565
end

section

/-! Conversion of a mixed square bound to physical costs. Adapted from
logtrusoul's Dyadic2kLitHighModulusGhClosure Part019 (Apache-2.0,
ff8607e35d06ec684a7780f05b7d294d93a72f90) allowing arbitrary W and T. -/
noncomputable section
namespace WangS1.Pay565
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

variable {H M N Q D R F B k J e L W T j d : ℕ} {s : Bool} {x : R6Axis565} [hh : R6Large H]
  {Z : ℝ}

omit hh in
theorem count_poly (hH : 64 ≤ H) (hq : Q ≤ H) (hR : R ≤ H) (hN : N ≤ H)
    (hF : F ≤ H) (hW : W ≤ H) (hT : T ≤ H) :
    (Icc 1 F).card * (r4Band Q).card * (Ioc N (2*N)).card * (Icc W (2*W)).card *
      (Icc R (2*R) ×ˢ Icc T (2*T)).card ≤ H^12 := by
  have hb : 2*H+1 ≤ H^2 := by nlinarith
  have hp : (Icc R (2*R) ×ˢ Icc T (2*T)).card ≤ H^2*H^2 := by
    rw [card_product]
    apply Nat.mul_le_mul <;> rw [Nat.card_Icc] <;> omega
  have hw : (Icc W (2*W)).card ≤ H^2 := by rw [Nat.card_Icc]; omega
  have hj := (r6_band_card Q).trans hq
  have hi : (Icc 1 F).card ≤ H := by rw [Nat.card_Icc]; omega
  have hn : (Ioc N (2*N)).card ≤ H := by rw [Nat.card_Ioc]; omega
  calc
    _ ≤ H*H*H*H^2*(H^2*H^2) := by gcongr
    _ = H^9 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)

omit hh in
theorem tail (h : R6Rapid H j (r6BoxU H) (1/(H:ℝ)^2)) (hH : 64 ≤ H) (hm : 0 < M)
    (hq : Q ≤ H) (hd : D ≤ H) (hR : R ≤ H) (hN : N ≤ H) (hF : F ≤ H)
    (hW : W ≤ H) (hT : T ≤ H) :
    r5TruncCost r5DispersionSchwartzTest j (r5LengthCap M Q D R) (r6BoxU H)
      (Icc 1 F) (r4Band Q) (Ioc N (2*N)) (Icc W (2*W))
      (Icc R (2*R) ×ˢ Icc T (2*T)) ≤ 1/(H:ℝ)^2 := by
  have hw := count_poly hH hq hR hN hF hW hT
  have hu : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  unfold r5TruncCost
  rw [← mul_assoc]
  exact h _ _ _ (by positivity) (by exact_mod_cast hw)
    zero_le_one (one_le_pow₀ hu) (by unfold r5LengthCap; positivity)
    (r6_first_length hH hm hq hd hR)

set_option maxHeartbeats 1000000 in
theorem cs (hw : 0 < W) (ht : 0 < T) (hlo : R ≤ 4*W*T) (hhi : W*T ≤ 2*R)
    (hl : R6Slow H k J) (h : R6Fit565 H M N Q D R s x)
    (hf : R6Up H F x.f) (hd : d ∈ r4Ds H D) (hz : R6Up H Z (z x (r6Log H W)-1591*r6ι)) :
    R6Up H (r5CSCost (4*N*W) d M ((R:ℝ)*T) ((Q:ℝ)*W)
      ((H:ℝ)/((M:ℝ)*N)) Z (Icc 1 F) (r4Band Q) (Ioc N (2*N)) (Icc W (2*W)))
      (x.v-x.d-x.a-785*r6ι) := by
  have hN := r6_from_eq h.n
  have hW := r6_up (H := H) hw
  have hb := make_box h hw ht hlo hhi
  have hτ := hl.tau (4*N*W)
    (by push_cast;exact ((((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num))).times hN).times hW).raise (by have hg := hb.hi; unfold r6ι at hg ⊢; linarith [x.nr.2,hb.t0,x.r2]))
  have h₁ := hf.of_le (Nat.cast_nonneg (Icc 1 F).card)
    (Nat.cast_le.mpr (by rw [Nat.card_Icc];omega))
  have h₂ := (r6_from_eq h.q).of_le (Nat.cast_nonneg (r4Band Q).card)
    (Nat.cast_le.mpr (r6_band_card Q))
  have h₃ := hN.of_le (Nat.cast_nonneg (Ioc N (2*N)).card)
    (Nat.cast_le.mpr (by rw [Nat.card_Ioc];omega))
  have h₄ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times hW).of_le (Nat.cast_nonneg (Icc W (2*W)).card)
    (by exact_mod_cast (show (Icc W (2*W)).card ≤ 2*W by rw [Nat.card_Icc];omega))
  have h₅ := ((((h₁.times h₂).times h₃).times h₄).times (hτ.times hz)).root
  have hD : (H:ℝ)^x.d ≤ d :=
    h.d.le.trans (Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).1)
  have h₆ := h.mu.over (r6_lower_mul hD (r6_lower_mul h.r.le (r6_log_eq ht).le))
  have hH : R6Up H H 1 := ⟨by positivity,by simp⟩
  have hY := (hH.over (r6_lower_mul h.ml h.n.le)).raise (b := r6ι) (by linarith)
  have h₇ := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 5) (by norm_num)).plus
    (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times hY) (by linarith [r6_ιpos]) le_rfl
  have h₈ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (h₇.over (r6_lower_mul h.q.le (r6_log_eq hw).le))
  exact ((h₆.times h₈).times h₅).raise (by
    unfold R6Axis565.v R6Axis565.f z
    linarith only [hb.lo,r6_ιpos])

set_option maxHeartbeats 1200000 in
theorem physical (hl : R6Slow H k J) (h : R6Fit565 H M N Q D R s x)
    (hw : 0 < W) (ht : 0 < T) (hlo : R ≤ 4*W*T) (hhi : W*T ≤ 2*R)
    (hf : R6Up H F x.f) (hd : d ∈ r4Ds H D) (hz : R6Up H Z (z x (r6Log H W)-1591*r6ι))
    (htr : r5TruncCost r5DispersionSchwartzTest j (r5LengthCap M Q D R) (r6BoxU H)
      (Icc 1 F) (r4Band Q) (Ioc N (2*N)) (Icc W (2*W))
      (Icc R (2*R) ×ˢ Icc T (2*T)) ≤ 1/(H:ℝ)^2) :
    2*Phase.physCost H M N Q D R W T d F j (r5DispU H N) (r5DispV J D R)
      (r6BoxU H) Z ≤ (H:ℝ)^(x.v-x.d-x.a-750*r6ι) := by
  have h₁ := cs hw ht hlo hhi hl h hf hd hz
  have h₂ : R6Up H (1/(H:ℝ)^2) (0-2) :=
    (r6_unit H).over (by norm_num : (H:ℝ)^(2:ℝ) ≤ (H:ℝ)^2)
  have h₃ := h₁.plus h₂ le_rfl (by unfold r6ι;linarith [x.v0])
  have hd' := hl.tauJ (2*D) (by push_cast; exact (((r6_cst (H := H)
    (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r6_from_eq h.d)).raise (by have := x.d1;unfold r6η at this;unfold r6ι;linarith))
  have hr' := hl.tauJ (2*R) (by push_cast; exact (((r6_cst (H := H)
    (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r6_from_eq h.r)).raise (by unfold r6ι;linarith [x.r2]))
  have hv := (r6_unit H).plus (hd'.times hr') (by linarith [r6_ιpos]) le_rfl
  have huv := (r6_disp_uv565 hl h).times hv
  change R6Up H ((r5DispU H N)^2*(r5DispV J D R)^2*r5DispV J D R) _ at huv
  rw [mul_assoc,← pow_succ] at huv
  have h₂' := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h₀ := h₂'.times (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 60) (by norm_num))
  rw [show (2:ℝ)*60 = 120 by norm_num] at h₀
  have h₄ := h₂'.times ((h₀.times hl.log).times (huv.times h₃))
  refine le_trans ?_ ((h₄.raise (b := x.v-x.d-x.a-750*r6ι) (by linarith only [r6_ιpos])).le)
  unfold Phase.physCost
  have hlog := Real.log_natCast_nonneg H
  have hv' : 0 < r5DispV J D R := by unfold r5DispV; positivity
  gcongr

end WangS1.Pay565

end
end

section

/-! Aggregation over the two auxiliary divisors. Based on the corresponding
sum in FIGold.MomentPayAxis (1ae6af01, Apache-2.0). -/
noncomputable section
namespace WangS1.Pay565
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

variable {H M N Q D R F B k J e L : ℕ} {s : Bool} {x : R6Axis565} [hh : R6Large H]

theorem mixed_sum {P a j W T : ℕ} {A A₀ : ℕ → ℝ}
    (hp : R4Physical H P M N A₀ A) (hs : R4Scale565 H (r4X H N) Q D R)
    (hH : 64 ≤ H) (hg : R6DispRanges565 H M N Q D R (r6BoxU H))
    (h : R6Fit565 H M N Q D R (r5DispShort H N) x) (hl : R6Slow H k J)
    (ht : R6Rapid H j (r6BoxU H) (1/(H:ℝ)^2))
    (ha : (Real.log H)^a ≤ (H:ℝ)^r6ι)
    (hw : 0 < W) (ht' : 0 < T) (hlo : R ≤ 4*W*T) (hhi : W*T ≤ 2*R)
    (S : Finset ℕ) (hS : S ⊆ r4Ds H D)
    (Z : ℕ → ℝ) (hz : ∀ e ∈ r4Aux H N, R6Up H (Z e) (z x (r6Log H W)-1591*r6ι)) :
    let F := r6DispF N Q D (r4ZeroE H N)
    (∑ d ∈ S, ∑ e ∈ r4Aux H N, 2 *
      Phase.physCost H M N Q D R W T d F j
        (r5DispU H N) (r5DispV J D R) (r6BoxU H) (Z e)) ≤ r4V0 H M N Q D a := by
  intro F
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hm := hn.trans_le hp.order
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N hm).trans hp.upper
  have hR : R ≤ H := (Nat.le_mul_of_pos_left R (by decide : 0 < 2)).trans hg.rmax
  have he' := r4_zero_e_pos (by omega : 0 < H) N
  have hqd : Q*D ≤ H := ((Nat.le_mul_of_pos_right _ he').trans hg.qde).trans hN
  have hq := (Nat.le_mul_of_pos_right _ hs.dpos).trans hqd
  have hd := (Nat.le_mul_of_pos_left _ hs.qpos).trans hqd
  have hf := r6_fit_F565 h hg
  have hF : F ≤ H := Nat.cast_le.mp (by simpa only [Real.rpow_one] using (hf.raise x.f2).le)
  have hD := (r6_from_eq h.d).of_le (Nat.cast_nonneg (α := ℝ) S.card)
    (Nat.cast_le.mpr ((card_le_card hS).trans ((card_filter_le _ _).trans (r6_band_card D))))
  have hE := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times h.e').of_le
    (Nat.cast_nonneg (α := ℝ) (r4Aux H N).card) (by exact_mod_cast r5_bad_aux_card H N)
  have hW := ((Nat.le_mul_of_pos_right W ht').trans hhi).trans hg.rmax
  have hT := ((Nat.le_mul_of_pos_left T hw).trans hhi).trans hg.rmax
  have htr := tail ht hH hm hq hd hR hN hF hW hT
  have hv : 0 ≤ r5DispV J D R := by unfold r5DispV; positivity
  have hδ : 0 < r6BoxU H := Real.rpow_pos_of_pos r6_pos _
  have hsum := r6_sum_up hD fun d hd' => r6_sum_up hE fun e he =>
    (show R6Up H _ (x.v-x.d-x.a-750*r6ι) from
      ⟨mul_nonneg (by norm_num) (Phase.cost_nn hv hδ _),
        physical hl h hw ht' hlo hhi hf (hS hd') (hz e he) htr⟩)
  exact (hsum.raise (b := x.v-740*r6ι)
    (by linarith only [r6_ιpos])).le.trans (r6_cost_pay565 h ha)

end WangS1.Pay565

end
end

end

section

/-!
An L¹ bound for the suprema of the collected coefficients over each
dispersion row. The reconstruction and spacing inequalities come from
Dyadic2kLitHighModulusGhClosure.Part013. We collect the spacing weights
over four modulus coordinates before summing over the rows.
-/

noncomputable section
namespace WangS1
open Finset Goldbach.Dyadic2k.HighModulus

def peakCost (B F R D K : ℕ) : ℝ :=
  (r3Tau (r3Height B F R D K) : ℝ)^4 *
    ((2 * (R : ℝ))^2 * (2 * (D : ℝ))^2 + (2 * B / ((R : ℝ) * D)) *
      ((2 * (R : ℝ))^2 * (1 + Real.log ((2 * R : ℕ) : ℝ))) *
      ((2 * (D : ℝ))^2 * (1 + Real.log ((2 * D : ℕ) : ℝ))))

namespace Peak

def pairs (M : ℕ) := Icc 1 (2*M) ×ˢ Icc 1 (2*M)
def row (q : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ := (q.1.1 * q.1.2, q.2.1.lcm q.2.2)
def mass (B R D : ℕ) (q : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  1 + 2 * (B:ℝ) / ((R:ℝ) * D) * (q.1.1.gcd q.1.2 : ℝ) * (q.2.1.gcd q.2.2 : ℝ)

def rowSum (B R D : ℕ) (p : ℕ × ℕ) : ℝ :=
  ∑ q ∈ (pairs R ×ˢ pairs D).filter (fun q => row q = p), mass B R D q

theorem nonneg (B R D : ℕ) (p : ℕ × ℕ) : 0 ≤ rowSum B R D p :=
  sum_nonneg fun _ _ => by unfold mass; positivity

theorem total (B R D : ℕ) (V : Finset (ℕ × ℕ)) :
    ∑ p ∈ V, rowSum B R D p ≤
      (2 * (R : ℝ))^2 * (2 * (D : ℝ))^2 + (2 * B / ((R : ℝ) * D)) *
        ((2 * (R : ℝ))^2 * (1 + Real.log ((2 * R : ℕ) : ℝ))) *
        ((2 * (D : ℝ))^2 * (1 + Real.log ((2 * D : ℕ) : ℝ))) := by
  let T := pairs R ×ˢ pairs D
  let g (p : ℕ × ℕ) := (p.1.gcd p.2 : ℝ)
  have hsum (M : ℕ) : ∑ p ∈ pairs M, g p ≤
      (2 * (M : ℝ))^2 * (1 + Real.log ((2 * M : ℕ) : ℝ)) := by
    rw [pairs, sum_product]
    simpa only [g, Nat.cast_mul, Nat.cast_ofNat] using sum_gcd_Icc_le_log (2 * M)
  have hpos (M : ℕ) : 0 ≤ ∑ p ∈ pairs M, g p := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hto : ∀ q ∈ T, row q ∈ V ∪ T.image row :=
    fun _ hq => mem_union_right _ (mem_image_of_mem row hq)
  calc
    _ ≤ ∑ p ∈ V ∪ T.image row, rowSum B R D p :=
      sum_le_sum_of_subset_of_nonneg (subset_union_left) (fun p _ _ => nonneg B R D p)
    _ = ∑ q ∈ T, mass B R D q := sum_fiberwise_of_maps_to hto _
    _ = (2 * (R : ℝ))^2 * (2 * (D : ℝ))^2 +
        (2 * B / ((R : ℝ) * D)) * (∑ a ∈ pairs R, g a) * (∑ b ∈ pairs D, g b) := by
      rw [show T = pairs R ×ˢ pairs D by rfl, sum_product]
      change (∑ a ∈ pairs R, ∑ b ∈ pairs D, (1 + 2 * (B:ℝ) / ((R:ℝ)*D) * g a * g b)) = _
      simp_rw [sum_add_distrib]
      congr 1
      · simp only [sum_const, nsmul_eq_mul, mul_one, pairs, card_product, Nat.card_Icc,
          Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
        ring
      · simp_rw [← mul_sum]
        rw [← sum_mul, ← mul_sum]
    _ ≤ _ := by
      have h0 := (hpos R).trans (hsum R)
      exact add_le_add le_rfl (mul_le_mul
        (mul_le_mul_of_nonneg_left (hsum R) (by positivity)) (hsum D) (hpos D)
        (mul_nonneg (by positivity) h0))

theorem inner {B R D : ℕ} {A : Finset ℕ} {P : Finset (ℕ × ℕ)} {s : ℤ}
    {ξ : ℤ → ℕ × ℕ → ℂ} (hR : 0 < R) (hD : 0 < D)
    (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D))
    (hX : ∀ r ∈ P, ∀ r' ∈ P, (r.1 * r'.1).Coprime (r.2 * r'.2))
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1)
    (i : DispersionIndex) (hi : i ∈ dispersionIndices (r3PhysicalModulusRows A P) B s) :
    ‖∑ p ∈ dispersionFrequencyPairs B (i.r₁ * i.r₂) (i.r₁' * i.r₂')
      (s * (i.r₂.gcd i.r₂' : ℤ) * i.k), r3Weight ξ i p‖ ≤ rowSum B R D (i.output 1).2 := by
  obtain ⟨_, h₁, h₂, _⟩ := r3_index hi
  have ha : i.r₁ ∈ Icc R (2*R) ∧ i.r₂ ∈ Icc D (2*D) := hP _ h₁
  have hb : i.r₁' ∈ Icc R (2*R) ∧ i.r₂' ∈ Icc D (2*D) := hP _ h₂
  have hc : (i.r₁*i.r₁').Coprime (i.r₂*i.r₂') := hX _ h₁ _ h₂
  have hm {X x : ℕ} (hx : 0 < X) (ha : x ∈ Icc X (2*X)) : x ∈ Icc 1 (2*X) :=
    mem_Icc.mpr ⟨hx.trans_le (mem_Icc.mp ha).1, (mem_Icc.mp ha).2⟩
  let q := ((i.r₁,i.r₁'),(i.r₂,i.r₂'))
  have hq : q ∈ (pairs R ×ˢ pairs D).filter (fun q => row q = (i.output 1).2) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hm hR ha.1,hm hR hb.1⟩,
      mem_product.mpr ⟨hm hD ha.2,hm hD hb.2⟩⟩, rfl⟩
  let u := i.r₁ * i.r₂
  let v := i.r₁' * i.r₂'
  let k := s * (i.r₂.gcd i.r₂' : ℤ) * i.k
  have hu : R * D ≤ u := Nat.mul_le_mul (mem_Icc.mp ha.1).1 (mem_Icc.mp ha.2).1
  have h₀ : 0 < u := (Nat.mul_pos hR hD).trans_le hu
  calc
    _ ≤ ∑ _ ∈ dispersionFrequencyPairs B u v k, (1:ℝ) :=
      (norm_sum_le _ _).trans (sum_le_sum (r3_norm_weight hξ i hi))
    _ = ((dispersionFrequencyPairs B u v k).card : ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one]
    _ ≤ ((2 * B / (u / u.gcd v) + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (dispersionFrequencyPairs_card_le B h₀ k)
    _ ≤ 1 + 2 * B / ((R:ℝ) * D) * (u.gcd v : ℝ) :=
      dispersionSpacing_le B (by positivity) (by exact_mod_cast hu)
    _ = mass B R D q := by
      dsimp only [mass,q,u,v]
      rw [dispersion_gcd_product_of_coprime hc, Nat.cast_mul, mul_assoc]
    _ ≤ rowSum B R D (i.output 1).2 :=
      single_le_sum (f := mass B R D) (fun _ _ => by unfold mass; positivity) hq

end Peak

theorem peak {F R D K : ℕ} (hR : 0 < R) (hD : 0 < D) (hK : R ≤ K * D)
    (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ)) {s : ℤ} (_hs : s ≠ 0)
    (hF : A ⊆ Icc 1 F) (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D))
    (hX : ∀ r ∈ P, ∀ r' ∈ P, (r.1 * r'.1).Coprime (r.2 * r'.2))
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1) :
    ∃ peak : ℕ × ℕ → ℝ,
      (∀ p ∈ r3Rows (r3J B A P s), 0 ≤ peak p) ∧
      (∀ p ∈ r3Rows (r3J B A P s), ∀ n ∈ r3Heights (r3J B A P s) p,
        ‖r3DispRight (r3β B A P s ξ) p n‖ ≤ peak p) ∧
      (∑ p ∈ r3Rows (r3J B A P s), peak p) ≤ peakCost B F R D K := by
  let X := r3Height B F R D K
  let S := dispersionIndices (r3PhysicalModulusRows A P) B s
  let β := r3β B A P s ξ
  let C : ℝ := (r3Tau X : ℝ)^4
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨fun p => C * Peak.rowSum B R D p, fun p _ => mul_nonneg hC (Peak.nonneg B R D p), ?_, ?_⟩
  · intro p _ n hn
    obtain ⟨j,hslot,rfl⟩ := mem_image.mp hn
    obtain ⟨hj,rfl⟩ := mem_filter.mp hslot
    rw [r3DispRight,norm_star]
    change ‖β j‖ ≤ C * Peak.rowSum B R D j.2
    let V := S.filter (fun i => i.output 1 = j)
    obtain ⟨h₁, h₂, hρ, hσ, _⟩ := r3_support hR hD hK B A P s hF hP hX j hj
    obtain ⟨hρ₀, hρ₁⟩ := mem_Icc.mp hρ
    obtain ⟨hσ₀, hσ₁⟩ := mem_Icc.mp hσ
    have hy := h₂.trans (Nat.mul_le_mul_left _ hσ₁)
    have hty := r3Tau_bound (X := X) h₁ (by unfold X r3Height; omega)
    have htρ := r3Tau_bound (X := X) ((pow_pos hR 2).trans_le hρ₀) (by unfold X r3Height; omega)
    have htσ := r3Tau_bound (X := X) (hD.trans_le hσ₀) (by unfold X r3Height; omega)
    have hv : V.card ≤ (r3Tau X)^4 := by
      refine (dispersionReconstruction_card_le V (by decide : 0 < 1) j.1 j.2.1 j.2.2 ?_ ?_
        h₁.ne' ((pow_pos hR 2).trans_le hρ₀).ne' (hD.trans_le hσ₀).ne').trans ?_
      · intro i hi
        obtain ⟨hf,hp,_⟩ := r3_index (mem_filter.mp hi).1
        exact ⟨(mem_Icc.mp (hF hf)).1,hR.trans_le (mem_Icc.mp (hP _ hp).1).1⟩
      · intro i hi
        exact (mem_filter.mp hi).2
      · exact (Nat.mul_le_mul hty (Nat.mul_le_mul htρ (Nat.mul_le_mul htσ htσ))).trans_eq (by ring)
    calc
      _ ≤ ∑ _ ∈ V, Peak.rowSum B R D j.2 := by
        unfold β r3β dispersionCollectedCoefficient
        refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro i hi
        have h := Peak.inner hR hD hP hX hξ i (mem_filter.mp hi).1
        rw [(mem_filter.mp hi).2] at h
        exact h
      _ = (V.card : ℝ) * Peak.rowSum B R D j.2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold C; exact_mod_cast hv) (Peak.nonneg B R D _)
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (Peak.total B R D _) hC

end WangS1
end

end

section

/-!
Exponent bookkeeping for the row suprema and the square sum.
We use the slow factors of Part019 and the spacing assumption on B.
-/

noncomputable section
namespace WangS1
open Goldbach.Dyadic2k.HighModulus

private theorem peak_log {H k J X : ℕ} [R6Large H] (hl : R6Slow H k J) (hX : 0 < X)
    (hx : R6Up H X 2) : R6Up H (1+Real.log X) (3*r6ι) := by
  have h₁ : (X:ℝ) ≤ (H:ℝ)^2 := by simpa only [Real.rpow_two] using hx.le
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow, Nat.cast_ofNat] at h₂
  have h₃ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times hl.log).of_le
    (Real.log_nonneg (show 1 ≤ (X:ℝ) by exact_mod_cast hX)) h₂
  exact ((r6_unit H).plus h₃ (by linarith [r6_ιpos]) le_rfl).raise (by linarith)

theorem peak_cost_bound {H k J B F R D K : ℕ} [R6Large H] {r t b f : ℝ}
    (hl : R6Slow H k J) (hr : (H:ℝ)^r = R) (ht : (H:ℝ)^t = D)
    (hr1 : r ≤ 1) (ht1 : t ≤ 1) (hb : R6Up H B b) (hf : R6Up H F f)
    (hsp : b ≤ r+t) (hh : R6Up H (r3Height B F R D K) 10) :
    R6Up H (peakCost B F R D K) (2*(r+t)+100*r6ι) ∧
      R6Up H (Real.sqrt (r3Energy B F R D K)) (r+t+b+f/2+100*r6ι) := by
  have hR := r6_from_eq hr
  have hD := r6_from_eq ht
  have hX := hl.tau _ hh
  have h2 := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h₁ := h2.times hR
  have h₂ := h2.times hD
  have h₃ := h2.times hb
  have hr' : 0 < R := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq hr)
  have ht' : 0 < D := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq ht)
  have h₄ := peak_log (X := 2*R) hl (by positivity)
    (by push_cast; exact h₁.raise (by unfold r6ι; linarith))
  have h₅ := peak_log (X := 2*D) hl (by positivity)
    (by push_cast; exact h₂.raise (by unfold r6ι; linarith))
  have h₆ := (h₁.power 2).times (h₂.power 2)
  have h₇ := ((h₃.over (r6_lower_mul hr.le ht.le)).times
    ((h₁.power 2).times h₄)).times ((h₂.power 2).times h₅)
  have h₈ := h₆.plus h₇ (c := 2*r+2*t+11*r6ι)
    (by norm_num; linarith [r6_ιpos]) (by norm_num; linarith)
  constructor
  · exact ((hX.power 4).times h₈).raise (by norm_num; linarith [r6_ιpos])
  · have h₉ := ((hX.power 4).times ((hf.times (h₃.power 2)).times h₈)).root
    exact h₉.raise (by norm_num; linarith [r6_ιpos])

end WangS1
end

end
