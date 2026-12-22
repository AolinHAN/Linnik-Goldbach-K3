import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CountVolume
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Certificate
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.PrimeDistribution

/-!
Adapted from logtrusoul, RoughSemiprimeJointTenth/CentralCount.lean,
RoughSemiprimeJointTenth/ProductCount.lean and RoughSemiprimeJointTenth.lean, Goldbach-Proofs,
commit 535756d182695a46dcc52db63def774131db933d, Apache-2.0.
Here the logarithmically weighted prime source fills the interval (L/100000, L).
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace Wang2.Count
open Pack (Weight Ready assess save keep keep_ne clean clean_apply)
open Blocks

open Dyadic2k.P3star (properPowerCover card_properPowerCover_le mem_properPowerCover)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log
  vonMangoldt_apply_prime vonMangoldt_eq_zero_iff)

def thetaWeight := keep Nat.Prime vonMangoldt

lemma theta_apply (n : ℕ) :
    thetaWeight n = if n.Prime then Real.log n else 0 := by
  by_cases hp : n.Prime
  · simpa [thetaWeight,keep,hp] using vonMangoldt_apply_prime hp
  simp [thetaWeight,keep,hp]

theorem proper_card (a : ℕ) : ∀ᶠ k : ℕ in atTop,
    ((properPowerCover (2^k)).card:ℝ) ≤ save (2^k) a := by
  filter_upwards [casting.eventually (abl_eventually_logPower_mul_le_rpow (a+2)
    (C:=1) (by norm_num) (η:=1/2) (by norm_num)),logs.eventually_gt_atTop 0,
    Pack.k_log] with k ht hl hk
  let H := (2^k:ℕ)
  have hp : 0 < Real.log H := hl
  have hs : (H.sqrt:ℝ) ≤ Real.sqrt (H:ℝ) := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity),pow_two]
    exact_mod_cast Nat.sqrt_le H
  have hu : (Nat.log 2 H:ℝ) ≤ (Real.log H)^2 := by
    rw [show Nat.log 2 H = k from Nat.log_pow (by decide : 1 < (2:ℕ)) k]
    have : (k:ℝ)*4+1 ≤ (Real.log H)^2 := hk
    linarith
  have hr : (Real.log H)^(a+2) ≤ Real.sqrt (H:ℝ) := by
    simpa only [H,Real.sqrt_eq_rpow,one_mul] using ht
  refine (Nat.cast_le.mpr (card_properPowerCover_le H)).trans ?_
  rw [Nat.cast_mul,save]
  refine (mul_le_mul hs hu (by positivity) (by positivity)).trans ?_
  rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm ((Real.log H)^2),← pow_add]
  exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (Real.mul_self_sqrt (by positivity))

lemma tame_mangoldt (H : ℕ) : Tame H 1 0 vonMangoldt := by
  intro n hn
  obtain ⟨hp,hh⟩ := mem_Ioc.mp hn
  rw [abs_of_nonneg vonMangoldt_nonneg,pow_one,pow_zero,mul_one]
  exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hh))

lemma proper_remove (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ w : Weight, Ready k L J w →
      |probe H L w (clean L thetaWeight) - probe H L w (clean L vonMangoldt)| ≤ save H a := by
  filter_upwards [proper_card (thinPower a),logs.eventually_ge_atTop 16,dyadic.eventually r6_large]
    with k hc hl hh H L h w hw
  have : R6Large H := hh
  have hm := (tame_mangoldt H).increase (by linarith : 1 ≤ Real.log H)
    (by decide : 1 ≤ 7) (by decide : 0 ≤ 6)
  refine sparse h hw hl (((hm.kept _).kept _).kept _) ((hm.kept _).kept _) _ hc fun n hn he => ?_
  have hp : thetaWeight n = vonMangoldt n := by
    by_cases hnp : n.Prime
    · simp [thetaWeight,keep,hnp]
    have hh' : vonMangoldt n = 0 := vonMangoldt_eq_zero_iff.mpr
      (fun hv => he (mem_properPowerCover ((mem_Ico.mp hn).2.le.trans h.high) hv hnp))
    simp [thetaWeight,keep,hnp,hh']
  simp only [core,cut_apply,clean_apply,hp]

theorem theta_saving (hgrh : Goldbach.Dyadic2k.HighModulus.DirichletGRH) (J : ℕ) :
    Good J (fun _ L => clean L thetaWeight) := by
  intro a
  filter_upwards [proper_remove J (a+1),mangoldt_saving hgrh J (a+1),
    logs.eventually_ge_atTop 2] with k hu hv hl H L h w hw
  simpa only [sub_add_cancel] using (abs_add_le ..).trans
    ((add_le_add (hu L h w hw) (hv L h w hw)).trans (save_join hl a))

def Scope (k : ℕ) (w : Weight) := ∀ d, w d ≠ 0 → d ∈ oddModuli (total k)

def Price (k : ℕ) (w : Weight) := oddTotientMass (total k) w

variable {k L J n d p : ℕ} {P : Layer} {x y w : Weight}

lemma scope (h : Site k L) (hw : Ready k L J w) : Scope k w := by
  intro d hd
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Pack.pos hd,Nat.le_floor (hw.level _ hd).le⟩,
    hw.unit.odd h.even d hd⟩

lemma scope_three (h : Site k L) (hc : Certificate P k L J x y w) :
    Scope k (x+(y-w)) := by
  intro d hd
  by_contra hu
  have hz {F : Weight} (hw : Ready k L J F) : F d = 0 :=
    not_not.mp (fun hh => hu (scope h hw _ hh))
  exact hd (by rw [add_apply,sub_apply,hz hc.rx,hz hc.ry,hz hc.rw];ring)

lemma overall [R6Large (2^k)] (h : Site k L) : 100000*total k ≤ L := by
  have ht : R6Up (2^k) (total k) (58205/100000) := ⟨by positivity,
    Nat.floor_le (by positivity)⟩
  have h₀ := r6_cst (H:=2^k) (by norm_num : (0:ℝ) ≤ 64) le_rfl
  have he := ((h₀.times h₀).times h₀).times ht
  have hu : 64*64*64*total k ≤ 2^k := by
    exact_mod_cast (he.raise (b:=1) (by norm_num [r6ι])).le.trans_eq (Real.rpow_one _)
  have := h.low
  omega

lemma location [R6Large (2^k)] (h : Site k L) :
    oddModuli (total k) ⊆ Icc 1 (2^k) := by
  intro d hd
  have ht := overall h
  have := h.high
  have hh := mem_Icc.mp (mem_filter.mp hd).1
  exact mem_Icc.mpr ⟨hh.1,by omega⟩

lemma price_sum [R6Large (2^k)] (h : Site k L) (hw : Scope k w) :
    Price k w = ∑ d ∈ Icc 1 (2^k), w d / d.totient := by
  exact sum_subset (location h) fun _ _ hd => by
    rw [not_not.mp (fun h' => hd (hw _ h')),zero_div]

lemma residue (h : Site k L) (w : Weight) (hn : n < L) :
    (∑ d ∈ Icc 1 (2^k), w d * (if n % d = L % d then 1 else 0)) =
      divisorSum w (L-n) := by
  have he : (Icc 1 (2^k)).filter (fun d => n % d = L % d) = (L-n).divisors := by
    ext d
    have hm : n % d = L % d ↔ d ∣ L-n := Nat.modEq_iff_dvd' hn.le
    rw [mem_filter,hm,Nat.mem_divisors,mem_Icc]
    have hu := Nat.sub_pos_of_lt hn
    exact ⟨fun hh => ⟨hh.2,hu.ne'⟩, fun hh => ⟨⟨Nat.pos_of_dvd_of_pos hh.1 hu,
      (Nat.le_of_dvd hu hh.1).trans ((Nat.sub_le ..).trans h.high)⟩,hh.1⟩⟩
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,he,divisorSum]

lemma kernel_reflection [R6Large (2^k)] (h : Site k L) (hw : Scope k w) (hn : n < L)
    (hu : ∀ d, w d ≠ 0 → n.Coprime d) :
    assess (2^k) w (fun d => hbKernel L d n) = divisorSum w (L-n) - Price k w := by
  unfold assess hbKernel
  simp only [mul_sub,sum_sub_distrib]
  rw [residue h w hn,price_sum h hw]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : w d = 0
  · simp [hd]
  rw [ite_eq_left (hu d hd),div_eq_mul_inv]

lemma pool_sum (s : Site k L) (d : ℕ) :
    hbCentered L d (core L (clean L thetaWeight)) =
      ∑ p ∈ pool L, Real.log p * hbKernel L d p := by
  have he : pool L ⊆ (Ico 1 L).filter Odd := by
    intro p hp
    obtain ⟨_,hh,hu⟩ := mem_pool.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hh.pos,pool_lt hp⟩,
      Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp s.even) hu.symm)⟩
  have ht (n : ℕ) :
      core L (clean L thetaWeight) n = if n ∈ pool L then Real.log n else 0 := by
    simp only [core,cut_apply,clean_apply,theta_apply,pool,lo,hi,mem_filter]
    split_ifs <;> tauto
  have hf : ((Ico 1 L).filter Odd).filter (· ∈ pool L) = pool L := by
    ext n;rw [mem_filter,and_iff_right_iff_imp];exact fun h => he h
  simp only [hbCentered,ht,ite_mul,zero_mul,← sum_filter,hf]

lemma pool_unit [R6Large (2^k)] (s : Site k L) (hw : Scope k w)
    (hp : p ∈ pool L) (hd : w d ≠ 0) : p.Coprime d := by
  have hh := (mem_pool.mp hp)
  have hu := mem_Icc.mp (mem_filter.mp (hw d hd)).1
  have := overall s
  exact hh.2.1.coprime_iff_not_dvd.mpr (fun hv => by
    have := Nat.le_of_dvd hu.1 hv
    omega)

lemma pool_price [R6Large (2^k)] (s : Site k L) (hw : Scope k w) :
    probe (2^k) L w (clean L thetaWeight) = revenue L w - volume L * Price k w := by
  simp only [probe,action,assess,pool_sum s,mul_sum]
  rw [sum_comm,revenue,volume,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_sub,← kernel_reflection s hw (pool_lt hp) (fun d hd => pool_unit s hw hp hd),
    assess,mul_sum]
  exact sum_congr rfl fun d _ => by ring

lemma pool_three (H L : ℕ) (x y w F : Weight) :
    probe H L (x+(y-w)) F = probe H L x F + (probe H L y F - probe H L w F) := by
  simp only [probe,action,assess,add_apply,sub_apply,add_mul,sub_mul,
    sum_add_distrib,sum_sub_distrib]

private lemma error_bound (s : Site k L) {ε : ℝ} (he : 0 < ε)
    (hl : 12 / ε ≤ Real.log L) :
    3 * save (2^k) 2 ≤ ε * base L := by
  have hL : 0 < (L:ℝ) := by exact_mod_cast s.pos
  have hp : 0 < Real.log L := (by positivity : 0 < 12 / ε).trans_le hl
  have hs : Real.log L ≤ Real.log ((2^k:ℕ):ℝ) := Real.log_le_log hL (Nat.cast_le.mpr s.high)
  have hb : ((2^k:ℕ):ℝ) ≤ 2*L := by exact_mod_cast s.low
  have ha : 6 ≤ ε * sing L * Real.log L := by
    have he' := (div_le_iff₀ he).mp hl
    nlinarith only [mul_le_mul_of_nonneg_right (sing_lower universal_half L)
      (mul_pos hp he).le, he']
  have ht : save (2^k) 2 ≤ 2*L / Real.log L ^ 2 :=
    div_le_div₀ (by positivity) hb (by positivity) (pow_le_pow_left₀ hp.le hs 2)
  refine (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [base]
  field_simp
  linarith only [ha]

private lemma weighted_bound [R6Large (2^k)] (s : Site k L) (hc : Certificate P k L J x y w)
    {v C : ℝ} (hv : 0 ≤ v) (hV : v*(L:ℝ) ≤ volume L)
    (he : 3 * save (2^k) 2 ≤ (v * P.rate - C) * base L)
    (hs : ∀ f : Weight, Ready k L J f → |probe (2^k) L f (clean L thetaWeight)| ≤ save (2^k) 2) :
    C ≤ score P.z L := by
  have hl : 1 < L := by have := s.big; omega
  have hmain : P.rate * base L ≤ (L:ℝ) * Price k (x+(y-w)) := hc.lower
  have hh : 0 < Price k (x+(y-w)) := pos_of_mul_pos_right
    ((mul_pos P.pos (base_pos universal_half hl)).trans_le hmain) (Nat.cast_nonneg _)
  have hg : v * (P.rate * base L) ≤ volume L * Price k (x+(y-w)) := by
    refine (mul_le_mul_of_nonneg_left hmain hv).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hV hh.le
  have ht := pool_price s (scope_three s hc)
  rw [pool_three] at ht
  apply score_lower hl hc.point
  linarith only [ht, hg, he, (abs_le.mp (hs x hc.rx)).1, (abs_le.mp (hs y hc.ry)).1,
    (abs_le.mp (hs w hc.rw)).2]

theorem central_lower (hgrh : Goldbach.Dyadic2k.HighModulus.DirichletGRH)
    (P : Layer) (hc : ∃ J, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      ∀ L : ℕ, 2 ≤ L → 2^k ≤ 2*L → L ≤ 2^k →
        ∃ x y w : Weight, Certificate P k L J x y w)
    {C : ℝ} (hC : C < (99999 / 100000) * P.rate) :
    ∀ᶠ L : ℕ in atTop, Even L → C ≤ score P.z L := by
  obtain ⟨J, _, hJ⟩ := hc
  have hv : max 0 (C / P.rate) < 99999 / 100000 :=
    max_lt (by norm_num) ((div_lt_iff₀ P.pos).mpr hC)
  obtain ⟨v, hv₀, hv₁⟩ := exists_between hv
  obtain ⟨h0, h1⟩ := max_lt_iff.mp hv₀
  have he := sub_pos.mpr ((div_lt_iff₀ P.pos).mp h1)
  have ht : Tendsto (fun L : ℕ => Real.log (L:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_of_block
  filter_upwards [hJ,theta_saving hgrh J 2,dyadic.eventually r6_large,
    eventually_on_block (volume_lower (show v < 1-1/100000 by linarith only [hv₁])),
    eventually_on_block (ht.eventually_ge_atTop (12/(v * P.rate - C))),
    eventually_on_block (eventually_ge_atTop 8)]
    with k hb hs hh hV hl hn L h₁ h₂ hL
  have : R6Large (2^k) := hh
  have s : Site k L := ⟨hL, h₁, h₂, hn _ h₁⟩
  obtain ⟨x,y,w,hw⟩ := hb L (by have := s.big; omega) h₁ h₂
  exact weighted_bound s hw h0.le (hV L h₁) (error_bound s he (hl L h₁)) (hs L s)

end Wang2.Count
