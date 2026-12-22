import K3.LocalFactors.LocalLaw
import Conjectures.Orders.Sum
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The singular series and complete-period averages -/

/-! Truncating (3.1) at a prime bound Y and taking a common period
of the powers. This file proves the exact CRT calculation (3.8). -/
noncomputable section
open Finset
open scoped Classical
namespace K3

def avoid (m : ℕ) (u : ℤ) (x : ZMod m) : ℝ :=
  if IsUnit (x - u) then kappa m else 0

theorem avoid_power (m i : ℕ) (x : ZMod m) :
    avoid m ((2:ℤ)^i) x = rho m i x := by
  have hh : IsUnit (x - (((2:ℤ)^i : ℤ):ZMod m)) ↔ allowed m x i := by
    unfold allowed
    push_cast
    rfl
  unfold avoid rho
  by_cases hu : allowed m x i
  · rw [ite_eq_left hu,ite_eq_left (hh.mpr hu)]; rfl
  · rw [ite_eq_right hu,ite_eq_right (mt hh.mp hu)]

theorem avoid_reflect (m N δ j : ℕ) (x : ZMod m) :
    avoid m ((N:ℤ) - δ - 2^j) x = rho m j ((N:ZMod m) - δ - x) := by
  have h : x - (((N:ℤ) - δ - 2^j : ℤ) : ZMod m) =
      -((N:ZMod m) - δ - x - 2^j) := by push_cast;ring
  have hneg (z : ZMod m) : IsUnit (-z) ↔ IsUnit z := ⟨fun a => by simpa using a.neg,fun a => a.neg⟩
  have hh : IsUnit (x - (((N:ℤ) - δ - 2^j : ℤ) : ZMod m)) ↔
      allowed m ((N:ZMod m) - δ - x) j := by rw [h,hneg];rfl
  unfold avoid rho
  by_cases hu : allowed m ((N:ZMod m) - δ - x) j
  · rw [ite_eq_left hu,ite_eq_left (hh.mpr hu)]; rfl
  · rw [ite_eq_right hu,ite_eq_right (mt hh.mp hu)]

theorem avoid_crt {m p : ℕ} (h : m.Coprime p) (x : ZMod m)
    (y : ZMod p) (u : ℤ) :
    avoid (m*p) u ((ZMod.chineseRemainder h).symm (x,y)) =
      avoid m u x * avoid p u y := by
  let e := ZMod.chineseRemainder h
  have hs : IsUnit (e.symm (x,y) - u) ↔ IsUnit (x-u) ∧ IsUnit (y-u) := by
    have ht : ∀ z, IsUnit z ↔ IsUnit (e z) :=
      fun z => ⟨fun hz => hz.map e, fun hz => by simpa using hz.map e.symm⟩
    rw [ht,map_sub,map_intCast,RingEquiv.apply_symm_apply,Prod.isUnit_iff]
    simp
  unfold avoid
  unfold e at hs
  simp only [hs,kappa_mul h]
  split_ifs <;> simp_all

theorem avoid_pair {p Q : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) (hQ : ¬ p ∣ Q)
    (u v : ℤ) :
    average p (fun x => avoid p u x * avoid p v x) =
       eulerFactor Q (u-v).natAbs p := by
  have hdiv : p ∣ (u-v).natAbs ↔ (u:ZMod p)=v := by
    rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs, dvd_abs,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  have h (x : ZMod p) : avoid p u x * avoid p v x =
      kappa p ^2 * (1 - (if x=u then (1:ℝ) else 0) - (if x=v then (1:ℝ) else 0)
          + (if (u:ZMod p)=v then (if x=u then (1:ℝ) else 0) else 0)) := by
    simp only [avoid,isUnit_iff_ne_zero,sub_ne_zero]
    by_cases he : (u:ZMod p)=v
    · rw [he]
      split_ifs <;> simp_all [sq]
    · by_cases hu : x=(u:ZMod p)
      · rw [hu]
        simp [he]
      · by_cases hv : x=(v:ZMod p)
        · simp [he,hv,hv ▸ hu]
        · simp [hu,hv,he,sq]
  have hsum (c : ZMod p) : (∑ x : ZMod p, if x=c then (1:ℝ) else 0) = 1 := by simp
  simp_rw [h]
  rw [average,← mul_sum,← mul_sum,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    sum_ite_irrel,hsum,hsum]
  have hp2 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hn : (p:ℝ) ≠ 0 := by linarith
  have hn1 : (p:ℝ)-1 ≠ 0 := by linarith
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,mul_zero,kappa_prime hp.out,
    eulerFactor,ite_eq_left (show p.Prime ∧ ¬ p ∣ Q from ⟨hp.out,hQ⟩),hdiv]
  by_cases hh : (u:ZMod p)=v
  · have hpne : p ≠ 2 := h2
    have hp3 : (p:ℝ)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpne)
    simp only [hh,ite_true]
    field_simp
    ring
  · simp only [ite_eq_right hh]
    field_simp
    ring

end K3
end

/-! Finite singular series and the common-period correlation identities.
The harmless diagonal is included in the finite kernel. -/
noncomputable section
open Finset Filter
open scoped Classical Topology
namespace K3

def atTwo {q m : ℕ} [NeZero m] (hm : q ∣ m) (w : ZMod q → ℝ) (u v : ℤ) :=
  average m (fun x => w (pull hm x) * (avoid m u x * avoid m v x))

theorem atTwo_step {q m p : ℕ} [NeZero m] [Fact p.Prime] (hm : q ∣ m)
    (h : m.Coprime p) (h2 : p ≠ 2) (hQ : ¬p ∣ 2*q) (w : ZMod q → ℝ) (u v : ℤ) :
    atTwo (hm.trans (dvd_mul_right m p)) w u v =
      atTwo hm w u v * eulerFactor (2*q) (u-v).natAbs p := by
  rw [atTwo,avg_crt h,atTwo, mul_comm _ (eulerFactor _ _ _), ← avg_smul]
  apply congrArg (average m)
  funext x
  simp only [pull_crt hm h,avoid_crt h]
  have he : ∀ y : ZMod p, w (pull hm x) *
       (avoid m u x * avoid p u y * (avoid m v x * avoid p v y)) =
       (w (pull hm x) * (avoid m u x * avoid m v x)) * (avoid p u y * avoid p v y) :=
    fun _ => by ring
  simp_rw [he]
  rw [avg_smul,avoid_pair h2 hQ,mul_comm]

theorem avoid_new {b n : ℕ} (hb : 2 ≤ b) (hn : b ≤ n) (hp : (n+1).Prime) :
    ¬ n+1 ∣ 2 * primorialOdd b := by
  have h : (n+1).Coprime (primorialOdd b) :=
    (new_coprime n hp).symm.of_dvd_right (primorial_dvd hn)
  have h2 : (n+1).Coprime 2 :=
    (Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))).symm
  exact hp.coprime_iff_not_dvd.mp (h2.mul_right h)

def prodQ (b Y h : ℕ) := ∏ p ∈ Ioc b Y, eulerFactor (2 * primorialOdd b) h p

theorem atTwo_product {b Y : ℕ} (hb : 2 ≤ b) (hY : b ≤ Y)
    (w : ZMod (primorialOdd b) → ℝ) (u v : ℤ) :
    atTwo (primorial_dvd hY) w u v =
    prodQ b Y (u-v).natAbs *
      average (primorialOdd b) (fun x => w x * (avoid (primorialOdd b) u x *
                                                 avoid (primorialOdd b) v x)) := by
  induction Y, hY using Nat.le_induction with
  | base =>
    simp only [atTwo,prodQ,Ioc_self,prod_empty,one_mul,pull_self]
  | succ n hbn ih =>
    have he {q r : ℕ} [NeZero q] [NeZero r] (h : q = r)
        (a : primorialOdd b ∣ q) (a' : primorialOdd b ∣ r) :
        atTwo a w u v = atTwo a' w u v := by subst r; rfl
    have hprod : prodQ b (n+1) (u-v).natAbs = prodQ b n (u-v).natAbs *
        eulerFactor (2*primorialOdd b) (u-v).natAbs (n+1) := prod_Ioc_succ_top hbn _
    rw [hprod]
    by_cases hp : (n+1).Prime
    · let _ : Fact (n+1).Prime := ⟨hp⟩
      have hs : primorialOdd (n+1) = primorialOdd n * (n+1) := by
        rw [primorial_next n (hb.trans hbn),ite_eq_left hp]
      rw [he hs _ ((primorial_dvd hbn).trans (dvd_mul_right _ (n+1))),
        atTwo_step (primorial_dvd hbn) (new_coprime n hp) (by omega) (avoid_new hb hbn hp),
        ih]
      ring
    · have hs : primorialOdd (n+1) = primorialOdd n := by
        rw [primorial_next n (hb.trans hbn),ite_eq_right hp,mul_one]
      rw [he hs _ (primorial_dvd hbn),ih]
      simp [eulerFactor,hp]

def liftedTerm {b Y : ℕ} (hY : b ≤ Y) (i : ℕ) (a : ZMod (primorialOdd Y)) :=
  w0 (primorialOdd b) (pull (primorial_dvd hY) a) * rho (primorialOdd Y) i a

def approxD (b Y : ℕ) (i j : ℕ) :=
  prodQ b Y (difPower i j) *
    average (primorialOdd b) (fun a => localShift (primorialOdd b) i a *
      localShift (primorialOdd b) j a)

def approxS (b Y N δ : ℕ) (i j : ℕ) :=
  prodQ b Y (N-δ-2^i-2^j) *
    average (primorialOdd b) (fun a => localShift (primorialOdd b) i a *
        localShift (primorialOdd b) j ((N:ZMod (primorialOdd b)) - δ - a))

theorem approxD_crt {b Y : ℕ} (hb : 2 ≤ b) (hY : b ≤ Y) (i j : ℕ) :
    approxD b Y i j =
      average (primorialOdd Y) (fun a => liftedTerm hY i a * liftedTerm hY j a) := by
  have he := atTwo_product hb hY (fun x => w0 _ x ^2) ((2:ℤ)^i) ((2:ℤ)^j)
  simp only [atTwo,avoid_power] at he
  unfold approxD difPower liftedTerm localShift
  refine Eq.trans ?_ (he.symm.trans ?_)
  · congr 1
    apply congrArg (average _)
    funext a
    ring
  · apply congrArg (average _)
    funext a
    ring

theorem approxS_crt {b Y : ℕ} (hb : 2 ≤ b) (hY : b ≤ Y) (N δ i j : ℕ)
    (hn : δ + 2^i + 2^j ≤ N) :
    approxS b Y N δ i j =
      average (primorialOdd Y) (fun a =>
        liftedTerm hY i a * liftedTerm hY j ((N:ZMod (primorialOdd Y)) - δ - a)) := by
  have he := atTwo_product hb hY
    (fun x : ZMod (primorialOdd b) => w0 (primorialOdd b) x * w0 (primorialOdd b) ((N:ZMod (primorialOdd b)) - (δ:ZMod (primorialOdd b)) - x))
    ((2:ℤ)^i) ((N:ℤ)-δ-2^j)
  have hs : ((2:ℤ)^i-((N:ℤ)-δ-2^j)).natAbs = N-δ-2^i-2^j := by
    have hi : (2:ℤ)^i = ((2^i:ℕ):ℤ) := by simp
    have hj : (2:ℤ)^j = ((2^j:ℕ):ℤ) := by simp
    rw [hi,hj]
    omega
  simp only [atTwo,avoid_power,avoid_reflect,hs] at he
  unfold approxS liftedTerm localShift
  refine Eq.trans ?_ (he.symm.trans ?_)
  · congr 1
    apply congrArg (average _)
    funext a
    ring
  · apply congrArg (average _)
    funext a
    simp only [pull,map_sub,map_natCast]
    ring

end K3
end

/-! Replacing the exponent averages by complete periods. With fixed Y
this is uniform in all classes of N and δ. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace K3

theorem max_power :
    ∀ᶠ N : ℕ in atTop, ((2^(length N):ℕ):ℝ) ≤ (N:ℝ)/(Real.log N)^20 := by
  filter_upwards [unrounded_pos,logn_pos,eventually_gt_atTop 0] with N hu hl hn
  unfold logn at hl
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) (by positivity)).mp
  exact Nat.floor_le hu.le

theorem three_small :
    ∀ᶠ N : ℕ in atTop, 3 * 2^(length N) < N := by
  filter_upwards [max_power,logn_top.eventually (eventually_ge_atTop 3),
      eventually_gt_atTop 0] with N hm hl hp
  have hx : (3:ℝ)^20 ≤ (Real.log N)^20 := pow_le_pow_left₀ (by norm_num) hl 20
  have he : ((3 * 2^(length N) : ℕ):ℝ) < N := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 3)).trans_lt ?_
    rw [← mul_div_assoc,div_lt_iff₀ (by linarith : 0 < (Real.log N)^20),mul_comm]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  exact_mod_cast he

theorem shifts_range (N δ i j : ℕ) (hn : 3 * 2 ^ (length N) < N)
    (hd : shifts N δ) (hi : i ∈ Icc 1 (length N)) (hj : j ∈ Icc 1 (length N)) :
    δ + 2^i + 2^j < N := by
  have h2 := fun {m : ℕ} (h : m ∈ Icc 1 (length N)) =>
    Nat.pow_le_pow_right (by decide : 0 < 2) (mem_Icc.mp h).2
  have ti := h2 hi
  have tj := h2 hj
  rcases hd with rfl|⟨k,hk,rfl⟩
  · omega
  · have tk := h2 hk
    omega

theorem lifted_limit {b Y : ℕ} (hY : b ≤ Y) (a : ZMod (primorialOdd Y)) :
    Tendsto (fun N => exAvg (length N) (fun i => liftedTerm hY i a))
      atTop (𝓝 (lifted b Y hY a)) := by
  have h := periodic_mean (period_pos _ (primorialOdd_odd Y)) (rho_periodic _ a)
  rw [rho_period_mean] at h
  simp only [liftedTerm,exAvg_mul,lifted]
  exact h.const_mul _

def finitePair {b Y : ℕ} (hY : b ≤ Y) (f : ZMod (primorialOdd Y) → ZMod (primorialOdd Y))
    (i j : ℕ) :=
  average (primorialOdd Y) (fun x => liftedTerm hY i x * liftedTerm hY j (f x))

theorem complete_pair {b Y : ℕ} (hY : b ≤ Y)
    (f : ZMod (primorialOdd Y) → ZMod (primorialOdd Y)) :
    Tendsto (fun N => exPair (length N) (finitePair hY f)) atTop
      (𝓝 (average (primorialOdd Y) (fun x => lifted b Y hY x * lifted b Y hY (f x)))) := by
  have he (L : ℕ) : exPair L (finitePair hY f) = average (primorialOdd Y)
      (fun x => (exAvg L fun i => liftedTerm hY i x) *
        exAvg L (fun j => liftedTerm hY j (f x))) := by
    unfold finitePair
    simp only [exPair,avg_avg,exPair_product]
  simp_rw [he]
  unfold average
  exact tendsto_finsetSum _ (fun x _ => ((lifted_limit hY x).mul
    (lifted_limit hY (f x))).const_mul _)

theorem complete_difference {b Y : ℕ} (hb : 2 ≤ b) (hY : b ≤ Y) (hcost : OrderBound b)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
       exPair (length N) (approxD b Y) ≤ offDiag (primorialOdd b) + ε := by
  have he : approxD b Y = finitePair hY id := by
    funext i j
    exact approxD_crt hb hY i j
  have h := complete_pair hY id
  have hδ := h.eventually (gt_mem_nhds (show
    average (primorialOdd Y) (fun x => lifted b Y hY x * lifted b Y hY (id x)) <
      offDiag (primorialOdd b) + ε by
        simp only [id_eq, ← sq]
        exact (lifted_square hb hY hcost).trans_lt (lt_add_of_pos_right _ hε)))
  rw [he]
  exact hδ.mono fun _ h1 => le_of_lt h1

theorem complete_sum {b Y : ℕ} (hb : 2 ≤ b) (hY : b ≤ Y) (hcost : OrderBound b)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ δ, shifts N δ →
      2*mean1 (primorialOdd b)^2 - offDiag (primorialOdd b) - ε ≤
         exPair (length N) (approxS b Y N δ) ∧
      exPair (length N) (approxS b Y N δ) ≤ offDiag (primorialOdd b) + ε := by
  have hu : ∀ᶠ N : ℕ in atTop, ∀ c : ZMod (primorialOdd Y),
      |exPair (length N) (finitePair hY (fun x => c - x)) -
       average (primorialOdd Y) (fun x => lifted b Y hY x * lifted b Y hY (c-x))| < ε := by
    rw [eventually_all]
    intro c
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp (complete_pair hY (fun x => c-x))) ε hε
  filter_upwards [hu,three_small] with N h hN
  intro δ hd
  let c : ZMod (primorialOdd Y) := (N:ZMod (primorialOdd Y))-(δ:ZMod (primorialOdd Y))
  have he : exPair (length N) (approxS b Y N δ) =
      exPair (length N) (finitePair hY (fun x => c-x)) := by
    unfold exPair exAvg
    congr 1
    apply sum_congr rfl
    intro i hi
    dsimp only
    congr 1
    apply sum_congr rfl
    intro j hj
    exact approxS_crt hb hY N δ i j (shifts_range N δ i j hN hd hi hj).le
  rw [he]
  obtain ⟨h1,h2⟩ := abs_lt.mp (h c)
  obtain ⟨hp,hq⟩ := lifted_reflection hb hY hcost c
  constructor <;> linarith only [h1,h2,hp,hq]

end K3
end

/-! Lemma 2. The tail is controlled uniformly in the second exponent,
and also uniformly in the translates used for the three-power counts. -/
noncomputable section
open Finset Filter
open scoped Topology Classical
namespace K3

def largeDiv (J m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors.filter (J < ·), Orders.hWeight d

theorem largeDiv_nonneg (J m : ℕ) : 0 ≤ largeDiv J m :=
  sum_nonneg fun i _ => Orders.hWeight_nonneg i

theorem orderSummable : Summable Orders.orderTerm := Orders.summable_order

theorem power_mod_inj {d : ℕ} (hd : Odd d) {i j : ℕ} (he : (2:ZMod d)^i = 2^j) :
    i % Orders.ord d = j % Orders.ord d := by
  by_cases h : d=1
  · simp [Orders.ord,h,Nat.mod_one]
  have hu : IsUnit (2:ZMod d) := by
    simpa using (ZMod.isUnit_iff_coprime 2 d).mpr (Nat.coprime_two_left.mpr hd)
  obtain ⟨u,hu⟩ := hu
  have he' : u^i = u^j := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val,hu] using he
  rw [Orders.ord,ite_eq_right h,← hu,orderOf_units]
  exact pow_eq_pow_iff_modEq.mp he'

def SingleResidue (L : ℕ) (m : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, Odd d → ∀ i ∈ Icc 1 L, ∀ j ∈ Icc 1 L,
    d ∈ (m i).divisors → d ∈ (m j).divisors → (2:ZMod d)^i = 2^j

theorem count_dividing (L : ℕ) (m : ℕ → ℕ) (h : SingleResidue L m)
    (d : ℕ) (hd : Odd d) :
    #((Icc 1 L).filter fun j => d ∈ (m j).divisors) ≤ L/Orders.ord d + 1 := by
  let k := Orders.ord d
  have hpos : 0 < k := Orders.ord_pos hd
  rw [← card_range (L/Orders.ord d + 1)]
  refine card_le_card_of_injOn (fun i => i/k) ?_ ?_
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hi).1).2))
  · intro i hi j hj he
    obtain ⟨hi,hd1⟩ := mem_filter.mp hi
    obtain ⟨hj,hd2⟩ := mem_filter.mp hj
    have hr : i%k = j%k := power_mod_inj hd (h d hd i hi j hj hd1 hd2)
    calc
      i = i%k + k*(i/k) := (Nat.mod_add_div i k).symm
      _ = j%k + k*(j/k) := by rw [hr, show i/k=j/k from he]
      _ = j := Nat.mod_add_div j k

def jointProduct (L : ℕ) (m : ℕ → ℕ) : ℕ := ∏ i ∈ Icc 1 L, max 1 (m i)

theorem jointPos (L : ℕ) (m : ℕ → ℕ) : 0 < jointProduct L m :=
  prod_pos fun _ _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem joint_subset (L : ℕ) (m : ℕ → ℕ) (i : ℕ) (hi : i ∈ Icc 1 L) :
    (m i).divisors ⊆ (jointProduct L m).divisors := by
  intro d hd
  obtain ⟨hd,h0⟩ := Nat.mem_divisors.mp hd
  have hd' : d ∣ max 1 (m i) := by rw [max_eq_right (by omega : 1 ≤ m i)];exact hd
  exact Nat.mem_divisors.mpr
    ⟨hd'.trans (dvd_prod_of_mem (fun j => max 1 (m j)) hi),(jointPos _ _).ne'⟩

theorem joint_log (L N : ℕ) (m : ℕ → ℕ) (hp : 1 ≤ N) (hl : Real.log N ≤ L)
    (hm : ∀ i ∈ Icc 1 L, m i ≤ N) : Real.log (jointProduct L m) ≤ (L:ℝ)^2 := by
  unfold jointProduct
  rw [Nat.cast_prod, Real.log_prod]
  · calc
      _ ≤ ∑ _i ∈ Icc 1 L, (L:ℝ) := by
        apply sum_le_sum
        intro i hi
        have hh := max_le hp (hm i hi)
        have hx : 0 < max 1 (m i) := by omega
        exact (Real.log_le_log (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hh)).trans hl
      _ = (L:ℝ)^2 := by simp [sq]
  · intro i _
    exact Nat.cast_ne_zero.mpr (by omega)

theorem largeDiv_expand (L J : ℕ) (m : ℕ → ℕ) :
    ∑ i ∈ Icc 1 L, largeDiv J (m i) =
      ∑ d ∈ (jointProduct L m).divisors.filter (J < ·),
        (#((Icc 1 L).filter fun i => d ∈ (m i).divisors) : ℝ) * Orders.hWeight d := by
  have h (i : ℕ) (hi : i ∈ Icc 1 L) :
      largeDiv J (m i) =
        ∑ d ∈ (jointProduct L m).divisors.filter (J < ·),
          if d ∈ (m i).divisors then Orders.hWeight d else 0 := by
    rw [← sum_filter,largeDiv]
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [mem_filter]
    have hj := joint_subset L m i hi
    exact ⟨fun ⟨hd,hj'⟩ => ⟨⟨hj hd,hj'⟩,hd⟩, fun ⟨⟨_,hj'⟩,hd⟩ => ⟨hd,hj'⟩⟩
  rw [sum_congr rfl h,sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem largeDiv_total (L J : ℕ) (m : ℕ → ℕ) (h : SingleResidue L m) :
    (∑ i ∈ Icc 1 L, largeDiv J (m i)) ≤
      (L:ℝ)*(∑ d ∈ (jointProduct L m).divisors.filter (J < ·), Orders.orderTerm d)
        + Orders.localMass (jointProduct L m) := by
  rw [largeDiv_expand,mul_sum]
  let D := (jointProduct L m).divisors.filter (J < ·)
  have hs : (∑ d ∈ D, Orders.hWeight d) ≤ Orders.localMass (jointProduct L m) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => Orders.hWeight_nonneg i
  refine le_trans ?_ (add_le_add le_rfl hs)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro d _
  by_cases hd : Odd d
  · have hc := count_dividing L m h d hd
    have hr := (Nat.cast_le (α:=ℝ)).mpr hc
    rw [Nat.cast_add,Nat.cast_one] at hr
    have he : ((L/Orders.ord d : ℕ):ℝ) ≤ (L:ℝ)/Orders.ord d := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Orders.ord_pos hd))]
      exact_mod_cast Nat.div_mul_le_self L (Orders.ord d)
    have hu := mul_le_mul_of_nonneg_right
      (hr.trans (add_le_add he le_rfl)) (Orders.hWeight_nonneg d)
    unfold Orders.orderTerm
    exact hu.trans_eq (by ring)
  · simp [Orders.orderTerm,Orders.hWeight,Orders.eligible,hd]

end K3

noncomputable section
open Finset Filter
open scoped Topology
namespace K3

theorem uniform_largeDiv (ε : ℝ) (hε : 0 < ε) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ᶠ N : ℕ in atTop, ∀ m : ℕ → ℕ, SingleResidue (length N) m →
     (∀ i ∈ Icc 1 (length N), m i ≤ N) →
     exAvg (length N) (fun i => largeDiv J (m i)) ≤ ε := by
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp orderSummable (ε/2) (by positivity)
  refine ⟨s.sup id, fun J hJ => ?_⟩
  have ht := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp length_top
  have e : ∀ᶠ N : ℕ in atTop, Real.log (length N) / (length N:ℝ) < ε/24 :=
    ht.eventually (gt_mem_nhds (by positivity : (0:ℝ)< ε/24))
  have e1 : ∀ᶠ N : ℕ in atTop, 2^14 ≤ length N := by
    filter_upwards [length_top.eventually (eventually_ge_atTop ((2:ℝ)^14))] with N h
    exact_mod_cast h
  filter_upwards [e,e1,length_gt_logn,eventually_ge_atTop 1] with N h hL hlog hp
  intro m hm hmN
  let S := (jointProduct (length N) m).divisors.filter (J < ·)
  have hd : Disjoint S s := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd he
    have hle : d ≤ s.sup id := le_sup (f:=id) he
    exact (not_lt_of_ge (hle.trans hJ)) (mem_filter.mp hd).2
  have hsum : (∑ d ∈ S, Orders.orderTerm d) ≤ ε/2 :=
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs];exact (hs S hd).le)
  have hP : (0:ℝ) < length N := Nat.cast_pos.mpr (by omega)
  have hrem := Orders.product_bound (length N) (jointProduct (length N) m) hL
    (jointPos _ _).ne' (joint_log (length N) N m hp hlog.le hmN)
  rw [exAvg, div_le_iff₀ hP]
  refine (largeDiv_total _ J m hm).trans ?_
  change (length N:ℝ) * (∑ d ∈ S, Orders.orderTerm d) + _ ≤ _
  rw [div_lt_iff₀ hP] at h
  linarith only [mul_le_mul_of_nonneg_left hsum hP.le,hrem,h]

theorem single_diff (L k : ℕ) : SingleResidue L (fun i => difPower i k) := by
  intro d _ i _ j _ hi hj
  have h (l : ℕ) (hd : d ∈ (difPower l k).divisors) :
      (2:ZMod d)^l = 2^k := by
    have he := (Nat.mem_divisors.mp hd).1
    unfold difPower at he
    rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs,dvd_abs,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero] at he
    push_cast at he
    exact he
  exact (h i hi).trans (h j hj).symm

theorem single_sum (N L δ k : ℕ) (hn : ∀ i ∈ Icc 1 L, δ + 2^i + 2^k < N) :
    SingleResidue L (fun i => N-δ-2^i-2^k) := by
  intro d _ i hi j hj hdi hdj
  have h (l : ℕ) (hl : l ∈ Icc 1 L) (hd : d ∈ (N-δ-2^l-2^k).divisors) :
      (2:ZMod d)^l = ((N-δ-2^k:ℕ):ZMod d) := by
    have he := (Nat.mem_divisors.mp hd).1
    rw [show N-δ-2^l-2^k=N-δ-2^k-2^l by omega] at he
    have he' := (Nat.modEq_iff_dvd' (show 2^l ≤ N-δ-2^k by have := hn l hl;omega)).mpr he
    rw [← ZMod.natCast_eq_natCast_iff] at he'
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using he'
  exact (h i hi hdi).trans (h j hj hdj).symm

end K3
end
end

/-! The Euler product in (3.1), truncated at the prime Y. The primes at
most b are already included in the residue law for the primorial. -/
noncomputable section
open Filter Finset
open scoped Classical Topology
namespace K3

def localLoss (b p : ℕ) : ℝ :=
  if p.Prime ∧ b < p then 1 / ((p : ℝ) - 1)^2 else 0

def baseline (b p : ℕ) := 1 - localLoss b p

def gain (b h p : ℕ) : ℝ :=
  if p.Prime ∧ b < p ∧ p ∣ h then 1 + 1 / ((p:ℝ)-2) else 1

theorem threshold_prime {b p : ℕ} (hb : 2 ≤ b) (hp : p.Prime) :
    ¬p ∣ 2 * primorialOdd b ↔ b < p := by
  constructor
  · intro h
    by_contra! hn
    by_cases h2 : p = 2
    · subst p; exact h (dvd_mul_right _ _)
    have hm : p ∈ (Icc 3 b).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := hp.two_le;omega,hn⟩,hp⟩
    exact h ((dvd_prod_of_mem (fun i : ℕ => i) hm).trans (dvd_mul_left _ _))
  · intro h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (by omega : 0 < p))
    exact avoid_new hb (by omega) hp

theorem euler_split {b : ℕ} (hb : 2 ≤ b) (h p : ℕ) :
    eulerFactor (2*primorialOdd b) h p = baseline b p * gain b h p := by
  by_cases hp : p.Prime
  · by_cases hlt : b < p
    · have hn : ¬p ∣ 2 * primorialOdd b := (threshold_prime hb hp).mpr hlt
      have ht : (2:ℝ) < p := by exact_mod_cast (show 2<p by omega)
      have he : ((p:ℝ)-1)/(p-2:ℝ) = 1+1/((p:ℝ)-2) := by
        field_simp
        ring
      simp [baseline, localLoss, gain, eulerFactor, hp, hn, hlt, he]
    · have hd : p ∣ 2 * primorialOdd b := by
        by_contra h
        exact hlt ((threshold_prime hb hp).mp h)
      simp [baseline,localLoss,gain,eulerFactor,hp,hd,hlt]
  · simp [eulerFactor,baseline,localLoss,gain,hp]

theorem loss_summable {b : ℕ} (hb : 2 ≤ b) : Summable (localLoss b) := by
  have h : Summable (fun p : ℕ => 1 / (p : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  apply Summable.of_nonneg_of_le (fun i => by unfold localLoss; split <;> positivity) _
    (h.mul_left 4)
  intro p
  unfold localLoss
  split
  next hgt =>
    have hp : (2:ℝ) < p := by exact_mod_cast (show 2<p by omega)
    have hn : 0 < (p:ℝ)-1 := by linarith
    have hr : 0 < (p:ℝ) := by linarith
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  next => positivity

theorem base_multi {b : ℕ} (hb : 2 ≤ b) : Multipliable (baseline b) := by
  change Multipliable (fun p => 1 - localLoss b p)
  simp only [sub_eq_add_neg]
  exact Real.multipliable_one_add_of_summable (loss_summable hb).neg

theorem gain_multi (b : ℕ) {h : ℕ} (hh : h ≠ 0) : Multipliable (gain b h) := by
  apply multipliable_of_ne_finset_one (s:=h.divisors)
  intro p hp
  have hn : ¬p ∣ h := fun he => hp (Nat.mem_divisors.mpr ⟨he,hh⟩)
  simp [gain,hn]

theorem partial_series {b h : ℕ} (hb : 2 ≤ b) (hh : h ≠ 0) :
    Tendsto (fun Y => prodQ b Y h) atTop (𝓝 (series (2*primorialOdd b) h)) := by
  have hm : Multipliable (eulerFactor (2*primorialOdd b) h) := by
    rw [show eulerFactor (2*primorialOdd b) h = fun p => baseline b p * gain b h p from
      funext (euler_split hb h)]
    exact (base_multi hb).mul (gain_multi b hh)
  rw [series, ite_eq_right hh]
  apply (hm.tendsto_prod_tprod_nat.comp (tendsto_add_atTop_nat 1)).congr'
  refine Eventually.of_forall fun Y => ?_
  simp only [Function.comp_def]
  symm
  apply prod_subset
  · exact fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hi).2)
  · intro p hp hnot
    have hle : ¬ b < p := fun he => hnot (mem_Ioc.mpr ⟨he,Nat.le_of_lt_succ (mem_range.mp hp)⟩)
    rw [euler_split hb]
    simp [gain,baseline,localLoss,hle]

def basePart (b Y : ℕ) := ∏ p ∈ Ioc b Y, baseline b p

theorem base_limit {b : ℕ} (hb : 2 ≤ b) :
    Tendsto (basePart b) atTop (𝓝 (∏' p, baseline b p)) := by
  apply ((base_multi hb).tendsto_prod_tprod_nat.comp (tendsto_add_atTop_nat 1)).congr'
  refine Eventually.of_forall fun Y => ?_
  simp only [Function.comp_def]
  symm
  apply prod_subset
  · exact fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hi).2)
  · intro p hp hnot
    have hle : ¬b < p := fun he => hnot (mem_Ioc.mpr ⟨he,Nat.le_of_lt_succ (mem_range.mp hp)⟩)
    simp [baseline,localLoss,hle]

theorem base_interval {b : ℕ} (hb : 2 ≤ b) (Y : ℕ) :
    0 ≤ basePart b Y ∧ basePart b Y ≤ 1 := by
  have hf (p : ℕ) (h : p ∈ Ioc b Y) : 0 ≤ baseline b p ∧ baseline b p ≤ 1 := by
    have hp : (2:ℝ)<p := by exact_mod_cast (show 2<p from lt_of_le_of_lt hb (mem_Ioc.mp h).1)
    have hn : 0 < (p:ℝ)-1 := by linarith
    unfold baseline localLoss
    split
    · refine ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr ?_), sub_le_self _ (by positivity)⟩
      nlinarith
    · norm_num
  exact ⟨prod_nonneg fun i h => (hf i h).1, prod_le_one₀ (fun i h => (hf i h).1)
      fun i h => (hf i h).2⟩

end K3

noncomputable section
open Finset Filter
open scoped Classical Topology
namespace K3

def bonus (b Y p : ℕ) : ℝ := if b < p ∧ p ≤ Y then 1/((p:ℝ)-2) else 0

def divPart (b Y d : ℕ) : ℝ :=
  if Orders.eligible d then ∏ p ∈ d.primeFactors, bonus b Y p else 0

def bonusMass (b Y h : ℕ) : ℝ := ∑ d ∈ h.divisors, divPart b Y d

theorem divPart_bounds (b Y d : ℕ) :
    0 ≤ divPart b Y d ∧ divPart b Y d ≤ Orders.hWeight d := by
  unfold divPart Orders.hWeight
  by_cases he : Orders.eligible d
  · rw [ite_eq_left he,ite_eq_left he]
    have h (p : ℕ) (hp : p ∈ d.primeFactors) :
        0 ≤ bonus b Y p ∧ bonus b Y p ≤ 1/((p:ℝ)-2) := by
      have ht : (2:ℝ) < p := by exact_mod_cast Orders.prime_gt_two_of_odd he.1 hp
      have hy := sub_pos.mpr ht
      unfold bonus
      split
      · exact ⟨by positivity,le_rfl⟩
      · exact ⟨le_rfl,by positivity⟩
    exact ⟨prod_nonneg fun p hp => (h _ hp).1,
      prod_le_prod₀ (fun p hp => (h _ hp).1) fun p hp => (h _ hp).2⟩
  · rw [ite_eq_right he,ite_eq_right he]
    exact ⟨le_rfl,le_rfl⟩

theorem divPart_stable {d Y Y' : ℕ} (b : ℕ) (hy : d ≤ Y) (hy' : d ≤ Y') :
    divPart b Y d = divPart b Y' d := by
  unfold divPart
  split
  · apply prod_congr rfl
    intro p hp
    have hd := Nat.le_of_dvd (Nat.pos_of_ne_zero ((Nat.mem_primeFactors.mp hp).2.2))
      (Nat.dvd_of_mem_primeFactors hp)
    simp [bonus,hd.trans hy,hd.trans hy']
  · rfl

theorem bonus_product (b Y h : ℕ) (hb : 2 ≤ b) (hh : h ≠ 0) :
    bonusMass b Y h = ∏ p ∈ Ioc b Y, gain b h p := by
  unfold bonusMass divPart
  rw [← sum_filter, Orders.sum_squarefree_divisors h hh]
  let J := (Ioc b Y).filter (fun p => p.Prime ∧ p ∣ h)
  have hs : J ⊆ h.primeFactors.filter (2 < ·) := by
    intro p hp
    obtain ⟨hh',h1,h2⟩ := mem_filter.mp hp
    have hv := mem_Ioc.mp hh'
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h1,h2,hh⟩,by omega⟩
  rw [← prod_subset hs (f:=fun p => 1 + bonus b Y p) (by
    intro p hp hn
    have ht : p ∈ h.primeFactors := (mem_filter.mp hp).1
    have hz : ¬(b < p ∧ p ≤ Y) :=
      fun h' => hn (mem_filter.mpr ⟨mem_Ioc.mpr h',Nat.prime_of_mem_primeFactors ht,
        Nat.dvd_of_mem_primeFactors ht⟩)
    simp [bonus,hz])]
  have hj : J ⊆ Ioc b Y := filter_subset _ _
  rw [← prod_subset hj (f:=gain b h) (by
    intro p hp hn
    have hl : ¬ (p.Prime ∧ b < p ∧ p ∣ h) := fun ha => hn
      (mem_filter.mpr ⟨hp,ha.1,ha.2.2⟩)
    simp only [gain,ite_eq_right hl])]
  apply prod_congr rfl
  intro p hp
  obtain ⟨hp,h1,h2⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hp
  simp [gain,bonus,h1,h2,ha,hb]

theorem prodQ_eq {b : ℕ} (hb : 2 ≤ b) (Y h : ℕ) (hh : h ≠ 0) :
    prodQ b Y h = basePart b Y * bonusMass b Y h := by
  unfold prodQ basePart
  simp_rw [euler_split hb]
  rw [prod_mul_distrib, bonus_product b Y h hb hh]

theorem series_eq {b : ℕ} (hb : 2 ≤ b) (h : ℕ) (hh : h ≠ 0) :
    series (2*primorialOdd b) h = (∏' p, baseline b p) * bonusMass b h h := by
  apply tendsto_nhds_unique (partial_series hb hh)
  apply ((base_limit hb).mul_const (bonusMass b h h)).congr'
  filter_upwards [eventually_ge_atTop h] with Y hy
  rw [prodQ_eq hb Y h hh]
  congr 1
  apply sum_congr rfl
  intro d hd
  have hdh := Nat.le_of_dvd (Nat.pos_of_ne_zero hh) (Nat.dvd_of_mem_divisors hd)
  exact divPart_stable b hdh (hdh.trans hy)

theorem bonus_bounds (b Y h : ℕ) :
    0 ≤ bonusMass b Y h ∧ bonusMass b Y h ≤ Orders.localMass h :=
  ⟨sum_nonneg fun d _ => (divPart_bounds b Y d).1,
   sum_le_sum fun d _ => (divPart_bounds b Y d).2⟩

theorem bonus_error (b Y h : ℕ) :
    |bonusMass b h h - bonusMass b Y h| ≤ largeDiv Y h := by
  unfold bonusMass largeDiv
  rw [← sum_sub_distrib,sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro d hd
  by_cases hy : Y < d
  · rw [ite_eq_left hy, abs_le]
    obtain ⟨a,b'⟩ := divPart_bounds b h d
    obtain ⟨c,d'⟩ := divPart_bounds b Y d
    constructor <;> linarith
  · rw [ite_eq_right hy,divPart_stable b (Nat.le_of_dvd (Nat.pos_of_ne_zero
        (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1) (le_of_not_gt hy),
        sub_self,abs_zero]

end K3

noncomputable section
open Filter Finset
open scoped Classical Topology
namespace K3

theorem base_bounds {b : ℕ} (hb : 2 ≤ b) :
    0 ≤ ∏' p, baseline b p ∧ ∏' p, baseline b p ≤ 1 :=
  ⟨ge_of_tendsto (base_limit hb) (Eventually.of_forall (fun Y => (base_interval hb Y).1)),
   le_of_tendsto (base_limit hb) (Eventually.of_forall (fun Y => (base_interval hb Y).2))⟩

theorem series_nonnegative {b : ℕ} (hb : 2 ≤ b) (h : ℕ) :
    0 ≤ series (2*primorialOdd b) h := by
  by_cases hh : h=0
  · simp [series,hh]
  rw [series_eq hb h hh]
  exact mul_nonneg (base_bounds hb).1 (bonus_bounds _ _ _).1

theorem prodQ_nonnegative {b : ℕ} (hb : 2 ≤ b) (Y h : ℕ) : 0 ≤ prodQ b Y h := by
  unfold prodQ
  apply prod_nonneg
  intro p hp
  rw [euler_split hb]
  have hpt : (2:ℝ) < p := by
    exact_mod_cast lt_of_le_of_lt hb (mem_Ioc.mp hp).1
  have hn := sub_pos.mpr hpt
  have h1 : 0 < (p:ℝ)-1 := by linarith
  unfold baseline localLoss gain
  refine mul_nonneg ?_ ?_
  · split
    · apply sub_nonneg.mpr
      apply (div_le_one (by positivity)).mpr
      nlinarith
    · norm_num
  · split <;> positivity

def defect (b Y h : ℕ) :=
  if h = 0 then (0:ℝ) else |series (2*primorialOdd b) h - prodQ b Y h|

theorem defect_positive (b Y h : ℕ) : 0 ≤ defect b Y h := by
  unfold defect
  split <;> simp

theorem defect_le {b : ℕ} (hb : 2 ≤ b) (Y h : ℕ) :
    defect b Y h ≤ |basePart b Y - ∏' p, baseline b p| * Orders.localMass h + largeDiv Y h := by
  have hmass : 0 ≤ Orders.localMass h := sum_nonneg fun _ _ => Orders.hWeight_nonneg _
  unfold defect
  split
  next hh => exact add_nonneg (mul_nonneg (abs_nonneg _) hmass) (largeDiv_nonneg _ _)
  next hh =>
    rw [series_eq hb h hh,prodQ_eq hb Y h hh]
    let a := ∏' p, baseline b p
    let v := basePart b Y
    let c := bonusMass b h h
    let d := bonusMass b Y h
    have hc : 0 ≤ c := (bonus_bounds b h h).1
    have hd : 0 ≤ v := (base_interval hb Y).1
    have hcd : |c-d| ≤ largeDiv Y h := bonus_error _ _ _
    calc
      |a*c-v*d| = |(a-v)*c+v*(c-d)| := by ring_nf
      _ ≤ |(a-v)*c|+|v*(c-d)| := abs_add_le _ _
      _ ≤ |v-a| * Orders.localMass h+largeDiv Y h := by
        rw [abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg hd,abs_sub_comm a v]
        exact add_le_add (mul_le_mul_of_nonneg_left (bonus_bounds _ _ _).2 (abs_nonneg _))
          ((mul_le_of_le_one_left (abs_nonneg _) (base_interval hb Y).2).trans hcd)

theorem mass_by_tail (J h : ℕ) :
    Orders.localMass h ≤ (∑ i ∈ range (J+1), Orders.hWeight i) + largeDiv J h := by
  have hp : h.divisors.filter (fun d => ¬J < d) ⊆ range (J+1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt (mem_filter.mp hi).2))
  rw [Orders.localMass,← sum_filter_add_sum_filter_not _ (fun d => J < d),add_comm]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg hp (fun i _ _ => Orders.hWeight_nonneg i)) le_rfl

theorem avg_mass_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ m : ℕ → ℕ, SingleResidue (length N) m →
       (∀ i ∈ Icc 1 (length N), m i ≤ N) →
       exAvg (length N) (fun i => Orders.localMass (m i)) ≤ K := by
  obtain ⟨J,h⟩ := uniform_largeDiv 1 (by norm_num)
  let A := ∑ d ∈ range (J+1), Orders.hWeight d
  have hA : 0 ≤ A := sum_nonneg fun d _ => Orders.hWeight_nonneg d
  refine ⟨A+1,by positivity,?_⟩
  filter_upwards [h J le_rfl,length_pos] with N hN hL
  intro m hs hm
  have h1 : exAvg (length N) (fun i => Orders.localMass (m i)) ≤
      exAvg (length N) (fun i => A + largeDiv J (m i)) :=
    exAvg_mono fun i _ => mass_by_tail J (m i)
  rw [exAvg_add,exAvg_const _ _ hL] at h1
  exact h1.trans (add_le_add le_rfl (hN m hs hm))

theorem uniform_defect {b : ℕ} (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y : ℕ, b ≤ Y ∧ ∀ᶠ N : ℕ in atTop, ∀ m : ℕ → ℕ, SingleResidue (length N) m →
     (∀ i ∈ Icc 1 (length N), m i ≤ N) →
     exAvg (length N) (fun i => defect b Y (m i)) ≤ ε := by
  obtain ⟨K,hK,hU⟩ := avg_mass_bound
  obtain ⟨J,hJ⟩ := uniform_largeDiv (ε/2) (by positivity)
  have ht := (Metric.tendsto_nhds.mp (base_limit hb)) (ε/2/K) (by positivity)
  obtain ⟨Y, hv, hbY, hjY⟩ := (ht.and ((eventually_ge_atTop b).and
    (eventually_ge_atTop J))).exists
  rw [Real.dist_eq, lt_div_iff₀ hK] at hv
  refine ⟨Y,hbY,?_⟩
  filter_upwards [hU,hJ Y hjY] with N h1 h2
  intro m hs hm
  have hh := exAvg_mono (L:=length N)
    (f:=fun i => defect b Y (m i))
    (g:=fun i => |basePart b Y - ∏' p, baseline b p| * Orders.localMass (m i) + largeDiv Y (m i))
    (fun i _ => defect_le hb Y (m i))
  rw [exAvg_add,exAvg_mul] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left (h1 m hs hm)
    (abs_nonneg (basePart b Y - ∏' p, baseline b p)), hv,h2 m hs hm]

end K3
end
end
end

/-! Passage from conditional moments on a finite primorial to the full
singular series, including the diagonal omission in the difference case. -/
noncomputable section
open Filter Finset
open scoped Topology
namespace K3

def localCap (q : ℕ) : ℝ := ((0.03465:ℝ)⁻¹ * kappa q)^2

theorem cap_pos (q : ℕ) [NeZero q] : 0 < localCap q := by
  have hp := kappa_pos q
  unfold localCap
  positivity

theorem localShift_bound (q : ℕ) [NeZero q] (j : ℕ) (x : ZMod q) :
    0 ≤ localShift q j x ∧ localShift q j x ≤ (0.03465:ℝ)⁻¹ * kappa q := by
  have hd := density_nonneg q x
  have hk := kappa_pos q
  have h0 : 0 ≤ w0 q x := by unfold w0; positivity
  have h1 : w0 q x ≤ (0.03465:ℝ)⁻¹ := by
    rw [← one_div (0.03465:ℝ)]
    exact one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_left hd)
  have hr : rho q j x ≤ kappa q := by
    rw [rho_good]
    unfold good
    split
    · rw [mul_one]
    · rw [mul_zero]; exact hk.le
  exact ⟨mul_nonneg h0 (rho_nonneg _ _ _),
    mul_le_mul h1 hr (rho_nonneg _ _ _) (by positivity)⟩

theorem localFactor_bounds (q : ℕ) [NeZero q] (i j : ℕ) (f : ZMod q → ZMod q) :
    0 ≤ average q (fun x => localShift q i x * localShift q j (f x)) ∧
    average q (fun x => localShift q i x * localShift q j (f x)) ≤ localCap q := by
  constructor
  · refine (avg_const q 0).symm.le.trans (avg_mono ?_)
    intro x
    exact mul_nonneg (localShift_bound _ _ _).1 (localShift_bound _ _ _).1
  · refine le_trans (avg_mono ?_) (avg_const q (localCap q)).le
    intro x
    obtain ⟨hu,hv⟩ := localShift_bound q i x
    obtain ⟨hx,hy⟩ := localShift_bound q j (f x)
    rw [localCap,sq]
    exact mul_le_mul hv hy hx (hu.trans hv)

theorem refD_nonneg {b : ℕ} (hb : 2 ≤ b) (i j : ℕ) :
    0 ≤ refD (primorialOdd b) i j := by
  unfold refD
  split
  · exact le_rfl
  · exact mul_nonneg (series_nonnegative hb _) (localFactor_bounds _ i j id).1

theorem refD_approx {b : ℕ} (hb : 2 ≤ b) (Y i j : ℕ) :
    refD (primorialOdd b) i j - approxD b Y i j ≤
      localCap (primorialOdd b)*defect b Y (difPower i j) := by
  let q := primorialOdd b
  have hw := localFactor_bounds q i j id
  by_cases he : i=j
  · subst j
    rw [refD_eq, zero_sub]
    exact (neg_nonpos.mpr (mul_nonneg (prodQ_nonnegative hb _ _) hw.1)).trans
      (mul_nonneg (cap_pos q).le (defect_positive _ _ _))
  have hn : difPower i j ≠ 0 := by
    intro hz
    have he' : (2:ℤ)^i = 2^j := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)
    exact he (Nat.pow_right_injective (by decide : 2 ≤ 2) (by exact_mod_cast he'))
  rw [refD,ite_eq_right he,approxD,← sub_mul,defect,ite_eq_right hn,mul_comm (localCap _)]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) hw.1 |>.trans
    (mul_le_mul_of_nonneg_left hw.2 (abs_nonneg _))

theorem refS_approx (b Y N δ i j : ℕ) (hn : δ + 2^i + 2^j < N) :
    |refS N (primorialOdd b) δ i j - approxS b Y N δ i j| ≤
        localCap (primorialOdd b) * defect b Y (N-δ-2^i-2^j) := by
  have hw := localFactor_bounds (primorialOdd b) i j
    (fun x => (N:ZMod (primorialOdd b)) - δ - x)
  have hh : N-δ-2^i-2^j ≠ 0 := by omega
  rw [refS,approxS,← sub_mul,abs_mul,abs_of_nonneg hw.1,defect,ite_eq_right hh,
     mul_comm (localCap _)]
  exact mul_le_mul_of_nonneg_left hw.2 (abs_nonneg _)

theorem exPair_comm (L : ℕ) (f : ℕ → ℕ → ℝ) :
    exPair L f = exPair L (fun i j => f j i) := by
  unfold exPair exAvg
  simp only [← sum_div]
  rw [sum_comm]

theorem exPair_column {L : ℕ} (hL : 0 < L) (f : ℕ → ℕ → ℝ)
    (ε : ℝ) (h : ∀ j ∈ Icc 1 L, exAvg L (fun i => f i j) ≤ ε) :
    exPair L f ≤ ε := by
  rw [exPair_comm]
  exact (exAvg_mono h).trans (exAvg_const L ε hL).le

theorem diff_power_le (N : ℕ) (hn : 3*2^length N < N) {i j : ℕ}
    (hi : i ∈ Icc 1 (length N)) (hj : j ∈ Icc 1 (length N)) : difPower i j ≤ N := by
  have h1 := Nat.pow_le_pow_right (by decide : 0<2) (mem_Icc.mp hi).2
  have h2 := Nat.pow_le_pow_right (by decide : 0<2) (mem_Icc.mp hj).2
  rw [difPower,show (2:ℤ)^i = ((2^i:ℕ):ℤ) by simp,show (2:ℤ)^j = ((2^j:ℕ):ℤ) by simp]
  rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
  have hi0 := Int.natCast_nonneg (2^i)
  have hj0 := Int.natCast_nonneg (2^j)
  constructor <;> omega

/-- If the order tail in Appendix B is at most τ₀, the averaged
off-diagonal density is at most A₂+o(1). -/
theorem difference_law {b : ℕ} (hb : 2 ≤ b) (hc : OrderBound b) :
    Asymp (fun N ε => DifferenceAt N (primorialOdd b) ε) := by
  intro ε hε
  let q := primorialOdd b
  let K := localCap q
  have hK : 0 < K := cap_pos q
  have he : 0 < ε/2 := by positivity
  obtain ⟨Y,hY,hy⟩ := uniform_defect hb (ε/2/K) (by positivity)
  have hd := complete_difference hb hY hc _ he
  unfold EventuallyEven
  filter_upwards [hy,hd,three_small,length_pos] with N hu hv hn hL _
  have h1 : mainD N q - exPair (length N) (approxD b Y) ≤ ε/2 := by
    rw [mainD,← exPair_sub]
    apply exPair_column hL
    intro j hj
    have hj' := hu (fun i => difPower i j) (single_diff _ j)
      (fun i hi => diff_power_le N hn hi hj)
    have hm := exAvg_mono (L:=length N)
      (f:=fun i => refD q i j - approxD b Y i j)
      (g:=fun i => K * defect b Y (difPower i j))
      (fun i _ => refD_approx hb Y i j)
    rw [exAvg_mul] at hm
    exact hm.trans (by rw [mul_comm];exact (le_div_iff₀ hK).mp hj')
  unfold DifferenceAt
  change mainD N q ≤ offDiag (primorialOdd b) + ε
  linarith only [h1,hv]

theorem reflection_law {b : ℕ} (hb : 2 ≤ b) (hc : OrderBound b) :
    Asymp (fun N ε => ReflectionAt N (primorialOdd b) ε) := by
  intro ε hε
  let q := primorialOdd b
  let K := localCap q
  have hK : 0 < K := cap_pos q
  have he : 0 < ε/2 := by positivity
  obtain ⟨Y,hY,hy⟩ := uniform_defect hb (ε/2/K) (by positivity)
  have hd := complete_sum hb hY hc _ he
  unfold EventuallyEven
  filter_upwards [hy,hd,three_small,length_pos] with N hu hv hn hL _
  intro δ hδ
  let g := fun i j => K * defect b Y (N-δ-2^i-2^j)
  have hg : exPair (length N) g ≤ ε/2 := by
    apply exPair_column hL
    intro j hj
    have hs := single_sum N (length N) δ j (fun i hi => shifts_range _ _ _ _ hn hδ hi hj)
    have h := hu (fun i => N-δ-2^i-2^j) hs
      (fun i _ => (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    unfold g
    rw [exAvg_mul,mul_comm]
    exact (le_div_iff₀ hK).mp h
  have ha (i : ℕ) (hi : i ∈ Icc 1 (length N)) (j : ℕ) (hj : j ∈ Icc 1 (length N)) :
      |refS N q δ i j - approxS b Y N δ i j| ≤ g i j :=
    refS_approx _ _ _ _ _ _ (shifts_range _ _ _ _ hn hδ hi hj)
  have h1 : mainS N q δ - exPair (length N) (approxS b Y N δ) ≤ ε/2 := by
    rw [mainS,← exPair_sub]
    exact (exPair_mono (fun i hi j hj => (abs_le.mp (ha i hi j hj)).2)).trans hg
  have h2 : exPair (length N) (approxS b Y N δ) - mainS N q δ ≤ ε/2 := by
    rw [mainS,← exPair_sub]
    refine (exPair_mono ?_).trans hg
    intro i hi j hj
    linarith only [(abs_le.mp (ha i hi j hj)).1]
  obtain ⟨hl,hr⟩ := hv δ hδ
  dsimp only [q] at h1 h2
  constructor <;> linarith only [h1,h2,hl,hr]

end K3
end
