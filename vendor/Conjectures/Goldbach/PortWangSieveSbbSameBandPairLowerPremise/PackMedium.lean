import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.PackExpansion
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MoveFinal

/- PackContract -/
section

/-!
Two representations of the right-hand weight. Adapted from
WeakChenLi2026S2SieveLower.Packet and RoughSemiprimeJointTenth.WeightedDistribution
(goldbach-proofs, af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0).
The first representation uses the entire dyadic interval and the identity.
The other keeps the squarefree factor separate.
-/

open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Filter
open JointTenth.Variance (Physical Scale Mixed)
open Wang2.Pack (Weight Small Capped Unit Rough Thin Atom Active Tight left right
  keep keep_ne mul_lengths mul_item mul_eval product_range pos Index)
open scoped Classical
noncomputable section

namespace BB.Pack
variable {f a b : Weight} {H J L M N P Q R : ℕ} {ν : ℝ} {α β : ℕ → ℝ}

lemma Packet.bounds (h : Packet H L J ν f a b) :
    Small (Index J) f ∧ Unit L f ∧ Small (Index J) (a*b) ∧
    Unit L (a*b) ∧ Rough H (a*b) := by
  obtain ⟨_,_,_,_,hs,hu,_,_,ha,hb,_⟩ := h.sizes
  exact ⟨hs.increase (by unfold Index; omega), hu,
    (ha.small.times hb.small).increase (by unfold Index; omega),
    ha.unit.times hb.unit, ha.rough.times hb.rough⟩

lemma Packet.cap [R6Large H] (h : Packet H L J ν f a b) :
    Capped H (ν - 0.00001) f ∧ Capped H (0.59497 - ν) (a*b) := by
  obtain ⟨_,_,_,z,_,_,hf,_,ha,hb,_⟩ := h.sizes
  exact ⟨fun _ he => (hf _ he).raise (by linarith only [z.small]),
    fun _ he => ((ha.cap.times hb.cap) _ he).raise z.span⟩

lemma Packet.total [R6Large H] (h : Packet H L J ν f a b)
    (i j : ℕ) (hi : f i ≠ 0) (hj : (a*b) j ≠ 0) : i*j ≤ H := by
  have ht := (h.cap.1 _ hi).times (h.cap.2 _ hj)
  rw [← Nat.cast_mul] at ht
  exact Wang2.Rates.le_nat ht (by linarith)

private lemma full_shape (h : Small J f) (hr : Rough H f) (R : ℕ) :
    Nonempty (Rates.Shape H J R R 1 (right f)) := by
  let c := keep (fun n => n ∈ Ico R (2*R)) f
  refine ⟨⟨c,⇑(1 : Weight),h.keep_on _,?_,hr.keep_on _,?_,?_,?_,?_⟩⟩
  · intro n
    by_cases hn : n = 1
    · simp [hn]
    rw [ArithmeticFunction.one_apply_ne hn,abs_zero]; positivity
  · intro n hn
    have he : n = 1 := by
      by_contra hne
      exact hn (ArithmeticFunction.one_apply_ne hne)
    rw [he]
    exact ⟨by decide,by simp [roughMask_apply,Nat.not_prime_one]⟩
  · exact fun _ hn => mem_Ico.mp (keep_ne hn).1
  · intro n hn
    have he : n = 1 := by
      by_contra hne
      exact hn (ArithmeticFunction.one_apply_ne hne)
    rw [he]; norm_num
  · intro r hr'
    have hm : r ∈ Ico R (2*R) := (mem_filter.mp (mem_filter.mp hr').1).1
    rw [← mul_eval,mul_one]
    have hcr : c r = f r := ite_eq_left hm
    rw [right,hcr]

private lemma fit_scale [R6Large H] {A K : ℕ} (h : Rates.Fit H M N Q R A K)
    (hp : Physical H P M N β α)
    (hP : 4*(Real.log H)^P ≤ (H:ℝ)^r6ι) : Scale H N Q 1 R ∧ Mixed H M Q 1 R := by
  have hq := r6_up (H:=H) h.qp
  have hr := r6_up (H:=H) h.rp
  have hn := h.np
  have he : Real.log N / Real.log H < 4399/10000 := by
    change r6Log H N < _; linarith only [h.nhi]
  have he' : r4ZeroE H N = 1 := ite_eq_left he
  have h₂ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hm : (H:ℝ)^(1-r6Log H N-r6ι) ≤ M := by
    rw [Real.rpow_sub r6_pos,Real.rpow_sub r6_pos,Real.rpow_one,r6_log_eq hn]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos r6_pos _)).mpr
    apply (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr
    exact hp.lower.trans (by
      rw [show 4*(M:ℝ)*N*(Real.log H)^P = M*(4*(Real.log H)^P)*N by ring]
      gcongr)
  refine ⟨⟨h.qp,one_pos,h.rp,rfl,?_,?_,he,?_⟩,?_⟩
  · exact_mod_cast ((h₂.times hr).raise (b:=1)
      (by unfold r6ι;linarith only [h.nlo,h.total])).le.trans_eq (Real.rpow_one _)
  · exact_mod_cast ((h₂.times hq).raise (b:=r6Log H N)
      (by unfold r6ι;linarith only [h.qhi])).le.trans_eq (r6_log_eq h.np)
  · rw [he',mul_one,mul_one]
    exact ((hq.times (r6_exact H (1/1000000))).raise (b:=r6Log H N)
      (by linarith only [h.qhi])).le.trans_eq (r6_log_eq h.np)
  · have h₈ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
    have hx := (r6_exact H (2*r6η)).times ((h₈.times hq).times hr)
    unfold Mixed
    rw [mul_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact (hx.raise (b:=1-r6Log H N-r6ι)
      (by unfold r6η r6ι;linarith only [h.qhi,h.total,h.nhi])).le.trans hm

lemma Packet.contract [R6Large H] (h : Packet H L J (r6Log H N) f a b)
    (hn : middle H N) (hp : Physical H P M N β α)
    (hml : H ≤ 10000000*M*N) (hP : 4*(Real.log H)^P ≤ (H:ℝ)^r6ι)
    {i j : ℕ} (hi : i ∈ qBand L Q) (hq : f i ≠ 0) (hj : j ∈ r4Rs H R) (hr : (a*b) j ≠ 0) :
    Scale H N Q 1 R ∧ Mixed H M Q 1 R ∧ Rates.Contract H (Index J) M N Q R (right (a*b)) := by
  obtain ⟨q,u,d,z,_,_,_,hl,ha,hb,hs⟩ := h.sizes
  have hi' := mem_Ico.mp (mem_filter.mp (mem_filter.mp hi).1).1
  have hj' := mem_Ico.mp (mem_filter.mp (mem_filter.mp hj).1).1
  have hpq : 0 < Q := by have := hi'.2;omega
  have hpr : 0 < R := by have := hj'.2;omega
  obtain ⟨m,n,_,h₁,h₂⟩ := mul_item hr
  obtain ⟨A,hA,h₃,ha'⟩ := ha.thin.tight.box ⟨m,h₁⟩
  obtain ⟨K,hK,h₄,hb'⟩ := hb.thin.tight.box ⟨n,h₂⟩
  have had := mul_lengths ha' hb' hj hr
  have hlogA := r6_exp_le ((r6_log_eq hA).le.trans (ha.cap _ h₃).le)
  have hlogK := r6_exp_le ((r6_log_eq hK).le.trans (hb.cap _ h₄).le)
  have hlogR := r6_exp_le ((r6_log_eq hpr).le.trans ((Nat.cast_le.mpr hj'.1).trans
    (h.cap.2 _ hr).le))
  have hlogQ := r6_exp_le ((r6_log_eq hpq).le.trans ((Nat.cast_le.mpr hi'.1).trans
    (h.cap.1 _ hq).le))
  have hq' : q-1/100000 ≤ r6ι+r6Log H Q := by
    have htwo := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
    exact r6_exp_le ((hl i hq).trans ((show (i:ℝ) ≤ 2*Q by exact_mod_cast hi'.2.le).trans
      (htwo.times (r6_up hpq)).le))
  have hfit : Rates.Fit H M N Q R A K := by
    have hmin := hp.short
    have ht := (product_range (H:=H) hA hK hpr had).1
    refine ⟨by have := hp.order; omega, by omega, hpq,hpr,hA,hK,hml,hp.upper,had,hn.1,hn.2,
      by linarith only [hlogQ], by linarith only [hlogR], ?_, ?_⟩
    · unfold r6ι at ht
      linarith only [ht,z.near,hlogA,hlogK]
    · unfold r6ι at hq'
      linarith only [z.dual,hlogK,hq']
  have hcost := fit_scale hfit hp hP
  have hind : J ≤ Index J := by unfold Index; omega
  refine ⟨hcost.1,hcost.2,A,K,hfit,full_shape h.bounds.2.2.1 h.bounds.2.2.2.2 R,
    ⟨a,b,ha.small.increase hind,hb.small.increase hind,ha.rough,hb.rough,ha',hb',?_⟩,hs⟩
  intro r _
  rw [right,mul_eval]

end BB.Pack
end

end

/- PackMedium -/
section

/-!
Distribution on the middle range. Adapted from
WeakChenLi2026S2SieveLower.Packet, WeakChenLi2026S2SieveLower.WeightedDistribution,
and RoughSemiprimeJointTenth.WeightedDistribution (goldbach-proofs,
af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0).
The two sliced factors need only a quadratic partition cost. We retain
the original cubic budget to share the logarithmic estimates.
-/

open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open JointTenth.Variance (Physical Budget)
open Wang2.Pack (Weight Small Capped Unit assess Index price pay loss save absorb
  part clean clean_apply clean_mul clean_unit slice sliced slabs both_slices keep_ne
  sum_scales physical_eq sum_charge witnesses norm_part left right)
open scoped Classical
noncomputable section
namespace BB.Pack

lemma Packet.sum {k J L : ℕ} {ν : ℝ} {f b c : Weight} {p : ℕ → ℝ}
    [R6Large (2^k)] (he : Even L) (h : Packet (2^k) L J ν f b c) :
    assess (2^k) (f*(b*c)) p =
      ∑ Q ∈ Wang2.Pack.scales k, ∑ R ∈ Wang2.Pack.scales k, part (2^k) L Q R f (b*c) p :=
  sum_scales he h.bounds.2.1 h.bounds.2.2.2.1 h.bounds.2.2.2.2 h.total

theorem packet_estimate (hGood : BB.Move.GoodPay BB.Rates.Contract) (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
      ∀ (M N : ℕ) (B A : Weight), Physical H P M N B A → Inside L B A →
      ShortUnits L A → H ≤ 10000000*M*N → (∀ n, A n ≠ 0 → 2002*M*n ≤ 1000*L) →
      Budget (Index J) (price J a) H N A → middle H N →
      ∀ f b c : Weight, Packet H L J (r6Log H N) f b c →
      |assess H (f*(b*c)) (fun i => hbCentered L i (B*A))| ≤ (H:ℝ)/(Real.log H)^a := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually r6_large,Move.distributed hGood (Index J) P (a+4),r4_log_budget a,
    hu.eventually (abl_eventually_logPower_mul_le_rpow P (C := 4) (by norm_num) r6_ιpos)]
    with k hh hdist hlog hP H L he hlo hup M N B A hp hi hu' hml hscale ha hN f b c pkt
  have : R6Large H := hh
  have hl : 0 < Real.log H := Real.log_pos this.large
  rw [physical_eq he hlo hp hi hu',pkt.sum he]
  let C := (H:ℝ)/(Real.log H)^(a+4)
  have hc : 0 ≤ C := by unfold C; positivity
  refine (sum_charge hc _ ?_).trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by simp : (1:ℝ) ≤ (k:ℝ)+1) (by decide : 2 ≤ 3)) hc).trans
      (hlog.trans (half_le_self (by positivity))))
  intro Q R
  by_cases hz : part (2^k) L Q R f (b*c) (r4Rect L M N B A) = 0
  · simpa only [hz,abs_zero] using hc
  obtain ⟨i,hi',j,hj,hq,hr⟩ := witnesses hz
  obtain ⟨hsc,hm,hct⟩ := pkt.contract hN hp hml hP hi' hq hj hr
  rw [norm_part]
  exact hdist L he hlo hup M N B A hp hi hu' hscale ha Q 1 R hsc hm
    (left f) (right (b*c)) (pkt.bounds.1.leftBound Q H)
    (pkt.bounds.2.2.1.rightBound R H) pkt.bounds.2.2.2.1.rightUnits hct

variable {k J L : ℕ} {C ν D : ℝ} {p : ℕ → ℝ} {w : Weight}

def Tested (k L J : ℕ) (ν : ℝ) (p : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ f a b : Weight, Packet (2^k) L J ν f a b →
    |assess (2^k) (f*(a*b)) p| ≤ C

lemma Tested.simple (h : Tested k L J ν p C) (hc : 0 ≤ C) (hw : Simple k J ν w) :
    |assess (2^k) (clean L w) p| ≤ ((k:ℝ)*4+1)^3*C := by
  obtain ⟨f,a,b,q,u,d,hl,hf,ha,hb,hq,hlo,hu,hd,hra,hrb,hs,rfl⟩ := hw
  rw [clean_mul,clean_mul,both_slices]
  have he (i j : ℕ) := h (clean L f) (slice i (clean L a)) (slice j (clean L b))
    ⟨q,u,d,hl,hf.keep_on _,clean_unit _ _,hq.keep_on _,
      fun n hn => hlo n (keep_ne hn).2,sliced ha hu hra _ _,sliced hb hd hrb _ _,
      fun n hn => hs n (keep_ne (keep_ne hn).2).2⟩
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => he i j)).trans ?_)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,slabs,card_range,← mul_assoc,← sq]
  push_cast
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) (by decide : 2 ≤ 3)) hc

lemma Tested.transfer (h : Tested k L J ν p C) (hc : 0 ≤ C)
    (hw : Expansion k J ν w D) (hu : Unit L w) :
    |assess (2^k) w p| ≤ D*(((k:ℝ)*4+1)^3*C) := by
  obtain ⟨n,b,A,hb,hA,he⟩ := hw
  have hsum (d : ℕ) : w d = ∑ i, b i * clean L (A i) d := by
    by_cases hd : L.Coprime d
    · simpa only [clean_apply,ite_eq_left hd] using he d
    simp [clean_apply,hd,not_not.mp (mt (hu _) hd)]
  have heq : assess (2^k) w p = ∑ i, b i * assess (2^k) (clean L (A i)) p := by
    simp_rw [assess,hsum,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [heq]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => ?_)).trans
    ((sum_mul (s:=univ) (f:=fun i => |b i|) (a:=((k:ℝ)*4+1)^3*C)).ge.trans
    (mul_le_mul_of_nonneg_right hb (by positivity))))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h.simple hc (hA i)) (abs_nonneg _)

theorem medium (hGood : BB.Move.GoodPay BB.Rates.Contract) (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
      ∀ (M N : ℕ) (B A : Weight), Physical H P M N B A → Inside L B A →
      ShortUnits L A → H ≤ 10000000*M*N → (∀ n, A n ≠ 0 → 2002*M*n ≤ 1000*L) →
      Budget (Index J) (pay J a) H N A → middle H N →
      ∀ w : Weight, Ready k L J w →
      |assess H w (fun i => hbCentered L i (B*A))| ≤ save H a := by
  filter_upwards [packet_estimate hGood J P (loss J a),absorb J a,
    eventually_ge_atTop 1] with k hp ha hk H L he hl hu M N B A hB hi hU hml hscale hc hN w hw
  have ht : Tested k L J (r6Log H N) (fun i => hbCentered L i (B*A)) (save H (loss J a)) :=
    hp L he hl hu M N B A hB hi hU hml hscale hc hN
  have hlog : 0 < Real.log H := Real.log_pos (by
    exact_mod_cast (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : k ≠ 0)))
  exact (ht.transfer (by unfold save;positivity) (hw.expands _ hN.1 hN.2) hw.unit).trans ha

end BB.Pack
end

end
