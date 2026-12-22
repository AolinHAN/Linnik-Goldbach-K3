import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrBadFiber
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrTailMoment

/-!
Bad sharp pairs with a large common prime.
Adapted from RoughSemiprimeJointTenth/MovingResidue.lean and
logtrusoul's Dyadic2kLitHighModulusGhClosure/Part018.lean in
goldbach-proofs (Apache-2.0). Both signs of the shift are admitted.
-/
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (Weight)
open scoped Classical
namespace MR
namespace Sharp

variable {ε : ℝ} {H M N Q R A K a b m n v : ℕ} {x : Shell}
    {B α : Weight} {S : Finset ℕ} {w : Rows}

private def primes (x : Shell) (m n : ℕ) :=
  n.primeFactors ∪ (shift x (m*n)).primeFactors

private def common (H : ℕ) (x : Shell) (b m n v : ℕ) : Prop :=
  b ∣ shift x (m*n) ∧ b ∣ shift x (m*v) ∧
    ∃ p ∈ primes x m n, p ∈ primes x m v ∧ ablRoughPrimeBound H < p ∧ v ≡ n [MOD b*p]

private theorem common_symm (H : ℕ) (x : Shell) (b m n v : ℕ) :
    common H x b m n v ↔ common H x b m v n := by
  constructor <;> rintro ⟨hu,hv,p,ha,hb,hc,hd⟩ <;>
    exact ⟨hv,hu,p,hb,ha,hc,hd.symm⟩

private theorem common_support (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w) (hb : b ∈ S)
    (F : ℕ → ℕ → ℂ) :
    Supports H M N R b x α (w b) F (fun u z => ¬ r5IsGood u z) (common H x b) := by
  intro m _ n hn v hv r hr' s hs hw' _ he hf _ hbad
  have h₁ := shift_dvd hx hr hp hw hb hr' he
  have h₂ := shift_dvd hx hr hp hw hb hs hf
  refine ⟨(dvd_mul_right _ _).trans h₁,(dvd_mul_right _ _).trans h₂,?_⟩
  by_cases h : n.Coprime v
  · have hne : r.gcd s ≠ 1 := fun hc => hbad ⟨h,hc⟩
    obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd hne
    have hpr := hd.trans (Nat.gcd_dvd_left r s)
    have hps := hd.trans (Nat.gcd_dvd_right r s)
    have hcp := (hw.unit b hb).mul_right (Nat.Coprime.of_dvd_right hpr (hw.right b hb 1 r hw'))
    have h₃ := r5_bad_cancel hcp (he.of_dvd (Nat.mul_dvd_mul_left _ hpr))
      (hf.of_dvd (Nat.mul_dvd_mul_left _ hps))
    exact ⟨p,mem_union_right _ (Nat.mem_primeFactors.mpr
        ⟨hp',hpr.trans ((dvd_mul_left _ _).trans h₁),(shift_pos hr m hn).ne'⟩),
      mem_union_right _ (Nat.mem_primeFactors.mpr
        ⟨hp',hps.trans ((dvd_mul_left _ _).trans h₂),(shift_pos hr m hv).ne'⟩),
      r5_large_prime hr' hp' hpr,h₃⟩
  · obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd (show n.gcd v ≠ 1 from h)
    have hpn := hd.trans (Nat.gcd_dvd_left n v)
    have hpv := hd.trans (Nat.gcd_dvd_right n v)
    have hn₀ := (mem_Ioc.mp (mem_filter.mp hn).1).1
    have hv₀ := (mem_Ioc.mp (mem_filter.mp hv).1).1
    have hmn : m*n ≡ x.J [MOD b] := he.of_dvd (dvd_mul_right _ _)
    have hmv : m*v ≡ x.J [MOD b] := hf.of_dvd (dvd_mul_right _ _)
    have hc : (m*n).Coprime b := hmn.gcd_eq.trans (hw.unit b hb).gcd_eq_one
    have hcp := Nat.Coprime.of_dvd_left hpn (Nat.coprime_mul_iff_left.mp hc).2
    have hvn := (Nat.modEq_zero_iff_dvd.mpr hpv).trans (Nat.modEq_zero_iff_dvd.mpr hpn).symm
    exact ⟨p,mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp',hpn,by omega⟩),
      mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp',hpv,by omega⟩),
      jt_bad_nt hr.phys (mem_filter.mp hn).2 p hp' hpn,
      (Nat.modEq_and_modEq_iff_modEq_mul hcp.symm).mp
        ⟨r5_bad_cancel (hw.unit b hb) hmn hmv,hvn⟩⟩

private theorem common_pairs (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w) (hb : b ∈ S) :
    ‖r5Pairs H N R b 1 1 α (w b) (badSK x.J M b)‖ ≤
    ∑ m ∈ r5MS M, ∑ n ∈ r5BadNs N α, ∑ v ∈ r5BadNs N α,
      if common H x b m n v then U H x m n * U H x m v else 0 := by
  let F (_n m : ℕ) := (BB.Move.weight M m : ℂ)
  have hF : ∀ n ∈ Ioc N (2*N), ∀ m ∈ r5MS M, ‖F n m‖ ≤ 1 := by
    intro n _ m _
    unfold F
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (BB.Move.weight_nonneg M m)]
    exact (BB.Move.GReal_mem_unit _).2
  have he : badSK x.J M b = fun u z => if ¬r5IsGood u z then
      ∑ m ∈ r5MS M, F u.1 m * (r5S x.J b m u * star (r5S x.J b m z)) else 0 := by
    funext u z
    unfold badSK
    rw [ite_not]
  rw [he]
  exact fiber_of_support hx hr hp hw hb hF (common_support hx hr hp hw hb F)

private def OmegaBudget (H a : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ H^2 →
    (j.primeFactors.card:ℝ) / ablRoughPrimeBound H ≤ ((Real.log H)^a)⁻¹

private theorem prime_budget (h : R5BadScale H N Q 1 R a) (hω : OmegaBudget H a) {j : ℕ}
    (hj : 0 < j) (hjH : j ≤ H^2) (hb : r5Y H N Q 1 ≤ b) :
    ((j.primeFactors.card * (N / (b*(ablRoughPrimeBound H+1)) + 1):ℕ):ℝ) ≤
      (2*N/(r5Y H N Q 1:ℝ))*((Real.log H)^a)⁻¹ := by
  have hf := r5_bad_floor (Nat.mul_pos h.hY h.hz)
    (Nat.mul_le_mul hb (Nat.le_succ _)) h.width
  rw [Nat.cast_mul] at hf ⊢
  refine (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hω j hj hjH) (by positivity))
  exact le_of_eq (by ring)

private theorem common_card (hx : Site ε H x) (hH : 12 ≤ H) (hr : Rect H M N x B α)
    (h : R5BadScale H N Q 1 R a) (hω : OmegaBudget H a) (hb : r5Y H N Q 1 ≤ b)
    (hm : m ∈ r5MS M) (n : ℕ) (hn : n ∈ r5BadNs N α) :
    (((r5BadNs N α).filter (common H x b m n)).card:ℝ) ≤
      if b ∣ shift x (m*n) then 4*N/(r5Y H N Q 1:ℝ)*((Real.log H)^a)⁻¹ else 0 := by
  split
  case isFalse =>
    rename_i he
    have hz : (r5BadNs N α).filter (common H x b m n) = ∅ :=
      eq_empty_of_forall_notMem fun v hv => he (mem_filter.mp hv).2.1
    rw [hz,card_empty,Nat.cast_zero]
  let z := ablRoughPrimeBound H
  let D := primes x m n
  let T (p : ℕ) := (Ioc N (2*N)).filter fun v => z < p ∧ v ≡ n [MOD b*p]
  have hsub : (r5BadNs N α).filter (common H x b m n) ⊆ D.biUnion T := by
    intro v hv
    obtain ⟨hv,_,_,p,ht,_,hz,heq⟩ := mem_filter.mp hv
    exact mem_biUnion.mpr ⟨p,ht,mem_filter.mpr ⟨(mem_filter.mp hv).1,hz,heq⟩⟩
  have hT : (D.biUnion T).card ≤ D.card * (N / (b*(z+1)) + 1) := by
    refine card_biUnion_le.trans ?_
    refine le_trans (b := ∑ _ ∈ D, (N / (b*(z+1)) + 1)) ?_ (by simp)
    refine sum_le_sum fun p _ => ?_
    by_cases hz : z < p
    · have hf := abl_card_modEq_fiber_interval_le (c := b*p) (T p)
        ((filter_subset _ _).trans (r5_bad_interval N))
        (fun _ hu _ hv => Nat.ModEq.trans (mem_filter.mp hu).2.2
          (Nat.ModEq.symm (mem_filter.mp hv).2.2))
      exact hf.trans (Nat.succ_le_succ (Nat.div_le_div_left (Nat.mul_le_mul_left _ hz)
        (Nat.mul_pos (h.hY.trans_le hb) (Nat.succ_pos z))))
    · simp [T,hz]
  have hc : D.card ≤ n.primeFactors.card + (shift x (m*n)).primeFactors.card :=
    card_union_le _ _
  have hcard := (card_le_card hsub).trans (hT.trans (Nat.mul_le_mul_right _ hc))
  obtain ⟨hnl,hnu⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  have hn₀ : 0 < n := by omega
  have hn₁ : n ≤ H^2 :=
    (hnu.trans h.hNH).trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))
  refine (Nat.cast_le (α := ℝ) |>.mpr hcard).trans ?_
  rw [Nat.add_mul,Nat.cast_add]
  exact (add_le_add (prime_budget h hω hn₀ hn₁ hb)
    (prime_budget h hω (shift_pos hr m hn) (shift_le hx hH hr hm hn) hb)).trans_eq (by ring)

private theorem bad_point (hx : Site ε H x) (hH : 12 ≤ H) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w) (hb : b ∈ S)
    (h : R5BadScale H N Q 1 R a) (hω : OmegaBudget H a) :
    ‖r5Pairs H N R b 1 1 α (w b) (badSK x.J M b)‖ ≤
      (4*N/(Q:ℝ)*((Real.log H)^a)⁻¹) * ∑ m ∈ r5MS M, ∑ n ∈ r5BadNs N α,
        if b ∣ shift x (m*n) then U H x m n ^ 2 else 0 := by
  have hY : r5Y H N Q 1 = Q := by
    rw [r5Y,r4ZeroE,ite_eq_left hp.scale.smallE,mul_one,mul_one]
  have hle : r5Y H N Q 1 ≤ b := hY.trans_le (mem_Ico.mp (hw.band b hb)).1
  refine (common_pairs hx hr hp hw hb).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  have hsym := r5_symmetric_mass (r5BadNs N α) (common H x b m) (common_symm H x b m)
    (U H x m) (fun n => if b ∣ shift x (m*n) then
      4*N/(r5Y H N Q 1:ℝ)*((Real.log H)^a)⁻¹ else 0)
    (common_card hx hH hr h hω hle hm)
  simp only [sum_filter,hY] at hsym
  rw [mul_sum]
  refine hsym.trans_eq (sum_congr rfl fun n _ => ?_)
  split <;> simp

private theorem modulus_sum (hr : Rect H M N x B α) (S : Finset ℕ)
    (m : ℕ) (hn : n ∈ r5BadNs N α) :
    (∑ b ∈ S, if b ∣ shift x (m*n) then U H x m n ^ 2 else 0) ≤
      (Real.log H)^2 * ((shift x (m*n)).divisors.card:ℝ)^5 := by
  have ht := shift_pos hr m hn
  have hs : (S.filter fun b => b ∣ shift x (m*n)) ⊆ (shift x (m*n)).divisors :=
    fun _ hb => Nat.mem_divisors.mpr ⟨(mem_filter.mp hb).2,ht.ne'⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (sq_nonneg _)).trans_eq ?_
  unfold U
  ring

private theorem factor_sum (hr : Rect H M N x B α) :
    (∑ m ∈ r5MS M, ∑ n ∈ r5BadNs N α, ((shift x (m*n)).divisors.card:ℝ)^5) ≤
      ∑ z ∈ Icc 1 (6*H), (z.divisors.card:ℝ) * ((shift x z).divisors.card:ℝ)^5 := by
  let I := r5MS M ×ˢ r5BadNs N α
  let f (p : ℕ × ℕ) := p.1*p.2
  have hs : ∀ p ∈ I, f p ∈ Icc 1 (6*H) := by
    intro p hp
    obtain ⟨hm,hn⟩ := mem_product.mp hp
    exact mem_Icc.mpr (mem_Ioc.mp (jt_bad_product hr.phys hm hn))
  rw [← sum_product',← sum_fiberwise_of_maps_to hs]
  refine sum_le_sum fun z hz => ?_
  let T := I.filter fun p => f p = z
  have ht : T.card ≤ z.divisors.card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      have he : p.1*p.2 = z := (mem_filter.mp hp).2
      have hz' := (mem_Icc.mp hz).1
      exact Nat.mem_divisors.mpr ⟨⟨p.2,he.symm⟩,by omega⟩
    · intro p hp q hq he
      have hm := (mem_Ioc.mp (mem_product.mp (mem_filter.mp hp).1).1).1
      have hh : p.1*p.2 = q.1*q.2 := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hm (hh.trans (congrArg (· * q.2) he.symm)))
  refine le_trans (b := ∑ _ ∈ T, ((shift x z).divisors.card:ℝ)^5) ?_ ?_
  · refine sum_le_sum fun p hp => ?_
    change ((shift x (f p)).divisors.card:ℝ)^5 ≤ _
    rw [(mem_filter.mp hp).2]
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)

private theorem total (hx : Site ε H x) (hH : 12 ≤ H) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w)
    (h : R5BadScale H N Q 1 R a) (hω : OmegaBudget H a) {D : ℕ}
    (hs : (∑ z ∈ Icc 1 (6*H), (z.divisors.card:ℝ) * ((shift x z).divisors.card:ℝ)^5) ≤
      (H:ℝ) * Real.log H ^ D) :
    |part H N R α S w (badSK x.J M)| ≤
      (4*N/(Q:ℝ)*((Real.log H)^a)⁻¹) * ((Real.log H)^2 * ((H:ℝ) * Real.log H ^ D)) := by
  let C := 4*N/(Q:ℝ)*((Real.log H)^a)⁻¹
  have hL := Real.log_natCast_nonneg H
  have hC : 0 ≤ C := by unfold C; positivity
  unfold part
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun b hb =>
    (Complex.abs_re_le_norm _).trans (bad_point hx hH hr hp hw hb h hω)).trans ?_)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hC
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((factor_sum hr).trans hs) (sq_nonneg _))
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun _ hn => modulus_sum hr S m hn

private theorem pay (hr : Rect H M N x B α) (hq : 0 < Q) (hl : 16 ≤ Real.log H)
    (D p : ℕ) :
    (4*N/(Q:ℝ)*((Real.log H)^((4+D)+(p+1)))⁻¹) *
      ((Real.log H)^2 * ((H:ℝ) * Real.log H ^ D)) ≤ r4V0 H M N Q 1 p := by
  have hL : 0 < Real.log H := by linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hr.phys.lower (by positivity)) (sq_nonneg _))
    (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (r5_pay M N Q 1 p hl hL)
  unfold r4V0
  rw [pow_add (Real.log H) (4+D) (p+1),pow_add (Real.log H) 4 D]
  field_simp
  ring

end Sharp

open Sharp in
theorem badSharpBound (ε : ℝ) : PartBound ε badSK := by
  intro p
  obtain ⟨D,hD⟩ := shift_five
  let a := (4+D)+(p+1)
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hu := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp ht
  filter_upwards [ht.eventually hD, ht.eventually (JointTenth.Variance.jt_bad_scale a),
    ht.eventually (eventually_ge_atTop 12), hu.eventually (abl_eventually_roughPrime_omega_budget 2 a),
    (Real.tendsto_log_atTop.comp hu).eventually_ge_atTop 16]
    with k hs h hH hω hl H x hx M N B α hr Q R A K hp S w hw
  have hω' : OmegaBudget H a := fun j hj hju =>
    hω.2 j hj (by change (j:ℝ) ≤ (H:ℝ)^2; exact_mod_cast hju)
  exact (total hx hH hr hp hw (h 2 M N Q 1 R B α hr.phys hp.scale) hω' (hs hx)).trans
    (pay hr hp.scale.qpos hl D p)

end MR
end
