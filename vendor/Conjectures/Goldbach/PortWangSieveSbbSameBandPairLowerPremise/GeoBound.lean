import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Statement
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Spectrum.Transform

/- GeoDefs -/
section

/-! Logarithmic tests for the single spectral packet.
The normalization of the geometric sum agrees with the public
WeakChenLi2026S1SieveLower.Boxes.Statement. -/

open Finset Filter
open scoped ContDiff
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

namespace BB.Spectrum

def logTest (D : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 0 < x then φ (Real.log (x / D)) else 0

theorem logTest_zero {D : ℝ} {φ : ℝ → ℂ} (hd : 0 < D)
    (hs : Function.support φ ⊆ Set.Icc (-8:ℝ) 8) :
    ∃ d : ℝ, 0 < d ∧ ∀ x < d, logTest D φ x = 0 := by
  refine ⟨Real.exp (-8) * D, by positivity, ?_⟩
  intro x hx
  unfold logTest
  split
  · rename_i h
    by_contra he
    have h₁ := (hs he).1
    exact (not_lt_of_ge h₁) ((Real.log_lt_iff_lt_exp (div_pos h hd)).2
      ((div_lt_iff₀ hd).2 hx))
  · rfl

def SingleAt (H : ℕ) (δ : ℝ) : Prop :=
  ∀ (r s A : ℕ), Odd r → Odd s → r.Coprime s →
    0 < A → A ≤ H → ((r*s : ℕ) : ℝ) ≤ (H:ℝ)^(1/2:ℝ) →
    A.Coprime (r*s) → ∀ ε : ℤ, |ε| = 1 → ∀ D J : ℝ,
    (H:ℝ)^(-(10:ℝ)) ≤ D → D ≤ (H:ℝ)^(δ/10:ℝ) →
    ∀ S : Finset ℕ, freqBox S J →
    ∀ (φ : ℝ → ℂ) (M : ℝ), ContDiff ℝ ∞ φ →
    Function.support φ ⊆ Set.Icc (-8:ℝ) 8 → 0 ≤ M →
    (∀ u ∈ Set.Icc (-8:ℝ) 8, ∀ n : ℕ, n ≤ 4 → ‖iteratedDeriv n φ u‖ ≤ M) →
    ∀ b : ℕ → ℂ,
      ‖∑ n ∈ S, b n * geom r s ε (logTest D φ) A n‖ ≤
        M * max 1 D⁻¹ * (H:ℝ)^(1/4+δ:ℝ) / Real.sqrt ((r*s:ℕ):ℝ) *
          Real.sqrt (1 + J/((r*s:ℕ):ℝ)) * Real.sqrt (coeffSq S b)

end BB.Spectrum
end

end

/- GeoKernel -/
section

/-!
Use arbitrary smooth tests in the trace formula for the two cusps.
Adapted from WeakChenLi2026S1SieveLower.Spectrum.Transform
(SoloResolved.total, entry and geom, Goldbach-Proofs, Apache-2.0),
using the log-kernel estimate of Dyadic2kLitHighModulusGhClosure.Part054.
-/

open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups ContDiff
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Goldbach.Dyadic2k.HighModulus.R15Spec
noncomputable section
namespace BB.Spectrum

structure LogPacket (D : ℝ) (φ : ℝ → ℂ) (M : ℝ) : Prop where
  pos : 0 < D
  smooth : ContDiff ℝ ∞ φ
  supp : Function.support φ ⊆ Set.Icc (-8:ℝ) 8
  nn : 0 ≤ M
  bound : ∀ u ∈ Set.Icc (-8:ℝ) 8, ∀ n : ℕ, n ≤ 4 → ‖iteratedDeriv n φ u‖ ≤ M

variable {r s : ℕ} [NeZero (r*s)] {ε : ℤ} {A : ℝ} {P : R7Resolution r s ε A 1}
    {T : Finset ℕ} {M D R J : ℝ} {x : ℕ} {φ : ℝ → ℂ}

private theorem packet_kernel (c : LogPacket D φ M) (hA : 0 ≤ A)
    (ha : ∀ i, P.a i ≤ 1/4) (h : ℕ) :
    let _ := P.mΩ
    ∀ᵐ i ∂(P.μd h + P.μc h), ‖r7SpectralIntegral D φ (P.K i)‖ ≤
      weight (loss 0 * M * A) D 1 0 0 h 0 := by
  let _ := P.mΩ
  have hd := c.pos
  have hM := c.nn
  have hp := loss_pos 0
  filter_upwards [P.kernel h D hd] with i hi
  have hb := kernel_decay 0 hd.le hM (by positivity) c.smooth c.supp c.bound hi
  have hx : r7SpectralIntegral D φ (P.K i) =
      ∫ u : ℝ, φ u * P.K i (D * Real.exp u) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    have he : φ u = 0 := by by_contra h; exact hu (c.supp h)
    rw [he, zero_mul]
  rw [hx]
  refine hb.trans ?_
  have hpow := Real.rpow_le_rpow_of_exponent_le (le_max_left (1:ℝ) ((4*Real.pi/D)^2)) (ha i)
  unfold weight
  simp only [norm_zero, add_zero, one_pow, one_mul]
  calc
    _ = loss 0 * M * A * (1+|Real.log D|)^1 * (1+D)^(2*0+4) /
        ((2:ℝ)^h)^(4*0+7) * (max 1 ((4*Real.pi/D)^2))^(P.a i) := by ring
    _ ≤ _ := by gcongr

private theorem packet_total (p : SoloResolved P) (hA : 0 ≤ A) (ha : ∀ i, P.a i ≤ 1/4)
    (he : |ε| = 1) (hx : 0 < x) (hT : ∀ z ∈ T, 0 < z) (q : SingleRating (r*s) x R)
    (hJ : 0 < J) (ht : ∀ z ∈ T, J/2 ≤ (z:ℝ) ∧ (z:ℝ) ≤ 2*J)
    (c : LogPacket D φ M) (b : ℕ → ℂ) :
    let _ := P.mΩ
    let μ := Measure.sum (fun h => P.μd h+P.μc h)
    let K := fun i => r7SpectralIntegral D φ (P.K i)
    Integrable (paired P.B P.B' {x} T (fun _ => 1) b 0 0 0 K) μ ∧
    (∫ i, ‖paired P.B P.B' {x} T (fun _ => 1) b 0 0 0 K i‖ ∂μ) ≤
      singleFee (loss 0 * M * A) D 1 R (ordinary (r*s) J T b) := by
  let _ := P.mΩ
  have hm := (P.formula D c.pos φ c.smooth c.supp).1
  have hM := c.nn
  have hp := loss_pos 0
  have hd := c.pos
  have hb := fun h => p.block (h:=h) he hx hT q (ordinary_nn _ hJ T b)
    (ordinary_bound _ _ hJ ht b) _ (hm h) _
    (by unfold weight; positivity : 0 ≤ weight (loss 0 * M * A) D 1 0 0 h 0)
    (packet_kernel c hA ha h)
  simp_rw [single_identity] at hb
  obtain ⟨hi,hq⟩ := integral_norm_dyadic hb
  exact ⟨hi,hq.trans_eq (by unfold singleFee r7FourierWeight; simp)⟩

private theorem packet_entry (p : SoloResolved P) (hA : 0 ≤ A) (ha : ∀ i, P.a i ≤ 1/4)
    (he : |ε| = 1) (c : LogPacket D φ M) {y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (q : SingleRating (r*s) x R) :
    let _ := P.mΩ
    let μ := Measure.sum (fun h => P.μd h+P.μc h)
    let K := fun i => r7SpectralIntegral D φ (P.K i)
    Integrable (atom P.B P.B' K x (2^0*y)) μ := by
  let _ := P.mΩ
  have hy' : 0 < (y:ℝ) := by positivity
  have ht : ∀ z ∈ ({y}:Finset ℕ), (y:ℝ)/2 ≤ (z:ℝ) ∧ (z:ℝ) ≤ 2*y := by
    intro z hz
    obtain rfl := mem_singleton.mp hz
    constructor <;> linarith
  have hi := (packet_total p hA ha he hx (by simpa using hy : ∀ z ∈ ({y}:Finset ℕ),0<z)
    q hy' ht c (fun _ => 1)).1
  rwa [pair_atom] at hi

omit [NeZero (r*s)] in
private theorem change_test {y : ℕ} (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) :
    geom r s ε (logTest D φ) x y = geom r s ε (fun w => φ (Real.log (w/D))) x y := by
  unfold geom
  apply tsum_congr
  intro z
  unfold geomTerm
  split
  · rename_i h
    have hp := Nat.pos_of_ne_zero h.2
    simp only [logTest, ite_eq_left (by positivity :
      0 < 4*Real.pi*Real.sqrt ((x:ℝ)*y)/((s*z:ℕ)*Real.sqrt r))]
  · rfl

theorem packet_geom (p : SoloResolved P) (hA : 0 ≤ A) (ha : ∀ i, P.a i ≤ 1/4)
    (hr : 0 < r) (he : |ε| = 1) (hx : 0 < x) (hT : ∀ z ∈ T, 0 < z)
    (q : SingleRating (r*s) x R)
    (hJ : 0 < J) (ht : ∀ z ∈ T, J/2 ≤ (z:ℝ) ∧ (z:ℝ) ≤ 2*J)
    (c : LogPacket D φ M) (b : ℕ → ℂ) :
    ‖∑ y ∈ T, b y * geom r s ε (logTest D φ) x y‖ ≤
      singleFee (loss 0 * M * A) D 1 R (ordinary (r*s) J T b) := by
  let _ := P.mΩ
  have h := (packet_total p hA ha he hx hT q hJ ht c (fun n => star (b n))).2
  have hf := (P.formula D c.pos φ c.smooth c.supp).2
  have hd : ordinary (r*s) J T (fun n => star (b n)) = ordinary (r*s) J T b := by
    simp only [ordinary,coeffSq,norm_star]
  rw [hd] at h
  refine le_trans ?_ ((norm_integral_le_integral_norm _).trans h)
  rw [integrate_paired (fun _ => 1) (fun n => star (b n)) 0
    (fun u hu v hv => by
      obtain rfl := mem_singleton.mp hu
      exact packet_entry p hA ha he c hx (hT v hv) q)]
  simp only [Finset.sum_singleton,one_mul,star_star,pow_zero]
  exact le_of_eq (congrArg norm (sum_congr rfl fun v hv => by
    rw [change_test hr hx (hT v hv),hf x v hx (hT v hv)]))

end BB.Spectrum
end

end

/- GeoBound -/
section

/-! Normalize the spectral bound with arbitrary small fixed exponent.
The estimates adapt the logarithmic cutoff and power accounting from
WeakChenLi2026S1SieveLower.Spectrum.Transform (Goldbach-Proofs, Apache-2.0).
Here the left argument is coprime to the level and the cutoff is arbitrary. -/

open Finset Filter MeasureTheory
open scoped ContDiff
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Goldbach.Dyadic2k.HighModulus.R15Spec
open WeakChenS1.Spectral
noncomputable section
namespace BB.Spectrum

variable {A P J D C M K R H Z δ : ℝ}

private theorem diag_bound {B : ℕ} (hδ : 0 < δ) (hH : 1 ≤ H) (hP : 0 < P)
    (ha : 0 ≤ A) (ha' : A ≤ H) (hp : P ≤ H^(1/2:ℝ))
    (hb : 1/(B:ℝ) ≤ δ/10) (hk : 0 ≤ K) :
    Real.sqrt (K * (1 + A^(1/2+1/(B:ℝ)+1/(B:ℝ)) / P)) ≤
      Real.sqrt (K * 2) * H^(1/4 + δ/10 : ℝ) / Real.sqrt P := by
  have h : 0 < H := by linarith
  have h₁ : P ≤ H^(1/2+δ/5:ℝ) := hp.trans
    (Real.rpow_le_rpow_of_exponent_le hH (by linarith))
  have h₂ : A^(1/2+1/(B:ℝ)+1/(B:ℝ)) ≤ H^(1/2+δ/5:ℝ) := by
    exact (Real.rpow_le_rpow ha ha' (by positivity : 0 ≤ (1/2+1/(B:ℝ)+1/(B:ℝ)))).trans
      (Real.rpow_le_rpow_of_exponent_le hH (by linarith))
  have he : 1 + A^(1/2+1/(B:ℝ)+1/(B:ℝ))/P ≤ 2*H^(1/2+δ/5:ℝ)/P := by
    rw [le_div_iff₀ hP,add_mul,one_mul,div_mul_cancel₀ _ hP.ne']
    linarith
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he hk)).trans_eq ?_
  rw [← mul_div_assoc,← mul_assoc,Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity : 0 ≤ K*2),Real.sqrt_eq_rpow (H^(_ : ℝ)),
    ← Real.rpow_mul h.le,show (1/2+δ/5)*(1/2) = 1/4+δ/10 by ring]

private theorem cut_log (hδ : 0 < δ) (hH : 1 ≤ H) (hl : H^(-(10:ℝ)) ≤ D)
    (hu : D ≤ H^(δ/10)) : 1 + |Real.log D| ≤ 1 + (10+δ/10) * Real.log H := by
  have h : 0 < H := by linarith
  have hp : 0 < D := lt_of_lt_of_le (by positivity) hl
  have hlo := Real.log_le_log (by positivity) hl
  have hhi := Real.log_le_log hp hu
  rw [Real.log_rpow h] at hlo hhi
  have hy := Real.log_nonneg hH
  exact add_le_add le_rfl (abs_le.mpr ⟨by nlinarith,by linarith⟩)

private theorem cut_fourth (hδ : 0 < δ) (hH : 1 ≤ H) (hd : 0 < D) (hu : D ≤ H^(δ/10)) :
    (1 + D)^4 ≤ 16 * H^(δ * 4/10) := by
  have hp : 0 < H := by linarith
  have h₁ : 1 ≤ H^(δ/10) := Real.one_le_rpow hH (by positivity)
  calc
    _ ≤ (2 * H^(δ/10))^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast hp.le,show δ/10*(↑(4:ℕ):ℝ)=δ*4/10 by push_cast; ring]
      norm_num

private theorem absorb_log (hδ : 0 < δ) (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ H : ℕ in atTop, C * (1 + (10+δ/10) * Real.log H) ≤ (H:ℝ)^(δ/2) := by
  have hx := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := (isLittleO_log_rpow_atTop (show (0:ℝ) < δ/4 by positivity)).bound
    (show (0:ℝ) < 1 by norm_num)
  have hp := (tendsto_rpow_atTop (show (0:ℝ) < δ/4 by positivity)).comp hx
  filter_upwards [hx.eventually_ge_atTop 1, hx.eventually hlog,
    hp.eventually_ge_atTop (C*(11+δ/10))] with H hH h₁ h₂
  have h : 0 < (H:ℝ) := by linarith
  change C*(11+δ/10) ≤ (H:ℝ)^(δ/4) at h₂
  have h₃ := Real.one_le_rpow hH (show (0:ℝ) ≤ δ/4 by positivity)
  have h₄ : Real.log H ≤ (H:ℝ)^(δ/4) := by
    simpa only [Real.norm_of_nonneg (Real.log_nonneg hH),
      Real.norm_of_nonneg (by positivity : 0 ≤ (H:ℝ)^(δ/4)),one_mul] using h₁
  calc
    _ ≤ C*((H:ℝ)^(δ/4)+(10+δ/10)*(H:ℝ)^(δ/4)) := by gcongr
    _ = C*(11+δ/10)*(H:ℝ)^(δ/4) := by ring
    _ ≤ (H:ℝ)^(δ/4)*(H:ℝ)^(δ/4) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = _ := by rw [← Real.rpow_add h,show δ/4+δ/4=δ/2 by ring]

private def feeConst (C K R d : ℝ) :=
  C * 16 * (1 + 4*Real.pi) * R * Real.sqrt (K*2) * Real.sqrt (ordinaryFactor d) * 2

set_option maxHeartbeats 1400000 in
private theorem normalize {B : ℕ} {d : ℝ} (hδ : 0 < δ)
    (hc : 0 ≤ C) (hk : 0 ≤ K) (hr : 0 ≤ R)
    (hd : 0 < d) (hH : 1 ≤ H) (hP : 0 < P)
    (ha : 0 ≤ A) (ha' : A ≤ H) (hp : P ≤ H^(1/2:ℝ)) (hb : 1/(B:ℝ) ≤ δ/10)
    (hl : H^(-(10:ℝ)) ≤ D) (hu : D ≤ H^(δ/10))
    (hj : 0 < J) (hz : 0 ≤ Z) (hm : 0 ≤ M)
    (habs : feeConst C K R d * (1 + (10+δ/10) * Real.log H) ≤ H^(δ/2)) :
    C * M * (1 + |Real.log D|) * (1+D)^4 * (max 1 ((4*Real.pi/D)^2))^(1/4:ℝ) *
      (R * (Real.sqrt (K * (1 + A^(1/2+1/(B:ℝ)+1/(B:ℝ))/P)) *
        Real.sqrt ((2+4/(P*(d * Real.exp (-8) / (4*Real.pi*J)))) * (18*Z)))) * 2 ≤
      M * max 1 D⁻¹ * H^(1/4+δ:ℝ) / Real.sqrt P *
        Real.sqrt (1 + J/P) * Real.sqrt Z := by
  have h : 0 < H := by linarith
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hl
  have hy := Real.log_nonneg hH
  have hq := ordinaryFactor_pos hd
  calc
    _ ≤ C*M * (1+(10+δ/10)*Real.log H) * (16*H^(δ*4/10)) * ((1+4*Real.pi) * max 1 D⁻¹) *
        (R * (Real.sqrt (K * 2) * H^(1/4+δ/10:ℝ) / Real.sqrt P *
          (Real.sqrt (ordinaryFactor d) * Real.sqrt (1+J/P) * Real.sqrt Z))) * 2 := by
      have h₁ := cut_log hδ hH hl hu
      have h₂ := cut_fourth hδ hH hD hu
      have h₃ := bessel_scale hD
      have h₄ := diag_bound hδ hH hP ha ha' hp hb hk
      have h₅ := right_scale hP hd hj hz
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul
        (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hc hm)) h₂
          (by positivity) (by positivity)) h₃ (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul h₄ h₅ (by positivity) (by positivity)) hr)
        (by positivity) (by positivity)
    _ = M * max 1 D⁻¹ *
        (feeConst C K R d * (1 + (10+δ/10) * Real.log H) * H^(δ*4/10) * H^(1/4+δ/10:ℝ)) /
          Real.sqrt P * Real.sqrt (1 + J/P) * Real.sqrt Z := by unfold feeConst; ring
    _ ≤ M * max 1 D⁻¹ * (H^(δ/2) * H^(δ*4/10) * H^(1/4+δ/10:ℝ)) /
          Real.sqrt P * Real.sqrt (1 + J/P) * Real.sqrt Z := by gcongr
    _ = _ := by
      rw [← Real.rpow_add h,← Real.rpow_add h,show δ/2+δ*4/10+(1/4+δ/10)=1/4+δ by ring]

theorem single_input (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ H : ℕ in atTop, SingleAt H δ := by
  obtain ⟨A,hA,hTrace⟩ := solo_resolution
  obtain ⟨B,hB⟩ := exists_nat_gt (3+10/δ)
  have hb₀ : 3 ≤ B := by
    have hh : (3:ℝ) ≤ B := by linarith [show 0 < 10/δ by positivity]
    exact_mod_cast hh
  have hb : 1/(B:ℝ) ≤ δ/10 := by
    have hp : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
    have h : 10/δ < (B:ℝ) := by linarith
    rw [div_le_div_iff₀ hp (by positivity : (0:ℝ)<10)]
    linarith [(div_lt_iff₀ hδ).mp h]
  obtain ⟨K,hK,hRate⟩ := rating_uniform hb₀
  have hp := priceConstant_pos
  have hC := mul_nonneg (loss_pos 0).le hA
  have he := absorb_log hδ (feeConst (loss 0 * A) K priceConstant small)
    (by unfold feeConst; positivity)
  filter_upwards [he, eventually_ge_atTop 1] with H hE hH
  have hH' : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  intro r s x hr hs hrs hx hxh hlevel hg ε he D J hD hD' S hS φ M hφ hsupp hM hdφ b
  let : NeZero (r*s) := ⟨(hr.mul hs).pos.ne'⟩
  obtain ⟨P,hP,p⟩ := hTrace r s hr hs hrs ε he
  have hq := hRate (hr.mul hs).pos hx
  have hj : 0 < J := by linarith [hS.1]
  have hpos (n : ℕ) (hn : n ∈ S) : 0 < n :=
    (Nat.cast_pos (α:=ℝ)).mp (hj.trans (hS.2 _ hn).1)
  have ht (n : ℕ) (hn : n ∈ S) : J/2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*J :=
    ⟨by linarith [(hS.2 _ hn).1],(hS.2 _ hn).2⟩
  have h₀ : 0 < (H:ℝ) := by linarith
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  have c : LogPacket D φ M := ⟨hd,hφ,hsupp,hM,hdφ⟩
  refine (packet_geom p hA hP hr.pos he hx hpos hq hj ht c b).trans ?_
  have hL : 0 < ((r*s:ℕ):ℝ) := by exact_mod_cast (hr.mul hs).pos
  have hub := normalize hδ hC hK hp.le small_pos hH' hL (Nat.cast_nonneg x)
    (Nat.cast_le.mpr hxh) hlevel hb hD hD' hj (coeffSq_nonneg S b) hM hE
  rw [mul_right_comm (loss 0) M A]
  simpa only [singleFee,kernelFee,pow_one,ordinary,lowHeight,charge,
    hg.symm.gcd_eq_one,Nat.cast_one,Real.sqrt_one,mul_one,Nat.cast_ofNat] using hub

end BB.Spectrum
end

end
