import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPulse
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSplitPhase
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrOuter

/-!
Adapted from Goldbach-Proofs, PortWangSieveSbbSameBandPairLowerPremise,
MomentEntry and MomentEnergy (Apache-2.0). Only the congruences use the
natural representative. The Fourier transform uses the signed center.
-/

open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset MeasureTheory Filter
open scoped FourierTransform SchwartzMap
open BB.Rates (dil width pulse)
open MR.Separate (amp coeff)
noncomputable section
namespace MR.Rates

variable {ε : ℝ} {H M N Q R A K u d : ℕ} {p : R3Outer}
    {x : Shell} {t σ : ℤ} {T : ℝ} {top : Bool}

lemma width_pos (h : Fit ε H M N Q R A K) : 0 < width M Q R := by
  have := h.mp
  have := h.qp
  have := h.rp
  unfold width
  positivity

lemma dil_mem (h : Fit ε H M N Q R A K)
    (hp : R3Admissible 1 1 t (Icc 1 (N/Q)) (Ico Q (2*Q)) (Ioc N (2*N))
      (Icc R (2*R)) p)
    (hu : u ∈ Icc A (2*A)) : dil Q R K p u ∈ Set.Icc (1/4:ℝ) 16 := by
  have hq := h.qp
  have hr := h.rp
  obtain ⟨hq₁,hq₂⟩ := mem_Ico.mp hp.hq
  obtain ⟨hw₁,hw₂⟩ := mem_Icc.mp hp.hw
  obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
  unfold dil
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hh : Q*R^2 ≤ p.q*p.w*u*K*4 := by
      calc
        _ = Q*R*R := by ring
        _ ≤ p.q*p.w*(4*A*K) := Nat.mul_le_mul (Nat.mul_le_mul hq₁ hw₁) h.ad.1
        _ ≤ p.q*p.w*(4*u*K) := by gcongr
        _ = _ := by ring
    exact_mod_cast hh
  · rw [div_le_iff₀ (by positivity)]
    have hh : p.q*p.w*u*K ≤ 16*(Q*R^2) := by
      calc
        _ ≤ (2*Q)*(2*R)*(2*A)*K := by gcongr
        _ = 8*Q*R*(A*K) := by ring
        _ ≤ 8*Q*R*(2*R) := Nat.mul_le_mul_left _ h.ad.2
        _ = _ := by ring
    exact_mod_cast hh

private theorem sharp_eq (h : Fit ε H M N Q R A K)
    (hp : R3Admissible 1 1 t (Icc 1 (N/Q)) (Ico Q (2*Q)) (Ioc N (2*N))
      (Icc R (2*R)) p)
    (hu : 0 < u) (hd : 0 < d) (hc : (p.n*p.w).Coprime (u*d)) :
    entry x.J M (layer H M x T σ top) p u d =
      ∑' j : ℤ, if j = 0 then 0 else r5First x.J 1 1 t (layer H M x T σ top p.n) M p (u*d,1) j := by
  have hq : 0 < p.q := h.qp.trans_le (mem_Ico.mp hp.hq).1
  have hpr := Nat.mul_pos hu hd
  have hm : 0 < (M:ℝ) := by exact_mod_cast h.mp
  have hx : 0 < r5Length 1 (M:ℝ) p (u*d, 1) := by
    have hw := hp.posw
    simp only [r5Length]
    positivity
  have hs : Summable (r5First x.J 1 1 t (layer H M x T σ top p.n) M p (u*d,1)) := by
    refine Summable.of_norm_bounded (summable_schwartz_fourier_scaled (layer H M x T σ top p.n) hx).norm ?_
    intro j
    simp only [r5First,norm_mul,r5_phase_norm,mul_one,le_refl]
  rw [entry,ite_eq_left hc,
    r5_sharp_joint hp one_pos one_pos hq x.J (u*d,1)
      ⟨hpr,one_pos,Nat.coprime_one_right _⟩ ⟨hc,Nat.coprime_one_right _⟩
      (layer H M x T σ top p.n) hm (r5MS M) (layer_sample_support h.mp),
    hs.tsum_eq_add_tsum_ite 0, r5_first_zero, add_sub_cancel_left]

private lemma phase_bounds (h : Params ε H M N Q R A K) (hs : Site ε H x)
    (hp : R3Admissible 1 1 t (Icc 1 (N/Q)) (Ico Q (2*Q)) (Ioc N (2*N))
      (Icc R (2*R)) p) (hu : u ∈ Icc A (2*A)) (hd : K ≤ d ∧ d ≤ 2*K) :
    p.n*p.w ≤ H^10 ∧ p.q*(u*d)*p.w*p.n ≤ H^10 := by
  have hH := hs.big
  have hpos : 0 < H := by omega
  have hN := (Nat.le_mul_of_pos_left N h.fit.mp).trans h.fit.mu
  have hq := (mem_Ico.mp hp.hq).2.le.trans (h.scale.qsmall.trans hN)
  have hw := (mem_Icc.mp hp.hw).2.trans h.scale.cap
  have hn : p.n ≤ H^2 := calc
    _ ≤ 2*N := (mem_Ioc.mp hp.hn).2
    _ ≤ H*H := Nat.mul_le_mul (by omega) hN
    _ = _ := (sq H).symm
  have hud : u*d ≤ H^2 := calc
    _ ≤ (2*A)*(2*K) := Nat.mul_le_mul (mem_Icc.mp hu).2 hd.2
    _ = 4*(A*K) := by ring
    _ ≤ H*H := Nat.mul_le_mul (by omega) (h.fit.ad.2.trans h.scale.cap)
    _ = _ := (sq H).symm
  constructor
  · refine (Nat.mul_le_mul hn hw).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hpos (by decide)
  · refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq hud) hw) hn).trans ?_
    rw [show H*H^2*H*H^2 = H^6 by ring]
    exact Nat.pow_le_pow_right hpos (by decide)

private lemma signed_tsum (hσ : σ = 1 ∨ σ = -1) (f : ℤ → ℂ) :
    (∑' j : ℤ, if j = 0 then 0 else f j) =
      ∑' j : ℤ, if j = 0 then 0 else f (-σ*j) := by
  rcases hσ with rfl | rfl
  · simpa using ((Equiv.neg ℤ).tsum_eq (fun j => if j = 0 then 0 else f j)).symm
  · simp

private theorem entry_integral (h : Params ε H M N Q R A K) (hs : Site ε H x)
    (hT : ScaleOK H x T σ top)
    (hp : R3Admissible 1 1 t (Icc 1 (N/Q)) (Ico Q (2*Q)) (Ioc N (2*N))
      (Icc R (2*R)) p)
    (hu : u ∈ Icc A (2*A)) (hd : K ≤ d ∧ d ≤ 2*K) :
    let o := if x.L ≤ 16*H then some top else none
    let W := fun z : ℝ × ℝ => amp o σ (dil Q R K p u) (tau x M p.n) z *
      pulse x.L K (-σ*x.a.sign*t) (T*z.1+coeff o*z.2) (width M Q R/T)
        p.f (p.b*u) (p.n*p.w) d
    Integrable W ∧ entry x.J M (layer H M x T σ top) p u d =
      ((T/width M Q R:ℝ):ℂ) * ∫ z, W z := by
  intro o W
  have hc : (p.b*u*d).Coprime (p.n*p.w) ↔ (p.n*p.w).Coprime (u*d) := by
    rw [Nat.coprime_comm,mul_assoc,Nat.coprime_mul_iff_right]
    exact and_iff_right (r3_outer_coprime hp)
  by_cases hz : (p.n*p.w).Coprime (u*d)
  swap
  · have hn := mt hc.mp hz
    simp [W,pulse,hn,entry,hz]
  have hk : (0:ℝ) < K := by exact_mod_cast h.fit.kp
  have hd' : (d:ℝ)/K ∈ Set.Icc (1:ℝ) 2 :=
    ⟨(one_le_div hk).2 (by exact_mod_cast hd.1),
      (div_le_iff₀ hk).2 (by exact_mod_cast hd.2)⟩
  let w : ℤ → ℂ := fun j =>
    dispersionInversePhase (p.n*p.w) ((x.L:ℤ)*(-σ*x.a.sign*t)*p.f*j) (p.b*u*d)
  have hl := dil_mem h.fit hp hu
  have hf := Separate.form_layer H M x T σ top p.n
  have htv := pulse_transform hf hT.sign
    (layer_support hs h.fit.mp h.fit.mu h.fit.ml hp.hn hT _ hl _ hd')
    hl hd' (width_pos h.fit) hT.pos w (fun _ => r3_norm_phase _ _ _)
  have hu' := h.fit.ap.trans_le (mem_Icc.mp hu).1
  have hd'' := h.fit.kp.trans_le hd.1
  simp only [W,pulse,ite_eq_left (hc.mpr hz)]
  refine ⟨htv.1,?_⟩
  rw [sharp_eq h.fit hp hu' hd'' hz, signed_tsum hT.sign]
  refine Eq.trans ?_ htv.2
  apply tsum_congr
  intro j
  have hq := h.fit.qp
  have hr := h.fit.rp
  have hm := h.fit.mp
  have hx : r5Length 1 (M:ℝ) p (u*d,1) =
      width M Q R * dil Q R K p u * ((d:ℝ)/K) := by
    simp only [r5Length,width,dil,Nat.cast_mul,Nat.cast_one]
    field_simp
  have hn := hp.posn
  have hpq : 0 < p.q := hq.trans_le (mem_Ico.mp hp.hq).1
  have hpw := hp.posw
  have hy : (((-σ*j:ℤ):ℝ)*tau x M p.n)/(width M Q R * dil Q R K p u * ((d:ℝ)/K)) =
      ((-σ*j:ℤ):ℝ)*x.a/((p.q:ℝ)*((u:ℝ)*d)*p.w*p.n) := by
    rw [← hx]
    simp only [r5Length,tau,Nat.cast_mul,Nat.cast_one]
    field_simp
  obtain ⟨h₁,h₂⟩ := phase_bounds h hs hp hu hd
  have he := phase_eq hs (Nat.mul_pos hn hpw) h₁ (by positivity) h₂ t (-σ) j
  simp only [r5First,hx,hy,he,w]

private lemma scale_rate (h : ScaleOK H x T σ top) (z : ℝ × ℝ) :
    let o := if x.L ≤ 16*H then some top else none
    let v' := T*z.1+coeff o*z.2
    ∃ v : ℝ, ((x.L ≤ 16*H ∧ (H:ℝ)^(-(1/10^18:ℝ)) ≤ T ∧ T ≤ 16 ∧ v' = v) ∨
      (16*H < x.L ∧ T = (x.L:ℝ)/H ∧ v' = T*v)) ∧
      1+|v| ≤ 16*(1+|z.1|)*(1+|z.2|) := by
  intro o v'
  by_cases hs : x.L ≤ 16*H
  · obtain ⟨h₁,h₂,_⟩ := h.small hs
    refine ⟨v',.inl ⟨hs,h₁,h₂,rfl⟩,?_⟩
    exact modulation_le (by norm_num) (by rw [abs_of_pos h.pos]; exact h₂)
      (by simp [o,hs,coeff]) z
  · have hl := lt_of_not_ge hs
    refine ⟨z.1,.inr ⟨hl,(h.large hl).1,by simp [v',o,hs,coeff]⟩,?_⟩
    simpa using modulation_le (D:=16) (T:=1) (c:=0)
      (by norm_num) (by norm_num) (by norm_num) z

private lemma absorb_amplitude {α β U C v : ℝ} (m : ℕ) (z : ℝ × ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β) (hu : 0 ≤ U) (hC : 0 < C)
    (hv : 1+|v| ≤ 16*(1+|z.1|)*(1+|z.2|)) :
    α * (C / ((1+|z.1|)^(m+2) * (1+|z.2|)^(m+2))) * β * U * (1+|v|)^m ≤
      α * β * U * (C*16^m) * pulseKernel z := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv m)
    (by positivity : 0 ≤ α * (C / ((1+|z.1|)^(m+2) * (1+|z.2|)^(m+2))) * β * U)).trans_eq ?_
  unfold pulseKernel
  simp only [pow_add,mul_pow]
  field_simp

private lemma paid_integral {T B U C : ℝ} (hT : 0 < T) (hB : 0 < B) (f : ℝ × ℝ → ℂ)
    (h : ∀ z, T * ‖f z‖ ≤ U * C * pulseKernel z) :
    ‖((T/B:ℝ):ℂ) * ∫ z, f z‖ ≤ B⁻¹ * (U * (C * ∫ z, pulseKernel z)) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hT hB)]
  have hn : ∀ z, ‖f z‖ ≤ U*C/T * pulseKernel z := by
    intro z
    rw [div_mul_eq_mul_div,le_div_iff₀ hT,mul_comm]
    exact h z
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
    (pulseKernel_integrable.const_mul (U*C/T)) (Eventually.of_forall hn))
      (div_pos hT hB).le).trans_eq ?_
  rw [integral_const_mul]
  field_simp

private lemma signed_phase {a : ℤ} (ha : a ≠ 0) (hσ : σ = 1 ∨ σ = -1)
    (ht : t = 1 ∨ t = -1) : -σ*a.sign*t = 1 ∨ -σ*a.sign*t = -1 := by
  have hs : a.sign = 1 ∨ a.sign = -1 :=
    (lt_or_gt_of_ne ha).symm.imp Int.sign_eq_one_of_pos Int.sign_eq_neg_one_of_neg
  rcases hσ with rfl | rfl <;> rcases ht with rfl | rfl <;>
    rcases hs with h | h <;> norm_num [h]

theorem energy_at (ε : ℝ) (m : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ EnergyAt ε m D FarLayer := by
  obtain ⟨C,hC,hbnd⟩ := Separate.amp_decay (m+2)
  refine ⟨C*16^m * ∫ z, pulseKernel z,
    mul_nonneg (by positivity) (integral_nonneg fun _ => by unfold pulseKernel; positivity), ?_⟩
  intro H M N Q R A K x F t S U P h hs hF hM ht hS hu hn hc hi hp a b α β hα hβ ha hb
  obtain ⟨T,σ,top,hT,rfl⟩ := hF
  let o := if x.L ≤ 16*H then some top else none
  let f (z : Outer) := amp o σ (dil Q R K z.1 z.2) (tau x M z.1.n)
  let g (z : Outer) (d : ℕ) (v : ℝ × ℝ) :=
    pulse x.L K (-σ*x.a.sign*t) (T*v.1+coeff o*v.2) (width M Q R/T)
      z.1.f (z.1.b*z.2) (z.1.n*z.1.w) d
  have he (z : Outer) (hz : z ∈ S ×ˢ U) (d : ℕ) (hd : d ∈ P) :=
    entry_integral h hs hT (hS _ (mem_product.mp hz).1)
      (hu (mem_product.mp hz).2) (d := d) ⟨(hp d hd).1,(hp d hd).2.1⟩
  rw [integrate_entries (S ×ˢ U) P ((T/width M Q R:ℝ):ℂ)
    (fun z d => entry x.J M (layer H M x T σ top) z.1 z.2 d) a b f g he]
  apply paid_integral hT.pos (width_pos h.fit)
  intro v
  let a' := fun z => a z * f z v
  have ha' : ∀ z ∈ S ×ˢ U, ‖a' z‖ ≤ α * (C / ((1+|v.1|)^(m+2)*(1+|v.2|)^(m+2))) := by
    intro z hz
    rw [show a' z = a z * f z v from rfl,norm_mul]
    exact mul_le_mul (ha z hz) (hbnd o σ hT.sign _
      (dil_mem h.fit (hS _ (mem_product.mp hz).1) (hu (mem_product.mp hz).2)) _ _)
      (norm_nonneg _) hα
  obtain ⟨v₀,hreg,hv⟩ := scale_rate hT v
  have ht' := signed_phase hs.ne hT.sign ht
  have hL : 0 < x.L := Int.natAbs_pos.mpr hs.ne
  refine (outer_cs h.fit hL hs.size hM ht ht' hS hu hn hc hi hp T v₀
    (T*v.1+coeff o*v.2) hT.pos hreg (by positivity) hβ ha' hb).trans ?_
  exact absorb_amplitude m v hα hβ (by unfold budget; positivity) hC hv

end MR.Rates
end
