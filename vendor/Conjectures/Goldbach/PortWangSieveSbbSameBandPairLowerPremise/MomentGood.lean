import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MomentIndex
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.Separate
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MoveSigned

/- MomentPulse -/
section

/-!
We integrate before taking the outer mean square. Absolute convergence justifies
the order of the full frequency sum and the integral used for separation.
-/

open Goldbach.Dyadic2k.HighModulus MeasureTheory Filter
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.Rates

def amp (l τ v : ℝ) : ℂ :=
  ((l⁻¹ : ℝ) : ℂ) * 𝓕 (Move.G : ℝ → ℂ) (v/l) * crossCuspExp (v*τ/l)

theorem amp_decay (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ l ∈ Set.Icc (1/4:ℝ) 16, ∀ τ v : ℝ,
      ‖amp l τ v‖ ≤ C / (1 + |v|)^k := by
  obtain ⟨C,hC,h⟩ := Separate.weight_bound Move.G k
  refine ⟨C,hC,?_⟩
  intro l hl τ v
  have hs (x : ℝ) : ‖crossCuspExp x‖ = 1 := by
    rw [crossCuspExp, show 2 * ↑Real.pi * Complex.I * (x:ℂ) =
        (↑(2*Real.pi*x) : ℂ)*Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [amp,norm_mul,hs,mul_one]
  exact h _ hl _

theorem kernel_integrable : Integrable (fun x : ℝ => ((1+|x|)^2)⁻¹) := by
  have h : Integrable (fun x : ℝ => (1+‖x‖)^(-(2:ℝ))) :=
    integrable_one_add_norm (by norm_num)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs,Real.rpow_neg (by positivity : 0 ≤ 1+|x|),
    Real.rpow_two]

private theorem weighted_tsum {W : ℤ → ℝ → ℂ}
    (hW : ∀ j, Integrable (W j)) {D : ℝ}
    (hb : ∀ j x, ‖W j x‖ ≤ (|(j:ℝ)|^2)⁻¹ * (D * ((1+|x|)^2)⁻¹)) :
    Integrable (fun v => ∑' j, W j v) ∧
      (∑' j, ∫ v, W j v) = ∫ v, ∑' j, W j v := by
  let f := fun j : ℤ => (|(j:ℝ)|^2)⁻¹
  have hs : Summable f := by
    convert Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2) using 1
    ext j
    unfold f
    rw [Real.rpow_neg (abs_nonneg _)]
    norm_cast
  let g := fun x : ℝ => D * ((1+|x|)^2)⁻¹
  have hm : ∀ j, AEStronglyMeasurable (W j) := fun j => (hW j).1
  have hn v : Summable fun j => ‖W j v‖ :=
    (hs.mul_right (g v)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hb j v)
  have hi := (kernel_integrable.const_mul D).const_mul (∑' j, f j)
  refine ⟨hi.mono' (.tsum hm) (Eventually.of_forall fun v => ?_),?_⟩
  · refine (norm_tsum_le_tsum_norm (hn v)).trans ?_
    exact ((hn v).tsum_le_tsum (fun j => hb j v) (hs.mul_right (g v))).trans_eq tsum_mul_right
  · refine (hasSum_integral_of_dominated_convergence (fun j v => f j * g v) hm
      (fun j => Eventually.of_forall (hb j)) (Eventually.of_forall fun v => hs.mul_right (g v))
      ?_ (Eventually.of_forall fun v => (hn v).of_norm.hasSum)).tsum_eq
    simp_rw [tsum_mul_right]
    exact hi

variable {l τ d B : ℝ}

private theorem pulse_integral (hl : l ∈ Set.Icc (1/4:ℝ) 16)
    (hd : d ∈ Set.Icc (1:ℝ) 2) (hB : 0 < B)
    (w : ℤ → ℂ) (hw : ∀ j, ‖w j‖ = 1) :
    let F := fun j : ℤ => fun v : ℝ =>
      if j = 0 then (0:ℂ) else amp l τ v *
        (𝓕 (Separate.test (v*d) : ℝ → ℂ) ((j:ℝ)/B) * w j)
    Integrable (fun v => ∑' j, F j v) ∧
      (∑' j, ∫ v, F j v) = ∫ v, ∑' j, F j v := by
  obtain ⟨C,hC,h⟩ := amp_decay 4
  obtain ⟨D,hD,g⟩ := Separate.test_decay
  have hl' : 0 < l := by linarith [hl.1]
  intro F
  refine weighted_tsum (D:=C*D*B^2) ?_ ?_
  · intro j
    by_cases hj : j = 0
    · simp [F,hj]
    simp only [F,ite_eq_right hj,← mul_assoc]
    exact (Separate.separate_integrable Move.G hl' τ d B j).mul_const (w j)
  · intro j v
    by_cases hj : j = 0
    · rw [show F j v = 0 from ite_eq_left hj,norm_zero]; positivity
    have hp : 0 < |(j:ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
    simp only [F,ite_eq_right hj]
    rw [norm_mul,norm_mul,hw,mul_one]
    refine (mul_le_mul (h l hl τ v) (g d hd.1 hd.2 v ((j:ℝ)/B))
      (norm_nonneg _) (by positivity)).trans ?_
    rw [abs_div,abs_of_pos hB]
    refine (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity)
        (by positivity : 0 < (|(j:ℝ)|/B)^2)
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) 2))
      (by positivity : 0 ≤ C / (1+|v|)^4)).trans_eq ?_
    field_simp

theorem pulse_transform (hl : l ∈ Set.Icc (1/4:ℝ) 16)
    (hτ : τ ∈ Set.Icc (2002/1000:ℝ) (10^7))
    (hd : d ∈ Set.Icc (1:ℝ) 2) (hB : 0 < B)
    (w : ℤ → ℂ) (hw : ∀ j, ‖w j‖ = 1) :
    let F := fun v : ℝ => amp l τ v * (∑' j : ℤ, if j = 0 then 0 else
      𝓕 (Separate.test (v*d) : ℝ → ℂ) ((j:ℝ)/B) * w j)
    Integrable F ∧
      (∑' j : ℤ, if j = 0 then 0 else
        (((B*l*d : ℝ)⁻¹ : ℝ) : ℂ) * 𝓕 (Move.G : ℝ → ℂ) ((j:ℝ)/(B*l*d)) *
          (w j * crossCuspExp ((j:ℝ)*τ/(B*l*d)))) =
      ((B⁻¹ : ℝ) : ℂ) * ∫ v, F v := by
  intro F
  have h := pulse_integral (τ:=τ) hl hd hB w hw
  let A := fun j : ℤ => fun v : ℝ =>
    if j = 0 then (0:ℂ) else amp l τ v *
      (𝓕 (Separate.test (v*d) : ℝ → ℂ) ((j:ℝ)/B) * w j)
  have hf : F = fun v => ∑' j, A j v := by
    funext v
    unfold F
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    by_cases hj : j = 0 <;> simp [hj,A]
  rw [hf]
  refine ⟨h.1,?_⟩
  have he : (∑' j, ∫ v, A j v) = ∫ v, ∑' j, A j v := h.2
  rw [← he,← tsum_mul_left]
  refine tsum_congr fun j => ?_
  by_cases hj : j = 0
  · simp [A,hj]
  simp only [A,ite_eq_right hj]
  rw [mul_comm (w j),← mul_assoc,
    Separate.separate Move.G Move.G_support hl.1 hl.2 hτ.1 hτ.2 hd.1 hd.2 hB j]
  simp only [← mul_assoc,amp,integral_mul_const]

end BB.Rates

end

end

/- MomentEntry -/
section

/-! The exact nonzero component of a pair of congruences. -/

open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset MeasureTheory
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.Rates

def entry (L M : ℕ) (p : R3Outer) (u d : ℕ) :=
  if (p.n*p.w).Coprime (u*d) then
    r5Sharp L 1 1 one_pos (r5MS M) Move.G M p (u*d,1) -
      r5Zero 1 Move.G M p (u*d,1)
  else 0

def dil (Q R K : ℕ) (p : R3Outer) (u : ℕ) :=
  (p.q:ℝ)*p.w*u*K / ((Q:ℝ)*R^2)

def center (L M : ℕ) (p : R3Outer) := (L:ℝ)/((M:ℝ)*p.n)

def width (M Q R : ℕ) := (Q:ℝ)*R^2/M

variable {t : ℤ} {p : R3Outer} {L M N Q R A K H u d : ℕ}

lemma width_pos (h : Fit H M N Q R A K) : 0 < width M Q R := by
  have := h.mp
  have := h.qp
  have := h.rp
  unfold width
  positivity

lemma dil_mem (h : Fit H M N Q R A K)
    (hp : R3Admissible 1 1 t (Icc 1 (N/Q)) (r4Band Q) (Ioc N (2*N))
      (Icc R (2*R)) p)
    (hu : u ∈ Icc A (2*A)) : dil Q R K p u ∈ Set.Icc (1/4:ℝ) 16 := by
  have hq := h.qp
  have hr := h.rp
  obtain ⟨hq₁,hq₂⟩ := mem_Ico.mp (mem_filter.mp hp.hq).1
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

lemma center_mem (h : Fit H M N Q R A K) (hl : L ≤ H)
    (hp : R3Admissible 1 1 t (Icc 1 (N/Q)) (r4Band Q) (Ioc N (2*N))
      (Icc R (2*R)) p)
    (ha : 2002*M*p.n ≤ 1000*L) :
    center L M p ∈ Set.Icc (2002/1000:ℝ) (10^7) := by
  have hm := h.mp
  have hn := hp.posn
  unfold center
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc,mul_comm (L:ℝ)]
    exact_mod_cast ha
  · rw [div_le_iff₀ (by positivity),← mul_assoc]
    have hN := (mem_Ioc.mp hp.hn).1
    exact_mod_cast hl.trans (h.ml.trans (Nat.mul_le_mul_left _ hN.le))

private theorem sharp_eq (h : Fit H M N Q R A K)
    (hp : R3Admissible 1 1 t (Icc 1 (N/Q)) (r4Band Q) (Ioc N (2*N))
      (Icc R (2*R)) p)
    (hu : 0 < u) (hd : 0 < d) (hc : (p.n*p.w).Coprime (u*d)) :
    entry L M p u d =
      ∑' j : ℤ, if j = 0 then 0 else r5First L 1 1 t Move.G M p (u*d,1) j := by
  have hq : 0 < p.q := h.qp.trans_le (mem_Ico.mp (mem_filter.mp hp.hq).1).1
  have hpr := Nat.mul_pos hu hd
  have hm : 0 < (M:ℝ) := by exact_mod_cast h.mp
  have hx : 0 < r5Length 1 (M:ℝ) p (u*d, 1) := by
    have hw := hp.posw
    simp only [r5Length]
    positivity
  have hs : Summable (r5First L 1 1 t Move.G M p (u*d,1)) := by
    refine Summable.of_norm_bounded (summable_schwartz_fourier_scaled Move.G hx).norm ?_
    intro j
    simp only [r5First,norm_mul,r5_phase_norm,mul_one,le_refl]
  rw [entry,ite_eq_left hc,
    r5_sharp_joint hp one_pos one_pos hq L (u*d,1)
      ⟨hpr,one_pos,Nat.coprime_one_right _⟩ ⟨hc,Nat.coprime_one_right _⟩
      Move.G hm (r5MS M) (Move.sample_support h.mp),
    hs.tsum_eq_add_tsum_ite 0, r5_first_zero, add_sub_cancel_left]

theorem entry_integral (h : Fit H M N Q R A K) (hl : L ≤ H)
    (hp : R3Admissible 1 1 t (Icc 1 (N/Q)) (r4Band Q) (Ioc N (2*N))
      (Icc R (2*R)) p)
    (ha : 2002*M*p.n ≤ 1000*L) (hu : u ∈ Icc A (2*A)) (hd : K ≤ d ∧ d ≤ 2*K) :
    let W := fun v => amp (dil Q R K p u) (center L M p) v *
      pulse L K t v (width M Q R) p.f (p.b*u) (p.n*p.w) d
    Integrable W ∧ entry L M p u d = ((width M Q R)⁻¹:ℝ) * ∫ v, W v := by
  intro W
  have hc : (p.b*u*d).Coprime (p.n*p.w) ↔ (p.n*p.w).Coprime (u*d) := by
    rw [Nat.coprime_comm,mul_assoc,Nat.coprime_mul_iff_right]
    exact and_iff_right (r3_outer_coprime hp)
  by_cases hz : (p.n*p.w).Coprime (u*d)
  swap
  · have hn := mt hc.mp hz
    simp [W,pulse,hn,entry,hz]
  have hk : (0:ℝ) < K := by exact_mod_cast h.kp
  have hd' : (d:ℝ)/K ∈ Set.Icc (1:ℝ) 2 :=
    ⟨(one_le_div hk).2 (by exact_mod_cast hd.1),
      (div_le_iff₀ hk).2 (by exact_mod_cast hd.2)⟩
  let w : ℤ → ℂ := fun j => dispersionInversePhase (p.n*p.w) ((L:ℤ)*t*p.f*j) (p.b*u*d)
  have htv := pulse_transform (dil_mem h hp hu) (center_mem h hl hp ha) hd' (width_pos h)
    w (fun _ => r3_norm_phase _ _ _)
  have hu' := h.ap.trans_le (mem_Icc.mp hu).1
  have hd'' := h.kp.trans_le hd.1
  simp only [W,pulse,ite_eq_left (hc.mpr hz)]
  refine ⟨htv.1,?_⟩
  rw [sharp_eq h hp hu' hd'' hz]
  refine Eq.trans ?_ htv.2
  apply tsum_congr
  intro j
  have hq := h.qp
  have hr := h.rp
  have hm := h.mp
  have hx : r5Length 1 (M:ℝ) p (u*d,1) =
      width M Q R * dil Q R K p u * ((d:ℝ)/K) := by
    simp only [r5Length,width,dil,Nat.cast_mul,Nat.cast_one]
    field_simp
  have hn := hp.posn
  have hpq : 0 < p.q := h.qp.trans_le (mem_Ico.mp (mem_filter.mp hp.hq).1).1
  have hpw := hp.posw
  have hy : ((j:ℝ)*center L M p)/(width M Q R * dil Q R K p u * ((d:ℝ)/K)) =
      (L:ℝ)*j/((p.q:ℝ)*((u:ℝ)*d)*p.w*p.n) := by
    rw [← hx]
    simp only [r5Length,center,Nat.cast_mul,Nat.cast_one]
    field_simp
  rw [hy]
  simp only [r5First,r5Phase,R3Outer.v,hx,w,Nat.cast_one,mul_one,
    Nat.cast_mul,mul_assoc]

end BB.Rates

end

end

/- MomentEnergy -/
section

/-! Pass a common outer majorant across the integral of the full frequency sum. -/

open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset MeasureTheory Filter
noncomputable section
namespace BB.Rates

private lemma integrate_entries {ι κ : Type} (S : Finset ι) (P : Finset κ) (B : ℂ)
    (e : ι → κ → ℂ) (a : ι → ℂ) (b : κ → ℂ)
    (f : ι → ℝ → ℂ) (g : ι → κ → ℝ → ℂ)
    (h : ∀ z ∈ S, ∀ d ∈ P, Integrable (fun v => f z v * g z d v) ∧
      e z d = B * ∫ v, f z v * g z d v) :
    (∑ z ∈ S, a z * ∑ d ∈ P, b d * e z d) =
      B * ∫ v, ∑ z ∈ S, a z * f z v * ∑ d ∈ P, b d * g z d v := by
  let F := fun (z : ι) (d : κ) v => a z * b d * (f z v * g z d v)
  have hF (z) (hz : z ∈ S) (d) (hd : d ∈ P) : Integrable (F z d) :=
    (h z hz d hd).1.const_mul _
  have hh (z : ι) (v : ℝ) :
      a z * f z v * (∑ d ∈ P, b d * g z d v) = ∑ d ∈ P, F z d v := by
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    unfold F
    ring
  simp_rw [hh]
  rw [integral_finsetSum S (f := fun z v => ∑ d ∈ P, F z d v)
    (fun z hz => integrable_finsetSum P (hF z hz)), mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [integral_finsetSum P (hF z hz), mul_sum, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  unfold F
  rw [(h z hz d hd).2, integral_const_mul]
  ring

def EnergyAt (m : ℕ) (D : ℝ) : Prop :=
  ∀ {H M N Q R A K L : ℕ} {t : ℤ} {S : Finset R3Outer} {U P : Finset ℕ},
    Fit H M N Q R A K → H ≤ 2*L → L ≤ H → MomentAt H m → (t = 1 ∨ t = -1) →
    (∀ p ∈ S, R3Admissible 1 1 t (Icc 1 (N/Q)) (r4Band Q)
      (Ioc N (2*N)) (Icc R (2*R)) p) →
    (∀ p ∈ S, 2002*M*p.n ≤ 1000*L) → U ⊆ Icc A (2*A) →
    (∀ n ∈ Ioc (N*A) (4*(N*A)), 0 < n ∧ n ≤ 4*H^2) →
    (∀ c ∈ Icc (N*R) (4*(N*R)), 0 < c ∧ c ≤ 4*H^2) →
    (∀ p ∈ S, ∀ u ∈ U,
      p.b*u ∈ Ioc (N*A) (4*(N*A)) ∧ p.n*p.w ∈ Icc (N*R) (4*(N*R))) →
    (∀ d ∈ P, K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
    ∀ {a : Outer → ℂ} {b : ℕ → ℂ} {α β : ℝ}, 0 ≤ α → 0 < β →
    (∀ z ∈ S ×ˢ U, ‖a z‖ ≤ α) → (∀ d ∈ P, ‖b d‖ ≤ β) →
    ‖∑ z ∈ S ×ˢ U, a z * ∑ d ∈ P, b d * entry L M z.1 z.2 d‖ ≤
      (width M Q R)⁻¹ * (α * β * budget H N Q R A K * D)

theorem energy_at (m : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ EnergyAt m D := by
  obtain ⟨C,hC,hbnd⟩ := amp_decay (m+2)
  refine ⟨C * ∫ v : ℝ, ((1+|v|)^2)⁻¹,
    mul_nonneg hC.le (integral_nonneg fun _ => by positivity), ?_⟩
  intro H M N Q R A K L t S U P h hL hl hM ht hs hx hu hn hc hi hp a b α β hα hβ ha hb
  let f (z : Outer) := amp (dil Q R K z.1 z.2) (center L M z.1)
  let g (z : Outer) (d : ℕ) (v : ℝ) :=
    pulse L K t v (width M Q R) z.1.f (z.1.b*z.2) (z.1.n*z.1.w) d
  have he (z : Outer) (hz : z ∈ S ×ˢ U) (d : ℕ) (hd : d ∈ P) :=
    entry_integral h hl (hs _ (mem_product.mp hz).1) (hx _ (mem_product.mp hz).1)
      (hu (mem_product.mp hz).2) (d := d) ⟨(hp d hd).1,(hp d hd).2.1⟩
  rw [integrate_entries (S ×ˢ U) P ((width M Q R)⁻¹:ℝ)
    (fun z d => entry L M z.1 z.2 d) a b f g he, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (width_pos h))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (width_pos h).le)
  refine le_trans (norm_integral_le_of_norm_le
    (kernel_integrable.const_mul (α * β * budget H N Q R A K * C)) ?_) ?_
  swap
  · rw [integral_const_mul,mul_assoc]
  · apply Eventually.of_forall
    intro v
    let a' := fun z => a z * f z v
    have ha' : ∀ z ∈ S ×ˢ U, ‖a' z‖ ≤ α * (C / (1+|v|)^(m+2)) := by
      intro z hz
      rw [show a' z = a z * f z v from rfl, norm_mul]
      exact mul_le_mul (ha z hz) (hbnd _
        (dil_mem h (hs _ (mem_product.mp hz).1) (hu (mem_product.mp hz).2)) _ _)
        (norm_nonneg _) hα
    refine (outer_cs h hL hl hM ht hs hu hn hc hi hp v (by positivity) hβ ha' hb).trans ?_
    rw [pow_add]
    have hv : 0 < 1+|v| := by positivity
    apply le_of_eq
    field_simp

end BB.Rates

end

end

/- MomentCut -/
section

/-!
The product cutoff is retained when the coefficient is split, and then separated
by the modulus cutoff lemma. Adapted from RoughSemiprimeJointTenth.OuterAverages,
5612b251809fbc85ad69ce026046599dcc768c52, Apache-2.0.
-/

open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset WangS1 WangS1.Phase
open scoped Classical
noncomputable section
namespace BB.Rates

variable {x : Block} (y : Factor x) {A K J : ℕ} {t : ℤ}

def support (x : Block) (t : ℤ) := (x.branch t).filter (fun p => x.A p.n ≠ 0)

def sliceWeight (g b : ℕ → ℂ) (z : Outer × ℕ) : ℂ :=
  x.outer g z.1.1.original * y.a z.1.2 *
    (y.b z.2 * Factor.second x b 1) * entry x.L x.M z.1.1 z.1.2 z.2

private def delta (x : Block) (p : R3Outer) (r : ℕ × ℕ) :=
  r5Sharp x.L x.d x.e x.he (r5MS x.M) Move.G x.M p r - r5Zero x.d Move.G x.M p r

private lemma factor_delta (he : x.e = 1) (p : R3Outer) (u d : ℕ) (b : ℕ → ℂ) :
    (if Factor.allowed (x:=x) p (u*d) 1 then Factor.second x b 1 * delta x p (u*d,1)
      else 0) = Factor.second x b 1 * entry x.L x.M p u d := by
  by_cases h : (p.n*p.w).Coprime (u*d)
  · have ha : Factor.allowed (x:=x) p (u*d) 1 :=
      ⟨Nat.coprime_one_left _, h, Nat.coprime_one_right _, Nat.coprime_one_right _⟩
    rw [ite_eq_left ha,entry,ite_eq_left h]
    simp only [delta,x.hd,he]
  · have ha : ¬ Factor.allowed (x:=x) p (u*d) 1 := fun h' => h h'.2.1
    rw [ite_eq_right ha,entry,ite_eq_right h,mul_zero]

lemma residual_eq (he : x.e = 1) (hr : (r4Band x.R).Nonempty) (hts : x.ts = {1})
    (g b : ℕ → ℂ) :
    Move.residual x g b t =
      ∑ z ∈ (x.branch t ×ˢ y.U) ×ˢ y.V, sliceWeight y g b z *
        (if x.R ≤ z.1.2*z.2 ∧ z.1.2*z.2 < 2*x.R then 1 else 0) := by
  simp only [Move.residual, Move.jResidual, r5Paired, ← sum_sub_distrib, ← mul_sub]
  change (∑ p ∈ x.branch t, x.outer g p.original *
    ∑ r ∈ r5Mask p x.right, x.inner b r * delta x p r) = _
  rw [sum_product,sum_product]
  refine sum_congr rfl fun p _ => ?_
  rw [Factor.right_sum x p b (delta x p), y.factor_sum hr, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [hts,sum_singleton,factor_delta he]
  unfold Factor.cut sliceWeight
  dsimp only
  split_ifs <;> ring

lemma slice_sum (g b k l : ℕ → ℂ) :
    (∑ z ∈ (x.branch t ×ˢ y.U) ×ˢ y.V, sliceWeight y g b z * k z.1.2 * l z.2) =
      ∑ z ∈ support x t ×ˢ y.U, y.outCoef g k z *
        ∑ d ∈ y.V, y.inCoef b l (d,1) * entry x.L x.M z.1 z.2 d := by
  rw [sum_product]
  symm
  refine Eq.trans (sum_subset (s₂ := x.branch t ×ˢ y.U)
    (product_subset_product (filter_subset _ _) (Subset.refl _)) ?_) ?_
  · intro z hz hne
    obtain ⟨hp,hu⟩ := mem_product.mp hz
    have h₀ : x.A z.1.n = 0 := by
      by_contra hh
      exact hne (mem_product.mpr ⟨mem_filter.mpr ⟨hp,hh⟩,hu⟩)
    simp [Factor.outCoef,Block.outer,R3Outer.original,h₀]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  unfold Factor.outCoef Factor.inCoef sliceWeight
  dsimp only
  ring

lemma residual_bound (w : y.Split A K J) (he : x.e = 1)
    (hr : (r4Band x.R).Nonempty) (hts : x.ts = {1})
    (hR : 1 ≤ x.R) (hle : 2*x.R ≤ x.H) (hlog : 1 ≤ Real.log x.H)
    (g b : ℕ → ℂ) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ k l : ℕ → ℂ, (∀ m, ‖k m‖ ≤ 1) → (∀ m, ‖l m‖ ≤ 1) →
      ‖∑ z ∈ support x t ×ˢ y.U, y.outCoef g k z *
        ∑ d ∈ y.V, y.inCoef b l (d,1) * entry x.L x.M z.1 z.2 d‖ ≤ D) :
    ‖Move.residual x g b t‖ ≤ 120 * Real.log x.H * D := by
  have hH : 1 < (x.H:ℝ) := by exact_mod_cast (show 1 < x.H by omega)
  rw [residual_eq y he hr hts]
  refine remove_band _ (fun z : Outer × ℕ => z.1.2) (fun z => z.2)
    (sliceWeight y g b) hR hle hH hlog le_rfl ?_ hD ?_
  · intro z hz
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    have ha := (mem_product.mp hp).2
    exact ⟨(y.tags _ ha).1.1,(w.tag _ ha).2.2,(y.cols _ hq).1.1,(w.col _ hq).2.2⟩
  · intro k l hk hl
    rw [slice_sum y g b k l]
    exact hb k l hk hl

end BB.Rates

end

end

/- MomentBranch -/
section

/-!
A compatible pair produces a nonzero signed frequency. We use the actual length
of its interval, not an upper endpoint, to bound that frequency. The coefficient
estimates use the coordinate inequalities of PortWangSieveS1BaseCountLowerPremise
and RoughSemiprimeJointTenth.OuterAverages (Apache-2.0).
-/

open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset WangS1 WangS1.Phase
open scoped Classical
noncomputable section
namespace BB.Rates

variable {x : Block} {y : Factor x} {A K J : ℕ} {t : ℤ} {g b k l : ℕ → ℂ}

lemma branch_admissible (hn : 0 < x.N) (hq : 0 < x.Q)
    (he : x.e = 1) (hw : x.W = x.R) (p : R3Outer) (hp : p ∈ x.branch t) :
    R3Admissible 1 1 t (Icc 1 (x.N / x.Q)) (r4Band x.Q)
      (Ioc x.N (2*x.N)) (Icc x.R (2*x.R)) p := by
  have ho : ∀ u ∈ x.left, R5Original x.d x.e (2*x.N) (r4Band x.Q)
      (Ioc x.N (2*x.N)) (Icc x.W (2*x.W)) u := by
    intro u hu
    obtain ⟨⟨h₁,h₂,h₃,h₄⟩,haux,_,_,_,_,_,hmod,hc,hcw⟩ := Block.left_iff.mp hu
    exact ⟨(mem_filter.mp h₁).1,h₂,(mem_filter.mp h₄).1,
      (mem_filter.mp (mem_filter.mp h₁).1).2.1.pos,Nat.lt_of_le_of_lt hn (mem_Ioc.mp h₂).1,
      (mem_filter.mp h₄).2.2.1.pos,(mem_Ioc.mp h₂).2,(mem_Ioc.mp h₃).2,hc,hcw.symm,haux,hmod⟩
  have h₀ : 0 < x.d := by rw [x.hd]; exact one_pos
  have hf (u) (hu : u ∈ x.left) : 2*x.N ≤ u.q*x.d*x.e*(2*x.N) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (ho u hu).posq h₀) x.he)
  have hr := r5_branch_admissible h₀ x.he ho hf t p hp
  rw [x.hd,he,hw] at hr
  refine ⟨mem_Icc.mpr ⟨hr.posf,?_⟩,hr.hq,hr.hn,hr.hw,hr.posf,hr.posn,hr.posw,hr.cop,
    hr.copw,hr.eq⟩
  have heq := congrArg Int.natAbs hr.eq
  have ht : t.natAbs = 1 := by
    obtain ⟨u,hu,_⟩ := mem_image.mp hp
    rw [← (mem_filter.mp hu).2]
    unfold R5Pair.sign
    split <;> simp
  simp only [Int.natAbs_mul,Int.natAbs_natCast,ht,one_mul] at heq
  have h₁ := mem_Ioc.mp hr.hn
  have h₂ := mem_Ioc.mp (Block.bounds hp).2.1
  rw [Nat.le_div_iff_mul_le hq,mul_comm]
  exact (Nat.mul_le_mul_right p.f (mem_Ico.mp (mem_filter.mp hr.hq).1).1).trans
    (by rw [← heq]; omega)

lemma branch_box (hw : x.W = x.R) (hA : 0 < A) (p : R3Outer) (hp : p ∈ x.branch t)
    {u : ℕ} (hu : u ∈ Icc A (2*A)) : p.b*u ∈ Ioc (x.N*A) (4*(x.N*A)) ∧
    p.n*p.w ∈ Icc (x.N*x.R) (4*(x.N*x.R)) := by
  obtain ⟨hc,hb,_⟩ := Block.bounds hp
  rw [hw] at hc
  have hb' := mem_Ioc.mp hb
  have hu' := mem_Icc.mp hu
  exact ⟨mem_Ioc.mpr ⟨(Nat.mul_lt_mul_of_pos_right hb'.1 hA).trans_le
    (Nat.mul_le_mul_left _ hu'.1),(Nat.mul_le_mul hb'.2 hu'.2).trans_eq (by ring)⟩,
    mem_Icc.mpr ⟨(mem_Ico.mp hc).1,Nat.le_of_lt_succ (mem_Ico.mp hc).2⟩⟩

lemma out_weight (s : y.Split A K J)
    (hc : ∀ n ∈ Ioc x.N (2*x.N), |x.A n| ≤ r5DispU x.H x.N)
    (hw : ∀ i ∈ x.ws, |x.a i| ≤ r5DispV J x.D x.R)
    (hg : ∀ m, ‖g m‖ ≤ 1) (hk : ∀ m, ‖k m‖ ≤ 1)
    (z : Outer) (hz : z ∈ support x t ×ˢ y.U) :
    ‖y.outCoef g k z‖ ≤ Factor.α x J := by
  obtain ⟨hp,hu⟩ := mem_product.mp hz
  obtain ⟨_,hn,hb,hv⟩ := (Block.left_iff.mp (Block.original (mem_filter.mp hp).1)).1
  have h₁ : 0 < r5DispU x.H x.N := by unfold r5DispU; positivity
  have h₂ : 0 < r5DispV J x.D x.R := by unfold r5DispV; positivity
  have h₀ : ‖x.outer g z.1.original‖ ≤ r5DispU x.H x.N ^ 2 * r5DispV J x.D x.R := by
    rw [Block.outer,norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hg _)).trans ?_
    simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul ((mul_le_mul (hc _ hn) (hc _ hb) (abs_nonneg _) h₁.le).trans_eq
      (sq _).symm) (hw _ hv) (abs_nonneg _) (sq_nonneg _)
  rw [Factor.outCoef,norm_mul,norm_mul]
  refine (mul_le_of_le_one_right (by positivity) (hk _)).trans ?_
  exact (mul_le_mul h₀ (s.a _ hu) (norm_nonneg _) (by positivity)).trans_eq
    (by unfold Factor.α; ring)

lemma in_weight (s : y.Split A K J)
    (ht : |x.b 1| ≤ r5DispV J x.D x.R)
    (hb : ∀ m, ‖b m‖ ≤ 1) (hl : ∀ m, ‖l m‖ ≤ 1)
    (d : ℕ) (hd : d ∈ y.V) :
    ‖y.inCoef b l (d,1)‖ ≤ Factor.β x J := by
  have hv : 0 ≤ r5DispV J x.D x.R := by unfold r5DispV; positivity
  rw [Factor.inCoef,norm_mul,norm_mul,Factor.second,norm_mul,norm_star,Complex.norm_real,
    Real.norm_eq_abs,Factor.β,sq]
  refine (mul_le_of_le_one_right (by positivity) (hl _)).trans ?_
  exact mul_le_mul (s.b _ hd) ((mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans ht)
    (by positivity) hv

end BB.Rates

end

end

/- MomentGood -/
section

/-!
Two applications of product cutoff separation enclose the estimate on the
whole frequency sum. The signed split follows the organization of
PortWangSieveS2SecondCutoffBaseLower.SpectralMoment, Apache-2.0.
-/

open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset WangS1 WangS1.Phase
open scoped Classical
noncomputable section
namespace BB.Rates

variable {x : Block} {y : Factor x} {A K J m : ℕ} {D : ℝ}

lemma price_nn (H M N Q R A K J : ℕ) (hD : 0 ≤ D) : 0 ≤ price H M N Q R A K J D := by
  unfold price
  positivity

lemma residual_live (h : Fit x.H x.M x.N x.Q x.R A K)
    (s : y.Split A K J) (hW : x.W = x.R) (hd : x.D = 1) (he : x.e = 1)
    (hR : 2*x.R ≤ x.H) (hL : x.H ≤ 2*x.L) (hl : x.L ≤ x.H)
    (hlog : 1 ≤ Real.log x.H) (hr : (r4Band x.R).Nonempty) (hts : x.ts = {1})
    (hc : ∀ n ∈ Ioc x.N (2*x.N), |x.A n| ≤ r5DispU x.H x.N)
    (hw : ∀ i ∈ x.ws, |x.a i| ≤ r5DispV J x.D x.R)
    (hv : ∀ i ∈ x.ts, |x.b i| ≤ r5DispV J x.D x.R)
    (hx : ∀ n, x.A n ≠ 0 → 2002*x.M*n ≤ 1000*x.L)
    (hsq : ∀ d ∈ y.V, Squarefree d)
    (hD : 0 ≤ D) (hE : EnergyAt m D) (hM : MomentAt x.H m)
    {t : ℤ} (ht : t = 1 ∨ t = -1) {g b : ℕ → ℂ}
    (hg : ∀ n, ‖g n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) :
    ‖Move.residual x g b t‖ ≤ 120 * Real.log x.H * price x.H x.M x.N x.Q x.R A K J D := by
  refine residual_bound y s he hr hts h.rp hR hlog g b (price_nn _ _ _ _ _ _ _ _ hD) ?_
  intro k l hk hj
  have hN : x.N ≤ x.H := (Nat.le_mul_of_pos_left _ h.mp).trans h.mu
  have hA : A ≤ x.H := (Nat.le_mul_of_pos_right _ h.kp).trans (h.ad.2.trans hR)
  have hn (n) (hn : n ∈ Ioc (x.N*A) (4*(x.N*A))) : 0 < n ∧ n ≤ 4*x.H^2 := by
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
    rw [sq]
    exact ⟨Nat.zero_lt_of_lt hn₁,hn₂.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN hA))⟩
  have hz (c) (hc : c ∈ Icc (x.N*x.R) (4*(x.N*x.R))) : 0 < c ∧ c ≤ 4*x.H^2 := by
    obtain ⟨hc₁,hc₂⟩ := mem_Icc.mp hc
    rw [sq]
    exact ⟨(Nat.mul_pos h.np h.rp).trans_le hc₁,
      hc₂.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN (by omega)))⟩
  have hu : y.U ⊆ Icc A (2*A) := fun _ ha => mem_Icc.mpr ⟨(s.tag _ ha).1,(s.tag _ ha).2.1⟩
  have hout := out_weight (t:=t) s hc hw hg hk
  have hin := in_weight s (hv 1 (by simp [hts])) hb hj
  refine (hE h hL hl hM ht
    (fun p hp => branch_admissible h.np h.qp he hW p (mem_filter.mp hp).1)
    (fun p hp => hx p.n (mem_filter.mp hp).2) hu hn hz
    (fun p hp _ ha => branch_box hW h.ap p (mem_filter.mp hp).1 (hu ha))
    (fun d h₁ => ⟨(s.col _ h₁).1,(s.col _ h₁).2.1,(y.cols _ h₁).2.1,
      (y.cols _ h₁).2.2.1,hsq d h₁⟩) (Factor.α_pos x J).le (Factor.β_pos x J)
    hout hin).trans_eq ?_
  unfold Factor.α Factor.β
  rw [hd]
  rfl

private lemma live_of_right (hT : x.T = 1) (h : x.right.Nonempty) :
    (r4Band x.R).Nonempty ∧ x.ts = {1} := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨hr₁,hr₂⟩ := (Block.right_iff.mp hr).1
  have hh (n) (hn : n ∈ x.ts) : n = 1 := by
    obtain ⟨hn,_,⟨m,hm⟩,_⟩ := mem_filter.mp hn
    rw [hT] at hn
    have := mem_Icc.mp hn
    omega
  refine ⟨⟨r.1,(mem_filter.mp hr₁).1⟩,?_⟩
  ext i
  rw [mem_singleton]
  exact ⟨hh i, fun h => by rw [h,← hh _ hr₂]; exact hr₂⟩

theorem block_bound (h : Fit x.H x.M x.N x.Q x.R A K)
    (s : y.Split A K J) (hW : x.W = x.R) (hT : x.T = 1) (hd : x.D = 1) (he : x.e = 1)
    (hR : 2*x.R ≤ x.H) (hL : x.H ≤ 2*x.L) (hl : x.L ≤ x.H) (hlog : 1 ≤ Real.log x.H)
    (hc : ∀ n ∈ Ioc x.N (2*x.N), |x.A n| ≤ r5DispU x.H x.N)
    (hw : ∀ i ∈ x.ws, |x.a i| ≤ r5DispV J x.D x.R)
    (hv : ∀ i ∈ x.ts, |x.b i| ≤ r5DispV J x.D x.R)
    (hx : ∀ n, x.A n ≠ 0 → 2002*x.M*n ≤ 1000*x.L)
    (hsq : ∀ d ∈ y.V, Squarefree d)
    (hD : 0 ≤ D) (hE : EnergyAt m D) (hM : MomentAt x.H m) :
    ‖∑ q ∈ x.js, r5Pairs x.H x.N x.R q x.d x.e x.A x.ell (Move.goodJJ x.L x.M (q*x.d))‖ ≤
      120 * Real.log x.H * (2 * (120 * Real.log x.H * price x.H x.M x.N x.Q x.R A K J D)) := by
  have hC := price_nn x.H x.M x.N x.Q x.R A K J hD
  have hlog' : 0 < Real.log x.H := zero_lt_one.trans_le hlog
  rw [Move.reindex]
  by_cases hr : x.right.Nonempty
  swap
  · have hd₀ : x.dom = ∅ := by simp [Block.dom,not_nonempty_iff_eq_empty.mp hr]
    rw [hd₀,sum_empty,norm_zero]
    positivity
  obtain ⟨hb,hts⟩ := live_of_right hT hr
  have hH : 1 < (x.H:ℝ) := by exact_mod_cast (show 1 < x.H by have := h.rp; omega)
  refine remove_band x.dom (fun z => z.1.w) (fun z => z.2.2) (Move.item x) h.rp hR
    hH hlog le_rfl ?_ (by positivity) ?_
  · intro z hz
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hz).1
    have hw := (mem_filter.mp (Block.left_iff.mp hl).1.2.2.2).2
    have ht := (mem_filter.mp (Block.right_iff.mp hr).1.2).2
    exact ⟨hw.2.1.pos,hw.1.le.trans hR,ht.2.1.pos,ht.1.le.trans hR⟩
  · intro g b hg hj
    rw [Move.signed,two_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (residual_live h s hW hd he hR hL hl hlog hb hts hc hw hv hx hsq hD hE hM
        (Or.inl rfl) hg hj)
      (residual_live h s hW hd he hR hL hl hlog hb hts hc hw hv hx hsq hD hE hM
        (Or.inr rfl) hg hj))

end BB.Rates

end

end
