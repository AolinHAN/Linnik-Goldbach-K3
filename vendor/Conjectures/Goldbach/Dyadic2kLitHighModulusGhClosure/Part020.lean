import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019


/- Source module R6BoxX

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

variable {k N C e ρ σ z : ℕ} {U V : ℝ} {τ : ℤ}

theorem r6_box_x_sq (k ρ σ C : ℕ) (hU : 0 < U) (hV : 0 < V) :
    (xScale ρ σ k C U V)^2 = (4*Real.pi)^2 *
      (((2^k:ℕ):ℝ)*U*V/((σ:ℝ)^2*(C:ℝ)^2*ρ)) := by
  unfold xScale
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),mul_pow,mul_pow,mul_pow,
    Real.sq_sqrt (by positivity),Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem r6_box_x_upper (hU : 0 < U) (hV : 0 < V)
    (hb : ((2^k:ℕ):ℝ)*U*V/((σ:ℝ)^2*(C:ℝ)^2*ρ) ≤ ((2^k:ℕ):ℝ)^(13/1000000:ℝ)) :
    (xScale ρ σ k C U V)^2 ≤ 256*r6BoxU (2^k)^13 := by
  rw [r6_box_x_sq k ρ σ C hU hV,r6_box_pow13]
  apply mul_le_mul _ hb (by positivity) (by norm_num)
  exact (pow_le_pow_left₀ (by positivity)
    (show 4*Real.pi ≤ 16 by linarith [Real.pi_lt_four]) 2).trans_eq (by norm_num)

theorem r6_box_x_lower (hρ : 0 < ρ) (hσ : 0 < σ) (hz : 0 < z) (hc : 0 < C)
    (hlevel : ((ρ*(z*σ):ℕ):ℝ)^2 ≤ 2^k/4)
    (hU : 1/2 ≤ U) (hV : 1/2 ≤ V) :
    1 ≤ xScale ρ σ k C U V * C := by
  have hu := (by norm_num : (0:ℝ)<1/2).trans_le hU
  have hv := (by norm_num : (0:ℝ)<1/2).trans_le hV
  have hx := xScale_pos hρ hσ k (by positivity : 0 < (C:ℝ)) hu hv
  have h₁ : (σ:ℝ)^2*ρ ≤ ((2^k:ℕ):ℝ)*U*V := by
    have h₀ : (σ:ℝ)^2*ρ ≤ ((ρ*(z*σ):ℕ):ℝ)^2 := by
      exact_mod_cast (show σ^2*ρ ≤ (ρ*(z*σ))^2 by
        rw [mul_pow,mul_comm (σ^2)]
        exact Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) ρ)
          (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hz) _))
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (h₀.trans hlevel).trans ((show (2:ℝ)^k/4 = (2:ℝ)^k*(1/2)*(1/2) by ring).le.trans
      (by gcongr))
  have h₂ : 1 ≤ ((2^k:ℕ):ℝ)*U*V / ((σ:ℝ)^2*ρ) := (one_le_div (by positivity)).mpr h₁
  have h₃ : 1 ≤ (xScale ρ σ k C U V * C)^2 := by
    rw [mul_pow,r6_box_x_sq k ρ σ C hu hv]
    calc
      _ ≤ (4*Real.pi)^2 * (((2^k:ℕ):ℝ)*U*V / ((σ:ℝ)^2*ρ)) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [Real.pi_gt_three])) h₂
      _ = _ := by field_simp
  nlinarith [show 0 < xScale ρ σ k C U V * C by positivity]

theorem r6_box_dual_bound (k : ℕ) (hN : 0 < N) (he : 0 < e) (hσ : 0 < σ)
    (hc : 0 < C) (hτ : τ = 1 ∨ τ = -1) (hU : 0 < U)
    (hu : U ≤ r6DispY N e C (r6BoxU (2^k)) σ) :
    |dualScale τ e σ C N U| ≤ 2*r6BoxU (2^k) := by
  simp only [r6DispY,Nat.cast_mul,Nat.cast_ofNat] at hu
  unfold dualScale
  rw [abs_div,abs_of_pos (by positivity : 0 < (e:ℝ)*σ*C),abs_mul,abs_mul,
    abs_of_pos hU,abs_of_pos (by positivity : 0 < (N:ℝ)),
    show |(τ:ℝ)|=1 by rcases hτ with rfl|rfl <;> norm_num,one_mul]
  calc
    _ ≤ (r6BoxU (2^k) * ((e*(σ*(2*C:ℝ)))/N))*N / ((e:ℝ)*σ*C) := by gcongr
    _ = _ := by field_simp

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6BoxEnvelope

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

def r6BoxEnvelope (A : ℝ) (L : ℕ) (X Y : ℝ) :=
  A * (1 + |Real.log X|)^L * (1+X)^4 * (1+|Y|)^10

theorem r6_box_log {H C : ℕ} {X : ℝ} (hH : 1 ≤ (H:ℝ)) (hl : 1 ≤ Real.log H)
    (hu : 256 ≤ r6BoxU H) (hC : C ≤ H^3) (hx : 0 < X)
    (h₀ : 1 ≤ X*C) (h₁ : X^2 ≤ 256*r6BoxU H^13) :
    1 + |Real.log X| ≤ 4 * Real.log H := by
  have hu₀ : 0 < r6BoxU H := by linarith
  have h₂ : X^2 ≤ (H:ℝ) := calc
    _ ≤ 256*r6BoxU H^13 := h₁
    _ ≤ r6BoxU H * r6BoxU H ^ 13 := by gcongr
    _ = r6BoxU H ^ 14 := by ring
    _ ≤ _ := by rw [r6_box_pow]; exact Real.rpow_le_self_of_one_le hH (by norm_num)
  have h₃ : X ≤ (H:ℝ) := by nlinarith
  have h₄ : 1 ≤ X*(H:ℝ)^3 := h₀.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hC) hx.le)
  have h₅ := Real.log_nonneg h₄
  rw [Real.log_mul hx.ne' (pow_ne_zero _ (zero_lt_one.trans_le hH).ne'),Real.log_pow] at h₅
  norm_num at h₅
  have h₆ := Real.log_le_log hx h₃
  have h₇ : |Real.log X| ≤ 3 * Real.log H := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith

theorem r6_box_quad {u X : ℝ} (hu : 1 ≤ u) (hx : X^2 ≤ 256*u^13) :
    (1+X)^4 ≤ 514^2*u^26 := by
  have h : (1+X)^2 ≤ 514*u^13 := by
    nlinarith [sq_nonneg (X-1),one_le_pow₀ hu (n := 13)]
  calc
    _ = ((1+X)^2)^2 := by ring
    _ ≤ (514*u^13)^2 := pow_le_pow_left₀ (sq_nonneg _) h _
    _ = _ := by ring

theorem r6_box_envelope {A : ℝ} (hA : 0 ≤ A) (L : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (C : ℕ) (X Y : ℝ), C ≤ H^3 → 0 < X → 1 ≤ X*C →
    X^2 ≤ 256*r6BoxU H^13 → |Y| ≤ 2*r6BoxU H →
    r6BoxEnvelope A L X Y ≤ r6EnvelopeLimit H := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hu : Tendsto r6BoxU atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1000000)).comp ht
  filter_upwards [ht.eventually_ge_atTop 1,(Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    hu.eventually_ge_atTop 256,ht.eventually
      (abl_eventually_logPower_mul_le_rpow L (C := (A+1)*4^L*514^2*3^10) (η := 1/1000000)
        (by positivity) (by norm_num))]
    with H hH hl hu' ha C X Y hC hx h₀ h₁ hy
  change (1:ℝ) ≤ H at hH
  change 1 ≤ Real.log H at hl
  change (A+1)*4^L*514^2*3^10*(Real.log H)^L ≤ r6BoxU H at ha
  have hu₁ : 1 ≤ r6BoxU H := by linarith
  have hu₀ := zero_lt_one.trans_le hu₁
  have hL := r6_box_log hH hl hu' hC hx h₀ h₁
  have hX := r6_box_quad hu₁ h₁
  have hY : 1 + |Y| ≤ 3*r6BoxU H := by linarith
  unfold r6BoxEnvelope
  calc
    _ ≤ (A+1) * (4*Real.log H)^L * (514^2*r6BoxU H^26) * (3*r6BoxU H)^10 := by
      have := zero_lt_one.trans_le hl
      gcongr; linarith
    _ = ((A+1)*4^L*514^2*3^10*(Real.log H)^L)*r6BoxU H^36 := by rw [mul_pow 4]; ring
    _ ≤ r6BoxU H * r6BoxU H ^ 36 := by gcongr
    _ = r6BoxU H ^ 37 := by ring
    _ = _ := by rw [r6_box_pow,r6EnvelopeLimit]; norm_num

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6BoxInput

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

def R6BoxInput (A : ℝ) (L k : ℕ) : Prop :=
  let H : ℕ := 2^k
  ∀ (N C e ρ σ z : ℕ), 0 < N → N ≤ H → 0 < C → C ≤ H^3 →
    (e = 1 ∨ Nat.Prime e) → (e:ℝ) ≤ 4*(r6BoxU H)^4 →
    Odd e → Odd ρ → Odd σ → ρ.Coprime σ → ρ.Coprime e → σ.Coprime e →
    (z = 1 ∨ z = e) → 0 < z → Odd (ρ*(z*σ)) → ρ.Coprime (z*σ) →
    ((ρ*(z*σ):ℕ):ℝ)^2 ≤ 2^k/4 →
    ∀ t τ : ℤ, (t = 1 ∨ t = -1) → (τ = 1 ∨ τ = -1) →
    ∀ U V : ℝ, U < (2:ℝ)^k → V < (2:ℝ)^k →
    U ≤ r6DispY N e C (r6BoxU H) σ →
    U ≤ r6ProjWidth H * (ρ*σ:ℕ) → V ≤ r6ProjWidth H * (ρ*σ:ℕ) →
    (H:ℝ)*U*V/((σ:ℝ)^2*(C:ℝ)^2*ρ) ≤ (H:ℝ)^(13/1000000:ℝ) →
    ∀ S T : Finset ℕ, freqBox S U → freqBox T V →
      R6ProjectedPacket k ρ σ e z N C t τ U V (1/9)
        (r6BoxEnvelope A L (xScale ρ σ k C U V) (dualScale τ e σ C N U)) S T

theorem R6ProjectedPacket.mono {k ρ σ e z N C : ℕ} {t₀ τ : ℤ} {U V θ E E' : ℝ}
    {S T : Finset ℕ} (h : R6ProjectedPacket k ρ σ e z N C t₀ τ U V θ E S T)
    (hE : E ≤ E') :
    R6ProjectedPacket k ρ σ e z N C t₀ τ U V θ E' S T := by
  obtain ⟨Ω,mΩ,inst,μd,μc,ν,B,B',t,s,u,εL,εR,K,W,hB,hB',dL,dR,hμ,hu,hL,hR,
    anaL,anaR,hs,ht,hK,hW,hiW,hb,htrace,hcost⟩ := h
  exact ⟨Ω,mΩ,inst,μd,μc,ν,B,B',t,s,u,εL,εR,K,W,hB,hB',dL,dR,hμ,hu,hL,hR,
    anaL,anaR,hs,ht,hK,hW,hiW,hb,htrace,hcost.trans hE⟩

theorem r6_projected_of_box {A : ℝ} {L : ℕ} (hA : 0 ≤ A)
    (h : ∀ᶠ k : ℕ in atTop, R6BoxInput A L k) :
    ∀ᶠ k : ℕ in atTop, R6ProjectedInput k := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h,ht.eventually (r6_box_envelope hA L)] with k hk hlimit
  intro N C e ρ σ z hn hN hc hC he he' ho hρ hσ hr hr' hs hz hz' hodd hcop hlevel
    t τ ht hτ U V hU hV hu hur hvr hb S T hS hT
  refine (hk N C e ρ σ z hn hN hc hC he he' ho hρ hσ hr hr' hs hz hz' hodd hcop hlevel
    t τ ht hτ U V hU hV hu hur hvr hb S T hS hT).mono ?_
  exact hlimit C _ _ hC (xScale_pos hρ.pos hσ.pos k (by positivity) hS.pos hT.pos)
    (r6_box_x_lower hρ.pos hσ.pos hz' hc hlevel hS.1 hT.1)
    (r6_box_x_upper hS.pos hT.pos hb) (r6_box_dual_bound k hn ho.pos hσ.pos hc hτ hS.pos hu)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7MaassRay

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

theorem frozen_of_box {A : ℝ} {L : ℕ} (hA : 0 ≤ A) (h : ∀ᶠ k : ℕ in atTop, R6BoxInput A L k) :
    Frozen := frozen_of_projected (r6_projected_of_box hA h)

 
 
def r7Line (f : ℍ → ℂ) (y x : ℝ) :=
  if 0 < y then f (upperFromCoordinates (x,y)) else 0

def r7MaassAction (f : ℍ → ℂ) (l₂ : ℝ) : Prop :=
  ∀ y > 0, ∀ x : ℝ, weightZeroHeckeTwo (r7Line f) y x = (l₂ : ℂ) * r7Line f y x

theorem r7_line_cont {f : ℍ → ℂ} (hf : Continuous f) (y : ℝ) :
    Continuous (r7Line f y) := by
  unfold r7Line
  by_cases hy : 0 < y
  · simp only [ite_eq_left hy]
    exact hf.comp (continuous_horocycle hy)
  · simp only [ite_eq_right hy]
    exact continuous_const

theorem r7_line_per {N : ℕ} {f : ℍ → ℂ} (hf : ∀ g : Gamma0Perm N, ∀ z, f (g • z) = f z)
    (y : ℝ) : Function.Periodic (r7Line f y) 1 := by
  intro x
  by_cases hy : 0 < y
  · have hs : ModularGroup.T • (⟨⟨x, y⟩, hy⟩ : ℍ) = ⟨⟨x + 1, y⟩, hy⟩ := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      change ((1 : ℂ) * ⟨x, y⟩ + 1) / (0 * ⟨x, y⟩ + 1) = ⟨x + 1, y⟩
      simp only [one_mul, zero_mul, zero_add, div_one]
      apply Complex.ext <;> simp
    have hxy (u : ℝ) : upperFromCoordinates (u,y) = ⟨⟨u,y⟩,hy⟩ :=
      UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨u,y⟩) hy
    rw [r7Line,r7Line,ite_eq_left hy,ite_eq_left hy,hxy,hxy,← hs]
    exact hf (gamma0Translation N) _
  · simp [r7Line,hy]

theorem r7_whit_line {f : ℍ → ℂ} {ε : ℤ} {B : ℕ → ℂ} {K : ℝ → ℝ}
    (h : whittakerTable f ε B K) {x : ℝ} (hx : 0 < x) (hK : K x ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    B n = ray (r7Line f) (x/(2*Real.pi)) ((K x:ℂ)⁻¹) ε n := by
  rw [h.ray hx hK hn]
  unfold ray maassVerticalCoefficient
  rw [show r7Line f (x/(2*Real.pi)/n) =
      (fun z => f (upperFromCoordinates (z,x/(2*Real.pi)/n))) by
    funext z;rw [r7Line,ite_eq_left (by positivity)]]

theorem r7_whit_shift {N : ℕ} {f : ℍ → ℂ} {ε : ℤ} {B : ℕ → ℂ} {K : ℝ → ℝ} {l₂ : ℝ}
    (hc : Continuous f) (hi : ∀ g : Gamma0Perm N, ∀ z, f (g • z) = f z)
    (he : r7MaassAction f l₂) (h : whittakerTable f ε B K) (hε : Odd ε)
    (hK : ∃ x > 0, K x ≠ 0) {n : ℕ} (hn : Odd n) (j : ℕ) :
    B (2^j*n) = (heckePrimePower l₂ j : ℂ) * B n := by
  obtain ⟨x,hx,hx'⟩ := hK
  rw [r7_whit_line h hx hx' (show 0 < 2^j*n by exact Nat.mul_pos (by positivity) hn.pos),
    r7_whit_line h hx hx' hn.pos]
  exact ray_shift _ _ (r7_line_cont hc) (r7_line_per hi) he (by positivity) _ hε hn j

theorem r7_ordinary_witness (t : ℝ) : ∃ x > 0, ordinaryK t x ≠ 0 := by
  have h := compactStart_pos (abs_nonneg t)
  exact ⟨_,mul_pos (by norm_num : (0:ℝ) < 2) h,ne_of_gt ((compactMinimum_pos
    (abs_nonneg t)).trans_le (ordinaryK_lower (abs_nonneg t) le_rfl ⟨by linarith,le_rfl⟩))⟩

theorem r7_exceptional_witness {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/3) :
    ∃ x > 0, exceptionalK s x ≠ 0 :=
  ⟨1,one_pos,ne_of_gt (exceptionalMinimum_pos.trans_le (exceptionalK_lower hs hu
    ⟨by norm_num,by norm_num⟩))⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7Local

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

def R7Satake (t : ℝ) : Prop :=
  ∃ α β : ℂ, α*β = 1 ∧ α+β = (t:ℂ) ∧ ‖α‖ ≤ (2:ℝ)^(7/64:ℝ) ∧ ‖β‖ ≤ (2:ℝ)^(7/64:ℝ)

def r7Radius (θ : ℝ) : ℝ := (2:ℝ)^θ + ((2:ℝ)^θ)⁻¹

theorem r7_tempered : 2 ≤ r7Radius (1/9) := by
  unfold r7Radius
  have hp : 0 < (2:ℝ)^(1/9:ℝ) := by positivity
  rw [← mul_le_mul_iff_right₀ hp,mul_add,mul_inv_cancel₀ hp.ne']
  nlinarith [sq_nonneg ((2:ℝ)^(1/9:ℝ)-1)]

theorem R7Satake.bound {t : ℝ} (h : R7Satake t) : |t| ≤ r7Radius (1/9) := by
  obtain ⟨α,β,hp,ht,ha,hb⟩ := h
  have hx : (2:ℝ)^(7/64:ℝ) ≤ (2:ℝ)^(1/9:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  let r := (2:ℝ)^(1/9:ℝ)
  have hr : 0 < r := by unfold r;positivity
  have he : ‖α‖*‖β‖ = 1 := by rw [← norm_mul,hp,norm_one]
  rw [← Real.norm_eq_abs,← Complex.norm_real,← ht]
  refine (norm_add_le _ _).trans ?_
  change _ ≤ r+r⁻¹
  rw [← mul_le_mul_iff_right₀ hr,mul_add r r,mul_inv_cancel₀ hr.ne']
  have hz : 0 ≤ (r-‖α‖)*(r-‖β‖) := mul_nonneg (sub_nonneg.mpr (ha.trans hx))
    (sub_nonneg.mpr (hb.trans hx))
  nlinarith only [hz,he]

def r7K (u s : ℝ) := if s = 0 then ordinaryK u else exceptionalK s

structure R7Cusp (N : ℕ) (f : ℍ → ℂ) (l₂ u s : ℝ) : Prop where
  cont : Continuous f
  inv : ∀ g : Gamma0Perm N, ∀ z, f (g • z) = f z
  mass : MemLp f 2 (levelMeasure N)
  nonzero : f ≠ 0
  cusp : ∀ g : ModularPermGroup, ∀ y > 0,
    (∫ x in Set.Ico (0:ℝ) N, f (g • upperFromCoordinates (x,y))) = 0
  range : 0 ≤ s ∧ s < 1/2
  order : s ≠ 0 → u = 0
  eigen : r7MaassAction f l₂
  modes : ∀ ε : ℤ, |ε| = 1 → ∃ B, whittakerTable f ε B (r7K u s)

  
structure R7Local : Prop where
  hol : ∀ N k : ℕ, Odd N → 2 ≤ k → ∀ f : PeterssonCuspSpace N k, f ≠ 0 →
    ∀ t : ℝ, holEigen f t → R7Satake t
  maass : ∀ N : ℕ, Odd N → ∀ (f : ℍ → ℂ) (t u s : ℝ),
    R7Cusp N f t u s → R7Satake t ∧ s ≤ 7/64

theorem r7_kernel_nonzero {s u : ℝ} (hs : 0 ≤ s) (hu : s ≤ 7/64) :
    ∃ x > 0, r7K u s x ≠ 0 := by
  unfold r7K
  split
  · exact r7_ordinary_witness u
  · exact r7_exceptional_witness hs (by linarith)

inductive R7Mode (N : ℕ) : (ℕ → ℂ) → ℝ → ℝ → Prop
| hol {k : ℕ} (hk : 2 ≤ k) (f : PeterssonCuspSpace N k) (hn : f ≠ 0)
    (t : ℝ) (he : holEigen f t) : R7Mode N (holCoeff f) t 0
| maass (f : ℍ → ℂ) (t u s : ℝ) (hc : R7Cusp N f t u s) (ε : ℤ) (hε : Odd ε)
    (B : ℕ → ℂ) (hB : whittakerTable f ε B (r7K u s)) : R7Mode N B t s
| eis (B : ℕ → ℂ) (t : ℝ) (ht : |t| ≤ 2)
    (hB : ∀ n, Odd n → ∀ j : ℕ, B (2^j*n) = (heckePrimePower t j : ℂ) * B n) :
    R7Mode N B t 0

theorem R7Mode.out {N : ℕ} (hn : Odd N) (h : R7Local) {B : ℕ → ℂ} {t s : ℝ}
    (hm : R7Mode N B t s) :
    (0 ≤ s ∧ s ≤ 1/9) ∧ |t| ≤ r7Radius (1/9) ∧
      ∀ n, Odd n → ∀ j : ℕ, B (2^j*n) = (heckePrimePower t j : ℂ) * B n := by
  cases hm with
  | hol hk f hz t he =>
    exact ⟨by norm_num,(h.hol N _ hn hk f hz t he).bound,fun _ ho => holCoeff_shift hk ho f t he⟩
  | maass f t u s hc ε hε B hB =>
    obtain ⟨h₂,harch⟩ := h.maass N hn f t u s hc
    exact ⟨⟨hc.range.1,by linarith⟩,h₂.bound,fun n ho =>
      r7_whit_shift hc.cont hc.inv hc.eigen hB hε (r7_kernel_nonzero hc.range.1 harch) ho⟩
  | eis B t ht hB => exact ⟨by norm_num,ht.trans r7_tempered,hB⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7Synthesis

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open BilateralLocal.Petersson.Window

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N : ℕ} {ε : ℤ}
    {t : Ω → ℝ} {B : Ω → ℕ → ℂ}

 

 
structure R7Synthesis (N : ℕ) [NeZero N] (ε : ℤ) (ν : Measure Ω) (t : Ω → ℝ)
    (B : Ω → ℕ → ℂ) where
  J : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (levelMeasure N)
  A : Ω → ℤ → ℂ
  sign : |ε| = 1
  meas : ∀ n, 0 < n → AEStronglyMeasurable (fun i => channelCoeff A ε t i n) ν
  norm : ∀ n, 0 < n → (fun i => channelCoeff A ε t i n) =ᵐ[ν] fun i => B i n
  mode : ∀ (m : ℤ), m ≠ 0 → ∀ (F : ℝ → ℂ), Continuous F →
      ∀ l b : ℝ, 0 < l → (∀ x ∉ Set.Icc l b, F x = 0) →
      ∃ V : Lp ℂ 2 (levelMeasure N),
        (V : ℍ → ℂ) =ᵐ[levelMeasure N] cuspPoincareSeries N m
          (scaledPoincareProfile (2*Real.pi*|(m:ℝ)|) F) ∧
        (J.toContinuousLinearMap.adjoint V : Ω → ℂ) =ᵐ[ν]
          fun i => conj (A i m) * ordinaryPoincareTransform (t i) F

def R7Synthesis.analysis [NeZero N] (p : R7Synthesis N ε ν t B) :
    waveAnalysis N ε ν t B := by
  let w := waveAnalysis.of_synthesis p.J p.A p.meas p.sign p.mode
  refine ⟨w.E,w.contract,fun n hn => (p.meas n hn).congr (p.norm n hn),?_⟩
  intro d hd U n hn
  obtain ⟨V,hv,he⟩ := w.wave d hd U n hn
  refine ⟨V,hv,he.trans ?_⟩
  filter_upwards [p.norm n hn] with i hi
  exact congrArg (· * response d U (t i)) hi

theorem r7_level_one_mode {A : Ω → ℤ → ℂ} (hN : Odd N) (he : Odd ε) (i : Ω)
    (hi : unitaryChannel N (A i) (t i)) :
    R7Mode N (channelCoeff A ε t i) (continuousEigen (t i)) 0 := by
  refine R7Mode.eis _ _ (continuousEigen_abs _) ?_
  intro n hn j
  rw [channelCoeff,channelCoeff,hi.shift hN he hn,map_mul,Complex.conj_ofReal,mul_div_assoc]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8SpecData

-/
section
open Set MeasureTheory
open scoped UpperHalfPlane ComplexConjugate ENNReal
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

structure R8Sampling {Ω : Type} [MeasurableSpace Ω] (N : ℕ) [NeZero N]
    (ε : ℤ) (ν : Measure Ω) (t : Ω → ℝ) (B : Ω → ℕ → ℂ) where
  J : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (levelMeasure N)
  A : Ω → ℤ → ℂ
  sign : |ε| = 1
  meas : ∀ n, 0 < n → AEStronglyMeasurable (fun i => channelCoeff A ε t i n) ν
  norm : ∀ n, 0 < n → (fun i => channelCoeff A ε t i n) =ᵐ[ν] fun i => B i n
  F : Ω → ℍ → ℂ
  joint : Measurable (Function.uncurry F)
  cont : ∀ i, Continuous (F i)
  inv : ∀ i, atLevel N (F i)
  modes : ∀ i, rawExpansion (F i) (A i) (t i)
  block : ℕ → Set Ω
  cover : ∀ᵐ i ∂ν, ∃ j, i ∈ block j
  measurable : ∀ j, MeasurableSet (block j)
  finite : ∀ j, ν (block j) ≠ ∞
  bounded : ∀ j, ∀ K : Set ℍ, IsCompact K → ∃ C : ℝ, ∀ i ∈ block j, ∀ z ∈ K, ‖F i z‖ ≤ C
  packet : ∀ j, ∀ S ⊆ block j, ∀ (hs : MeasurableSet S) (hν : ν S ≠ ∞),
    (J (indicatorConstLp 2 hs hν (1:ℂ)) : ℍ → ℂ) =ᵐ[levelMeasure N] fun z => ∫ i in S, F i z ∂ν

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8SpecReduce

-/
section
open MeasureTheory Set
open scoped Pointwise UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

variable (N : ℕ)

def levelInterior := fundamentalInterior (Gamma0Perm N) (gamma0FundamentalDomain N)

theorem levelDomain_measurable : MeasurableSet (gamma0FundamentalDomain N) :=
  MeasurableSet.iUnion fun _ => ModularGroup.isOpen_fdo.measurableSet.const_smul _

theorem levelInterior_measurable : MeasurableSet (levelInterior N) :=
  (levelDomain_measurable N).diff
    (MeasurableSet.iUnion fun g => MeasurableSet.iUnion fun _ => (levelDomain_measurable N).const_smul g)

def levelOrbit (z : ℍ) : Prop := ∃ g : Gamma0Perm N, g • z ∈ levelInterior N

open Classical in
def levelReduce (z : ℍ) : ℍ :=
  if h : levelOrbit N z then h.choose • z else default

theorem levelReduce_of_mem {z : ℍ} {g : Gamma0Perm N} (hg : g • z ∈ levelInterior N) :
    levelReduce N z = g • z := by
  have h : levelOrbit N z := ⟨g,hg⟩
  rw [levelReduce,dite_eq_left h]
  have h' := mem_fundamentalInterior.mp h.choose_spec
  have he : h.choose * g⁻¹ = 1 := by
    by_contra hn
    exact h'.2 _ hn ⟨g • z,(mem_fundamentalInterior.mp hg).1,by dsimp only; rw [mul_smul,inv_smul_smul]⟩
  rw [mul_inv_eq_one.mp he]

theorem levelOrbit_smul (g : Gamma0Perm N) (z : ℍ) :
    levelOrbit N (g • z) ↔ levelOrbit N z := by
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨h*g,by rw [mul_smul];exact hh⟩
  rintro ⟨h,hh⟩
  exact ⟨h*g⁻¹,by rw [mul_smul,inv_smul_smul];exact hh⟩

theorem levelReduce_smul (g : Gamma0Perm N) (z : ℍ) :
    levelReduce N (g • z) = levelReduce N z := by
  by_cases h : levelOrbit N z
  · obtain ⟨a,ha⟩ := (levelOrbit_smul N g z).mpr h
    rw [levelReduce_of_mem N ha,levelReduce_of_mem N
      (g := a*g) (z := z) (by rw [mul_smul];exact ha),mul_smul]
  simp only [levelReduce,dite_eq_right h,dite_eq_right (mt (levelOrbit_smul N g z).mp h)]

theorem levelReduce_measurable : Measurable (levelReduce N) := by
  intro S hS
  have ho (A : Set ℍ) (hA : MeasurableSet A) :
      MeasurableSet {z : ℍ | ∃ g : Gamma0Perm N, g • z ∈ A} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun g => measurable_const_smul g hA
  have he : levelReduce N ⁻¹' S =
      {z : ℍ | ∃ g : Gamma0Perm N, g • z ∈ levelInterior N ∩ S} ∪
      ({z | levelOrbit N z}ᶜ ∩ (fun _ : ℍ => (default : ℍ)) ⁻¹' S) := by
    ext z
    by_cases h : levelOrbit N z
    · constructor
      · intro hz
        obtain ⟨g,hg⟩ := h
        exact Or.inl ⟨g,hg,by rw [← levelReduce_of_mem N hg];exact hz⟩
      rintro (⟨g,hg,hs⟩|⟨hn,_⟩)
      · rw [Set.mem_preimage,levelReduce_of_mem N hg];exact hs
      exact False.elim (hn h)
    constructor
    · intro hz
      exact Or.inr ⟨h,by simpa [levelReduce,h] using hz⟩
    rintro (⟨g,hg,_⟩|⟨_,hs⟩)
    · exact False.elim (h ⟨g,hg⟩)
    simpa [levelReduce,h] using hs
  rw [he]
  exact (ho _ ((levelInterior_measurable N).inter hS)).union
    ((ho _ (levelInterior_measurable N)).compl.inter (measurable_const hS))

theorem levelReduce_ae : levelReduce N =ᵐ[levelMeasure N] id := by
  have h := gamma0_isFundamentalDomain N
  have hn : ∀ᵐ z ∂(volume:Measure ℍ), z ∉ fundamentalFrontier (Gamma0Perm N)
      (gamma0FundamentalDomain N) := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using h.measure_fundamentalFrontier
  unfold levelMeasure
  filter_upwards [ae_restrict_mem (levelDomain_measurable N),ae_restrict_of_ae hn] with z hz he
  have hi : z ∈ levelInterior N := by
    unfold levelInterior
    rw [← sdiff_fundamentalFrontier]
    exact ⟨hz,he⟩
  simpa using levelReduce_of_mem N (g := 1) (z := z) (by simpa using hi)

theorem levelReduce_preserving {D : Set ℍ} (hD : IsFundamentalDomain (Gamma0Perm N) D volume) :
    MeasurePreserving (levelReduce N) (volume.restrict D) (levelMeasure N) := by
  have hm := levelReduce_measurable N
  refine ⟨hm,?_⟩
  calc
    _ = Measure.map (levelReduce N) (levelMeasure N) := by
      ext S hS
      rw [Measure.map_apply hm hS,Measure.map_apply hm hS,levelMeasure,
        Measure.restrict_apply (hm hS),Measure.restrict_apply (hm hS)]
      apply hD.measure_set_eq (gamma0_isFundamentalDomain N) (hm hS)
      intro g
      ext z
      simp only [mem_preimage,levelReduce_smul]
    _ = _ := (Measure.map_congr (levelReduce_ae N)).trans Measure.map_id

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R8SpecNormalizer

-/
section
open MeasureTheory Set Matrix
open scoped Pointwise MatrixGroups UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

variable {r s : ℕ} {a b c d : ℤ}
    (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*a*d-(s:ℤ)*b*c = 1)

private theorem gamma0_matrix_dvd (γ : CongruenceSubgroup.Gamma0 (r*s)) :
    (r:ℤ)*s ∣ γ.val.val 1 0 := by
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ.val.val 1 0) (r * s)).mp
    (CongruenceSubgroup.Gamma0_mem.mp γ.property)
  simpa only [Nat.cast_mul] using hh

private theorem gamma0_matrix_sl {δ : Matrix (Fin 2) (Fin 2) ℤ}
    (hδ : (r:ℤ)*s ∣ δ 1 0) (hd : δ.det = 1) :
    (⟨δ,hd⟩ : SL(2,ℤ)) ∈ CongruenceSubgroup.Gamma0 (r*s) := by
  apply CongruenceSubgroup.Gamma0_mem.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  exact_mod_cast hδ

private theorem commute_gl {γ δ : SL(2,ℤ)}
    (he : γ.val * dyadicAtkinLehnerMatrix r s a b c d =
      dyadicAtkinLehnerMatrix r s a b c d * δ.val) (z : ℍ) :
    dyadicAtkinLehnerGL hr hw • (δ • z) = γ • (dyadicAtkinLehnerGL hr hw • z) := by
  have hδ : δ.val.det ≠ 0 := δ.property.symm ▸ one_ne_zero
  have hγ : γ.val.det ≠ 0 := γ.property.symm ▸ one_ne_zero
  have hGL : dyadicAtkinLehnerGL hr hw * oldform_realGL δ.val hδ =
      oldform_realGL γ.val hγ * dyadicAtkinLehnerGL hr hw := by
    unfold dyadicAtkinLehnerGL
    rw [← oldform_realGL_mul,← oldform_realGL_mul]
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => (M i j : ℝ)) he.symm
  rw [← oldform_realGL_SL δ,← mul_smul,hGL,mul_smul,oldform_realGL_SL γ]

theorem atkin_inwards (g : Gamma0Perm (r*s)) :
    ∃ h : Gamma0Perm (r*s), ∀ z : ℍ,
      dyadicAtkinLehnerGL hr hw • (h • z) = g • (dyadicAtkinLehnerGL hr hw • z) := by
  obtain ⟨γ,rfl⟩ := gamma0PermHom_surjective _ g
  obtain ⟨δ,hδ,hd,he⟩ := dyadicAtkinLehner_conjugate hr hw _ (gamma0_matrix_dvd γ)
  let δ' : SL(2,ℤ) := ⟨δ,hd.trans γ.val.property⟩
  exact ⟨gamma0PermHom _ ⟨δ',gamma0_matrix_sl hδ δ'.property⟩,
    commute_gl hr hw (γ := γ.val) (δ := δ') he⟩

theorem atkin_outwards (h : Gamma0Perm (r*s)) :
    ∃ g : Gamma0Perm (r*s), ∀ z : ℍ,
      dyadicAtkinLehnerGL hr hw • (h • z) = g • (dyadicAtkinLehnerGL hr hw • z) := by
  obtain ⟨δ,rfl⟩ := gamma0PermHom_surjective _ h
  obtain ⟨γ,hγ,hd,he⟩ := dyadicAtkinLehner_conjugate_reverse hr hw _ (gamma0_matrix_dvd δ)
  let γ' : SL(2,ℤ) := ⟨γ,hd.trans δ.val.property⟩
  exact ⟨gamma0PermHom _ ⟨γ',gamma0_matrix_sl hγ γ'.property⟩,
    commute_gl hr hw (γ := γ') (δ := δ.val) he.symm⟩

private theorem gamma0_ext {N : ℕ} {g h : Gamma0Perm N}
    (he : ∀ z : ℍ, g • z = h • z) : g = h := Subtype.ext (Subtype.ext (Equiv.ext he))

theorem atkin_isFundamentalDomain :
    IsFundamentalDomain (Gamma0Perm (r*s))
      (dyadicAtkinLehnerGL hr hw • gamma0FundamentalDomain (r*s)) volume := by
  let W := dyadicAtkinLehnerGL hr hw
  choose e he using atkin_inwards hr hw
  have hb : Function.Bijective e := by
    constructor
    · intro g h hg
      apply gamma0_ext
      intro z
      have h₀ : g • (W • (W⁻¹ • z)) = h • (W • (W⁻¹ • z)) := by
        rw [← he g,← he h,hg]
      simpa only [smul_inv_smul] using h₀
    intro h
    obtain ⟨g,hg⟩ := atkin_outwards hr hw h
    refine ⟨g,gamma0_ext ?_⟩
    intro z
    have hh := (he g z).trans (hg z).symm
    exact (MulAction.toPerm W).injective hh
  exact (gamma0_isFundamentalDomain (r*s)).image_of_equiv (MulAction.toPerm W)
    (measurePreserving_smul W⁻¹ (volume:Measure ℍ)).quasiMeasurePreserving
    (Equiv.ofBijective _ hb) he

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R8SpecMeas

-/
section
open Set MeasureTheory
open scoped UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
namespace R8Sampling

variable {Ω : Type} [MeasurableSpace Ω] {t y : Ω → ℝ}
    {F : Ω → ℍ → ℂ} {A : Ω → ℤ → ℂ}

theorem measurable_horizontal (hj : Measurable (Function.uncurry F)) (hy : Measurable y) (m : ℤ) :
    Measurable (fun i => horizontal (F i) m (y i)) := by
  have hm : StronglyMeasurable (fun p : Ω × ℝ =>
      F p.1 (upperFromCoordinates (p.2,y p.1)) * cuspPhase (-m) p.2) := by
    apply Measurable.stronglyMeasurable
    apply Measurable.mul (hj.comp (measurable_fst.prodMk (measurable_upperFromCoordinates.comp
      (measurable_snd.prodMk (hy.comp measurable_fst)))))
    unfold cuspPhase
    fun_prop
  exact (hm.integral_prod_right' (ν := volume.restrict (Ico (0:ℝ) 1))).measurable

theorem measurable_kernel (ht : Measurable t) (hy : Measurable y) (m : ℤ) :
    Measurable (fun i => modeKernel (t i) m (y i)) := by
  have hm : StronglyMeasurable (fun p : Ω × ℝ => (-Real.cosh p.2)^0 *
      Real.exp (-(2*Real.pi*|(m:ℝ)| * y p.1) * Real.cosh p.2) * Real.cos (t p.1 * p.2)) := by
    apply Measurable.stronglyMeasurable
    fun_prop
  exact Complex.continuous_ofReal.measurable.comp (hy.sqrt.mul
    (hm.integral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))).measurable)

theorem measurable_raw (ht : Measurable t) (hj : Measurable (Function.uncurry F))
    (hx : ∀ i, rawExpansion (F i) (A i) (t i)) (m : ℤ) (hm : m ≠ 0) :
    Measurable (fun i => A i m) := by
  let M := 2 * Real.pi * |(m:ℝ)|
  have hM : 0 < M := by
    have : (m:ℝ) ≠ 0 := by exact_mod_cast hm
    unfold M
    positivity
  let Y (i : Ω) := compactStart |t i| / M
  have hy : Measurable Y := by unfold Y compactStart; fun_prop
  have he : (fun i => A i m) =
      fun i => horizontal (F i) m (Y i) / modeKernel (t i) m (Y i) := by
    funext i
    have hp : 0 < Y i := div_pos (compactStart_pos (abs_nonneg _)) hM
    have hk : 0 < maassBesselKDerivative (t i) 0 (M*Y i) := by
      have hl : 8 * (1 + |t i|) ^ 2 ≤ M*Y i := by
        rw [show M*Y i = compactStart |t i| by unfold Y;field_simp]
        exact le_rfl
      refine lt_of_lt_of_le ?_ (maassBesselKDerivative_zero_compact_lower (abs_nonneg _) le_rfl hl)
      positivity
    have hn : modeKernel (t i) m (Y i) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr hp) hk).ne'
    rw [hx i m hm _ hp,mul_div_cancel_right₀ _ hn]
  rw [he]
  exact (measurable_horizontal hj hy m).div (measurable_kernel ht hy m)

theorem measurable_coeff {ε : ℤ} (he : |ε| = 1) (ht : Measurable t)
    (hj : Measurable (Function.uncurry F)) (hx : ∀ i, rawExpansion (F i) (A i) (t i))
    (n : ℕ) (hn : 0 < n) : Measurable (fun i => channelCoeff A ε t i n) := by
  have hp : ε ≠ 0 := by rintro rfl; simp at he
  have h := measurable_raw ht hj hx (ε*n) (mul_ne_zero hp (by exact_mod_cast hn.ne'))
  exact (Complex.continuous_conj.measurable.comp h).div
    (Complex.continuous_ofReal.measurable.comp ((measurable_const.mul ht).cosh.sqrt))

end R8Sampling
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8SpecAtkin

-/
section
open Set MeasureTheory Matrix
open scoped Pointwise UpperHalfPlane MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
namespace R8Sampling

variable {r s : ℕ} {a b c d : ℤ}
    (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*a*d-(s:ℤ)*b*c = 1)

def cuspMap (z : ℍ) : ℍ := levelReduce (r*s) (dyadicAtkinLehnerGL hr hw • z)

theorem cuspMap_preserving :
    MeasurePreserving (cuspMap hr hw) (levelMeasure (r*s)) (levelMeasure (r*s)) := by
  let W := dyadicAtkinLehnerGL hr hw
  have hm : MeasurableEmbedding (fun z : ℍ => W • z) := (MeasurableEquiv.smul W).measurableEmbedding
  exact (levelReduce_preserving _ (atkin_isFundamentalDomain hr hw)).comp
    ((measurePreserving_smul W (volume:Measure ℍ)).restrict_image_emb hm (gamma0FundamentalDomain _))

theorem cuspMap_ae :
    ∀ᵐ z ∂levelMeasure (r*s), ∃ g : Gamma0Perm (r*s),
      cuspMap hr hw z = g • (dyadicAtkinLehnerGL hr hw • z) := by
  let W := dyadicAtkinLehnerGL hr hw
  have h := (gamma0_isFundamentalDomain (r*s)).fundamentalInterior.ae_covers
  have h' := (measurePreserving_smul W (volume:Measure ℍ)).quasiMeasurePreserving.ae h
  unfold levelMeasure
  filter_upwards [ae_restrict_of_ae h'] with z hz
  obtain ⟨g,hg⟩ := hz
  exact ⟨g,levelReduce_of_mem _ hg⟩

def cuspIsometry : Lp ℂ 2 (levelMeasure (r*s)) →ₗᵢ[ℂ] Lp ℂ 2 (levelMeasure (r*s)) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (cuspMap_preserving hr hw)

theorem cuspIsometry_apply {f : ℍ → ℂ} {V : Lp ℂ 2 (levelMeasure (r*s))}
    (hf : atLevel (r*s) f) (hv : (V : ℍ → ℂ) =ᵐ[levelMeasure (r*s)] f) :
    (cuspIsometry hr hw V : ℍ → ℂ) =ᵐ[levelMeasure (r*s)] fun z => f (dyadicAtkinLehnerGL hr hw • z) := by
  have hp := cuspMap_preserving hr hw
  refine (Lp.coeFn_compMeasurePreserving V hp).trans ?_
  refine (hp.quasiMeasurePreserving.ae_eq_comp hv).trans ?_
  filter_upwards [cuspMap_ae hr hw] with z hz
  obtain ⟨g,hg⟩ := hz
  obtain ⟨γ,rfl⟩ := gamma0PermHom_surjective _ g
  rw [Function.comp_apply,hg]
  exact hf _ γ.property _

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [NeZero (r*s)]
    {ε τ : ℤ} {t : Ω → ℝ} {B B' : Ω → ℕ → ℂ} {A' : Ω → ℤ → ℂ}

def atkin (p : R8Sampling (r*s) ε ν t B)
    (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*a*d-(s:ℤ)*b*c = 1) (hτ : |τ| = 1) (ht : Measurable t)
    (hm : ∀ i, rawExpansion (fun z => p.F i (dyadicAtkinLehnerGL hr hw • z)) (A' i) (t i))
    (heq : ∀ n, 0 < n → (fun i => channelCoeff A' τ t i n) =ᵐ[ν] fun i => B' i n) :
    R8Sampling (r*s) τ ν t B' := by
  let W := dyadicAtkinLehnerGL hr hw
  have hj : Measurable (Function.uncurry (fun i z => p.F i (W • z))) :=
    p.joint.comp (measurable_fst.prodMk ((measurable_const_smul W).comp measurable_snd))
  refine {
    J := (cuspIsometry hr hw).comp p.J
    A := A'
    sign := hτ
    meas := fun n hn => (measurable_coeff hτ ht hj hm n hn).aestronglyMeasurable
    norm := heq
    F := fun i z => p.F i (W • z)
    joint := hj
    cont := fun i => (p.cont i).comp (continuous_const_smul W)
    inv := fun i => dyadicAtkinLehner_preserves_Gamma0 (by exact_mod_cast hr) hw (p.F i) (p.inv i)
    modes := hm
    block := p.block
    cover := p.cover
    measurable := p.measurable
    finite := p.finite
    bounded := ?_
    packet := ?_ }
  · intro j K hK
    obtain ⟨C,hC⟩ := p.bounded j _ (hK.image (continuous_const_smul W))
    exact ⟨C,fun i hi z hz => hC i hi _ ⟨z,hz,rfl⟩⟩
  intro j S hS hμ hν
  apply cuspIsometry_apply hr hw _ (p.packet j S hS hμ hν)
  intro γ hγ z
  exact integral_congr_ae (Filter.Eventually.of_forall fun i => p.inv i γ hγ z)

end R8Sampling
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7KernelIBP

-/
section
open MeasureTheory
open scoped ContDiff
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r7Op (V φ : ℝ → ℂ) := deriv (deriv φ) + V*φ

variable {φ K V : ℝ → ℂ} {Λ : ℂ}

theorem r7_op_smooth (hv : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (r7Op V φ) :=
  ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2).add (hv.mul hf)

theorem r7_op_compact (V : ℝ → ℂ) (hf : HasCompactSupport φ) :
    HasCompactSupport (r7Op V φ) := hf.deriv.deriv.add hf.mul_left

theorem r7_int_mul (hf : Continuous φ) (hs : HasCompactSupport φ) (hg : Continuous K) :
    Integrable (fun x => φ x * K x) := (hf.mul hg).integrable_of_hasCompactSupport hs.mul_right

theorem r7_ibp (hf : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (hg : ContDiff ℝ 1 K) :
    (∫ x : ℝ, φ x * deriv K x) = -(∫ x : ℝ, deriv φ x * K x) := by
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (hf.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ => (hg.differentiable one_ne_zero x).hasDerivAt)
    (r7_int_mul hf.continuous hs (hg.continuous_deriv le_rfl))
    (r7_int_mul (hf.continuous_deriv le_rfl) hs.deriv hg.continuous)
    (r7_int_mul hf.continuous hs hg.continuous)

theorem r7_kernel_transfer (hf : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hg : ContDiff ℝ 2 K) (hv : Continuous V) (heq : r7Op V K = fun x => Λ * K x) :
    Λ * (∫ x : ℝ, φ x * K x) = ∫ x : ℝ, r7Op V φ x * K x := by
  have hf' := (contDiff_infty_iff_deriv.mp hf).2
  have hf'' := (contDiff_infty_iff_deriv.mp hf').2
  have hg' : ContDiff ℝ 1 (deriv K) := hg.deriv'
  have h1 : (∫ x : ℝ, φ x * deriv (deriv K) x) = ∫ x : ℝ, deriv (deriv φ) x * K x := by
    rw [r7_ibp (hf.of_le (by simp)) hs hg',
      r7_ibp (hf'.of_le (by simp)) hs.deriv (hg.of_le (by norm_num)),neg_neg]
  have h2 : Integrable (fun x => V x * φ x * K x) :=
    r7_int_mul (hv.mul hf.continuous) hs.mul_left hg.continuous
  simp only [r7Op,Pi.add_apply,Pi.mul_apply,add_mul]
  rw [integral_add (r7_int_mul hf''.continuous hs.deriv.deriv hg.continuous) h2, ← h1,
    ← integral_add (r7_int_mul hf.continuous hs (hg'.continuous_deriv le_rfl)) h2,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hx := congrFun heq x
  simp only [r7Op,Pi.add_apply,Pi.mul_apply] at hx
  linear_combination -(φ x) * hx

theorem r7_kernel_transfer_twice (hf : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hg : ContDiff ℝ 2 K) (hv : ContDiff ℝ ∞ V) (heq : r7Op V K = fun x => Λ * K x) :
    Λ^2 * (∫ x : ℝ, φ x * K x) = ∫ x : ℝ, r7Op V (r7Op V φ) x * K x := by
  rw [sq,mul_assoc,r7_kernel_transfer hf hs hg hv.continuous heq]
  exact r7_kernel_transfer (r7_op_smooth hv hf) (r7_op_compact V hs) hg hv.continuous heq

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7KernelOperator

-/
section
open MeasureTheory
open scoped ContDiff
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r7Potential (ε : ℂ) (X u : ℝ) := ε * ((↑(X * Real.exp u):ℂ)^2)

theorem r7_potential_smooth (ε : ℂ) (X : ℝ) :
    ContDiff ℝ ∞ (r7Potential ε X) := by
  have hc : ContDiff ℝ ∞ (fun u => ((X*Real.exp u:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_exp)
  exact contDiff_const.mul (hc.pow 2)

theorem r7_potential_deriv (ε : ℂ) (X u : ℝ) :
    HasDerivAt (r7Potential ε X) (2*r7Potential ε X u) u := by
  have h := (((Real.hasDerivAt_exp u).const_mul X).ofReal_comp.pow 2).const_mul ε
  convert h using 1 <;> first | rfl | (unfold r7Potential; push_cast; ring)

theorem r7_potential_bound {ε : ℂ} (he : ‖ε‖ ≤ 1) {X u : ℝ} (hx : 0 ≤ X)
    (hu : u ∈ Set.Icc (-8:ℝ) 8) :
    ‖r7Potential ε X u‖ ≤ Real.exp 16 * (1+X)^2 := by
  rw [r7Potential,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (by positivity),mul_pow]
  refine (mul_le_of_le_one_left (by positivity) he).trans ?_
  rw [mul_comm,← Real.exp_nat_mul]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact Real.exp_le_exp.mpr (by norm_num; linarith [hu.2])
  · gcongr
    linarith

theorem r7_smooth_deriv {φ : ℝ → ℂ} (hf : ContDiff ℝ ∞ φ) (u : ℝ) :
    HasDerivAt φ (deriv φ u) u := ((contDiff_infty_iff_deriv.mp hf).1 u).hasDerivAt

theorem r7_square_formula {φ : ℝ → ℂ} (hf : ContDiff ℝ ∞ φ) (ε : ℂ) (X u : ℝ) :
    let V := r7Potential ε X
    r7Op V (r7Op V φ) u = deriv (deriv (deriv (deriv φ))) u +
      2 * V u * deriv (deriv φ) u + 4 * V u * deriv φ u +
      4 * V u * φ u + V u^2 * φ u := by
  intro V
  have hf' := (contDiff_infty_iff_deriv.mp hf).2
  have hf'' := (contDiff_infty_iff_deriv.mp hf').2
  have hf''' := (contDiff_infty_iff_deriv.mp hf'').2
  have hd : deriv (r7Op V φ) = fun x => deriv (deriv (deriv φ)) x +
      (2*V x*φ x+V x*deriv φ x) := by
    funext x
    exact ((r7_smooth_deriv hf'' x).add ((r7_potential_deriv ε X x).mul
      (r7_smooth_deriv hf x))).deriv
  have hV : HasDerivAt V (2*V u) u := r7_potential_deriv ε X u
  have heq := ((r7_smooth_deriv hf''' u).add
    (((hV.const_mul 2).mul (r7_smooth_deriv hf u)).add (hV.mul (r7_smooth_deriv hf' u)))).deriv
  change deriv (deriv (r7Op V φ)) u + V u * (deriv (deriv φ) u + V u * φ u) = _
  erw [hd,heq]
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7KernelBounds

-/
section
open MeasureTheory
open scoped ContDiff
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {φ K V : ℝ → ℂ} {ε Λ : ℂ} {X A B : ℝ}

theorem r7_op_support (V : ℝ → ℂ) (hf : Function.support φ ⊆ Set.Icc (-8:ℝ) 8) :
    Function.support (r7Op V φ) ⊆ Set.Icc (-8:ℝ) 8 := by
  have h : tsupport φ ⊆ Set.Icc (-8:ℝ) 8 := closure_minimal hf isClosed_Icc
  have hd : Function.support (deriv (deriv φ)) ⊆ Set.Icc (-8:ℝ) 8 :=
    support_deriv_subset.trans (tsupport_deriv_subset.trans h)
  intro x hx
  by_contra hn
  have h₁ : deriv (deriv φ) x = 0 := not_ne_iff.mp (fun he => hn (hd he))
  have h₂ : φ x = 0 := not_ne_iff.mp (fun he => hn (hf he))
  exact hx (by simp [r7Op,h₁,h₂])

theorem r7_integral_norm (hs : Function.support φ ⊆ Set.Icc (-8:ℝ) 8)
    (ha : 0 ≤ A) (hf : ∀ u ∈ Set.Icc (-8:ℝ) 8, ‖φ u‖ ≤ A)
    (hk : ∀ u ∈ Set.Icc (-8:ℝ) 8, ‖K u‖ ≤ B) :
    ‖∫ u : ℝ, φ u * K u‖ ≤ 16 * A * B := by
  have hg (u : ℝ) (hu : u ∈ Set.Icc (-8:ℝ) 8) : ‖φ u * K u‖ ≤ A*B := by
    rw [norm_mul]
    exact mul_le_mul (hf _ hu) (hk _ hu) (norm_nonneg _) ha
  have h := norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top (μ := volume)) hg
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,Real.volume_real_Icc_of_le
    (by norm_num : (-8:ℝ) ≤ 8)] at h
  · exact h.trans_eq (by ring)
  · intro u hu
    have hf' : φ u = 0 := not_ne_iff.mp (fun he => hu (hs he))
    rw [hf',zero_mul]

theorem r7_square_bound (hf : ContDiff ℝ ∞ φ) (he : ‖ε‖ ≤ 1) (hx : 0 ≤ X) (ha : 0 ≤ A)
    {u : ℝ} (hu : u ∈ Set.Icc (-8:ℝ) 8) (hb : ∀ n : ℕ, n ≤ 4 → ‖iteratedDeriv n φ u‖ ≤ A) :
    let V := r7Potential ε X
    ‖r7Op V (r7Op V φ) u‖ ≤ 12 * Real.exp 32 * (1+X)^4 * A := by
  intro V
  let L := Real.exp 16 * (1+X)^2
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp_iff.mpr (by norm_num)) (one_le_pow₀ (by linarith))
  have hv : ‖V u‖ ≤ L := r7_potential_bound he hx hu
  have hV := hv.trans (le_self_pow₀ hL (by decide : 2 ≠ 0))
  have hV₂ := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have h₀ : ‖φ u‖ ≤ A := by simpa using hb 0 (by decide)
  have h₁ : ‖deriv φ u‖ ≤ A := by simpa using hb 1 (by decide)
  have h₂ : ‖deriv (deriv φ) u‖ ≤ A := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hb 2 (by decide)
  have h₄ : ‖deriv (deriv (deriv (deriv φ))) u‖ ≤ A := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hb 4 le_rfl
  rw [r7_square_formula hf]
  have h₄' : ‖deriv (deriv (deriv (deriv φ))) u‖ ≤ L^2*A :=
    h₄.trans (le_mul_of_one_le_left ha (one_le_pow₀ hL))
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans
      ((add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_)))
  simp only [norm_mul,norm_pow]
  have ht : ‖(2:ℂ)‖ = 2 := by norm_num
  have hq : ‖(4:ℂ)‖ = 4 := by norm_num
  rw [ht,hq]
  calc
    _ ≤ L^2*A + 2*L^2*A + 4*L^2*A + 4*L^2*A + L^2*A := by
      refine add_le_add (add_le_add (add_le_add (add_le_add h₄' ?_) ?_) ?_) ?_
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hV (by norm_num)) h₂ (norm_nonneg _) (by positivity)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hV (by norm_num)) h₁ (norm_nonneg _) (by positivity)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hV (by norm_num)) h₀ (norm_nonneg _) (by positivity)
      · exact mul_le_mul hV₂ h₀ (norm_nonneg _) (sq_nonneg _)
    _ = _ := by
      unfold L
      rw [show Real.exp 32 = (Real.exp 16)^2 by rw [sq,← Real.exp_add]; norm_num]
      ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7KernelDecay

-/
section
open MeasureTheory
open scoped ContDiff
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r7KernelConstant := 49152 * Real.exp 32

theorem r7_kernel_constant : 1024 ≤ r7KernelConstant := by
  have h := Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 32)
  unfold r7KernelConstant
  linarith

def R7LogKernel (j : ℕ) (X B : ℝ) (K : ℝ → ℂ) : Prop :=
  (j ≤ 1 ∧ ∀ u ∈ Set.Icc (-8:ℝ) 8, ‖K u‖ ≤ B*(1+X)^4) ∨
  (∃ ε Λ : ℂ, ‖ε‖ ≤ 1 ∧ (2:ℝ)^(4*j) ≤ 16*‖Λ‖ ∧ ContDiff ℝ 2 K ∧
    r7Op (r7Potential ε X) K = (fun u => Λ*K u) ∧
    ∀ u ∈ Set.Icc (-8:ℝ) 8, ‖K u‖ ≤ B*((j:ℝ)+1))

variable {φ K : ℝ → ℂ} {X A B : ℝ} {j : ℕ}

theorem r7_freq_constant {Λ : ℂ} (hl : (2:ℝ)^(4*j) ≤ 16*‖Λ‖) :
    ((j:ℝ)+1) * ((2:ℝ)^j)^6 ≤ 256 * ‖Λ‖^2 := by
  have hh : (j:ℝ)+1 ≤ (2:ℝ)^j := by exact_mod_cast (Nat.lt_two_pow_self (n := j))
  calc
    _ ≤ ((2:ℝ)^j)^2 * ((2:ℝ)^j)^6 :=
      mul_le_mul_of_nonneg_right (hh.trans (le_self_pow₀ (one_le_pow₀ (by norm_num))
        (by decide : 2 ≠ 0))) (by positivity)
    _ = ((2:ℝ)^(4*j))^2 := by
      rw [← pow_add,← pow_mul,← pow_mul]
      congr 1
      omega
    _ ≤ (16*‖Λ‖)^2 := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 500000 in
theorem r7_kernel_decay (hx : 0 ≤ X) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ContDiff ℝ ∞ φ) (hs : Function.support φ ⊆ Set.Icc (-8:ℝ) 8)
    (hφ : ∀ u ∈ Set.Icc (-8:ℝ) 8, ∀ n : ℕ, n ≤ 4 → ‖iteratedDeriv n φ u‖ ≤ A)
    (hk : R7LogKernel j X B K) :
    ‖∫ u : ℝ, φ u * K u‖ ≤ r7KernelConstant * A * B * (1+X)^4 / ((2:ℝ)^j)^6 := by
  rw [le_div_iff₀ (by positivity)]
  rcases hk with ⟨hj,hk⟩|⟨ε,Λ,he,hlam,hg,heq,hk⟩
  · have hφ' (u : ℝ) (hu : u ∈ Set.Icc (-8:ℝ) 8) : ‖φ u‖ ≤ A :=
      by simpa using hφ _ hu 0 (by decide)
    have h₂ : ((2:ℝ)^j)^6 ≤ 64 := by
      refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀
        (show (1:ℝ) ≤ 2 by norm_num) hj) 6).trans ?_
      norm_num
    calc
      _ ≤ 16*A*(B*(1+X)^4)*64 := mul_le_mul (r7_integral_norm hs ha hφ' hk) h₂
        (by positivity) (by positivity)
      _ = 1024*A*B*(1+X)^4 := by ring
      _ ≤ _ := by have := r7_kernel_constant; gcongr
  · have hsc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
    have heq' := r7_kernel_transfer_twice hf hsc hg (r7_potential_smooth ε X) heq
    have hs' := r7_op_support (r7Potential ε X) (r7_op_support (r7Potential ε X) hs)
    have hj := r7_integral_norm hs' (A := 12 * Real.exp 32 * (1+X)^4 * A) (by positivity)
      (fun u hu => r7_square_bound hf he hx ha hu (hφ u hu)) hk
    rw [← heq', norm_mul,norm_pow] at hj
    have hv : 0 < ‖Λ‖ := by
      have h : 0 < (2:ℝ)^(4*j) := by positivity
      linarith
    apply le_of_mul_le_mul_left _ (pow_pos hv 2)
    calc
      _ = (‖Λ‖^2 * ‖∫ u : ℝ, φ u * K u‖) * ((2:ℝ)^j)^6 := by rw [mul_assoc]
      _ ≤ (16 * (12 * Real.exp 32 * (1+X)^4 * A) * (B*((j:ℝ)+1))) * ((2:ℝ)^j)^6 :=
        mul_le_mul_of_nonneg_right hj (by positivity)
      _ = 192 * Real.exp 32 * (1+X)^4 * A * B * (((j:ℝ)+1) * ((2:ℝ)^j)^6) := by ring
      _ ≤ 192 * Real.exp 32 * (1+X)^4 * A * B * (256 * ‖Λ‖^2) :=
        mul_le_mul_of_nonneg_left (r7_freq_constant hlam) (by positivity)
      _ = _ := by unfold r7KernelConstant; ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7KernelRadial

-/
section
open scoped ContDiff
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def R7RadialODE (ε Λ : ℂ) (K : ℝ → ℂ) : Prop :=
  ∃ K₁ K₂ : ℝ → ℂ, ∀ x : ℝ, 0 < x →
    HasDerivAt K (K₁ x) x ∧ HasDerivAt K₁ (K₂ x) x ∧
    (x:ℂ)^2 * K₂ x + (x:ℂ) * K₁ x + (ε*(x:ℂ)^2 - Λ) * K x = 0

variable {K G : ℝ → ℂ} {X B : ℝ} {ε Λ : ℂ} {j : ℕ}

theorem R7RadialODE.const_mul (h : R7RadialODE ε Λ K) (c : ℂ) :
    R7RadialODE ε Λ (fun x => c * K x) := by
  obtain ⟨K₁,K₂,h⟩ := h
  refine ⟨fun x => c*K₁ x,fun x => c*K₂ x,fun x hx => ?_⟩
  obtain ⟨h₀,h₁,h₂⟩ := h x hx
  refine ⟨h₀.const_mul _,h₁.const_mul _,?_⟩
  dsimp
  linear_combination c * h₂

theorem R7RadialODE.sub (h : R7RadialODE ε Λ K) (g : R7RadialODE ε Λ G) :
    R7RadialODE ε Λ (fun x => K x - G x) := by
  obtain ⟨K₁,K₂,h⟩ := h
  obtain ⟨G₁,G₂,g⟩ := g
  refine ⟨fun x => K₁ x - G₁ x,fun x => K₂ x - G₂ x,fun x hx => ?_⟩
  obtain ⟨h₀,h₁,h₂⟩ := h x hx
  obtain ⟨g₀,g₁,g₂⟩ := g x hx
  refine ⟨h₀.sub g₀,h₁.sub g₁,?_⟩
  dsimp
  linear_combination h₂ - g₂

theorem r7_deriv_log {c : ℂ} {u : ℝ}
    (h : HasDerivAt K c (X*Real.exp u)) :
    HasDerivAt (fun t => K (X*Real.exp t)) (↑(X*Real.exp u)*c) u := by
  have hd := h.scomp u ((Real.hasDerivAt_exp u).const_mul X)
  rwa [Complex.real_smul] at hd

theorem R7RadialODE.log {X : ℝ} (h : R7RadialODE ε Λ K) (hx : 0 < X) :
    let F := fun u => K (X*Real.exp u)
    ContDiff ℝ 2 F ∧ r7Op (r7Potential ε X) F = (fun u => Λ*F u) := by
  intro F
  let z (u : ℝ) := X*Real.exp u
  obtain ⟨K₁,K₂,h⟩ := h
  have hz (u : ℝ) : 0 < z u := mul_pos hx (Real.exp_pos _)
  have h₀ (u : ℝ) : HasDerivAt F (↑(z u)*K₁ (z u)) u :=
    r7_deriv_log (h _ (hz u)).1
  have hf : Differentiable ℝ F := fun u => (h₀ u).differentiableAt
  have h₁ : deriv F = fun u => ↑(z u)*K₁ (z u) := funext fun u => (h₀ u).deriv
  have h₂ (u : ℝ) : HasDerivAt (deriv F) ((Λ - r7Potential ε X u)*F u) u := by
    rw [h₁]
    have hdz : HasDerivAt (fun u => (z u:ℂ)) (z u:ℂ) u :=
      ((Real.hasDerivAt_exp u).const_mul X).ofReal_comp
    have hk₁ : HasDerivAt (fun u => K₁ (z u)) (↑(z u) * K₂ (z u)) u :=
      r7_deriv_log (h _ (hz u)).2.1
    convert hdz.mul hk₁ using 1
    change (Λ - ε*(z u:ℂ)^2)*K (z u) = _
    linear_combination -(h _ (hz u)).2.2
  have hd : deriv (deriv F) = fun u => (Λ - r7Potential ε X u)*F u :=
    funext fun u => (h₂ u).deriv
  constructor
  · refine contDiff_succ_iff_deriv.mpr ⟨hf,by simp,contDiff_one_iff_deriv.mpr
      ⟨fun u => (h₂ u).differentiableAt,?_⟩⟩
    rw [hd]
    exact (continuous_const.sub (r7_potential_smooth ε X).continuous).mul hf.continuous
  · unfold r7Op
    rw [hd]
    ext u : 1
    simp only [Pi.add_apply,Pi.mul_apply]
    ring

theorem R7RadialODE.high (h : R7RadialODE ε Λ K) (hx : 0 < X) (he : ‖ε‖ ≤ 1)
    (hl : (2:ℝ)^(4*j) ≤ 16 * ‖Λ‖)
    (hb : ∀ u ∈ Set.Icc (-8:ℝ) 8, ‖K (X*Real.exp u)‖ ≤ B*((j:ℝ)+1)) :
    R7LogKernel j X B (fun u => K (X*Real.exp u)) :=
  .inr ⟨ε,Λ,he,hl,(h.log hx).1,(h.log hx).2,hb⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module SmallBesselBound

-/
section
open Complex Filter Finset MeasureTheory Set
open scoped Topology

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem norm_Gamma_one_add_im_sq {t : ℝ} (ht : 0 < t) :
    ‖Gamma (1 + (t : ℂ) * I)‖ ^ 2 = (Real.pi * t) / Real.sinh (Real.pi * t) := by
  have hpt : 0 < Real.pi * t := mul_pos Real.pi_pos ht
  have hs : (↑(Real.sinh (Real.pi * t)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sinh_pos_iff.mpr hpt).ne'
  let u := (t : ℂ) * I
  have hu : u ≠ 0 := mul_ne_zero (by exact_mod_cast ht.ne') I_ne_zero
  have hconj : starRingEnd ℂ (1 + u) = 1 - u := by simp [u, sub_eq_add_neg]
  apply ofReal_injective
  push_cast
  calc
    _ = Gamma (1 + u) * starRingEnd ℂ (Gamma (1 + u)) := (RCLike.mul_conj _).symm
    _ = u * (↑Real.pi / sin (↑Real.pi * u)) := by
      rw [← Gamma_conj, hconj, add_comm (1 : ℂ), Gamma_add_one _ hu, mul_assoc, Gamma_mul_Gamma_one_sub]
    _ = _ := by
      rw [show ↑Real.pi * u = ((Real.pi * t : ℝ) : ℂ) * I by simp [u, mul_assoc],
        sin_mul_I, ← ofReal_sinh]
      dsimp [u]
      field_simp [hs, I_ne_zero]
      rw [mul_comm (t : ℂ) (Real.pi : ℂ), ← ofReal_mul Real.pi t, ← ofReal_sinh (Real.pi * t)]
      field_simp [hs]

private theorem sinh_le_mul_exp (x : ℝ) : Real.sinh x ≤ x * Real.exp x := by
  have hy : 1 - Real.exp (-2 * x) ≤ 2 * x := by linarith [Real.add_one_le_exp (-2 * x)]
  have he : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
    rw [← Real.exp_add, show x + (-2 * x) = -x by ring]
  rw [Real.sinh_eq]
  linarith only [mul_le_mul_of_nonneg_left hy (Real.exp_nonneg x), he]

theorem norm_Gamma_one_add_im_inv_le (t : ℝ) :
    ‖Gamma (1 + (t : ℂ) * I)‖⁻¹ ≤ Real.exp (Real.pi * |t| / 2) := by
  have hpos (t : ℝ) (ht : 0 < t) : ‖Gamma (1 + (t : ℂ) * I)‖⁻¹ ≤ Real.exp (Real.pi * t / 2) := by
    have hpt : 0 < Real.pi * t := mul_pos Real.pi_pos ht
    have hsq : ‖Gamma (1 + (t : ℂ) * I)‖⁻¹ ^ 2 ≤ Real.exp (Real.pi * t / 2) ^ 2 := by
      rw [inv_pow, norm_Gamma_one_add_im_sq ht, inv_div, pow_two, ← Real.exp_add,
        show Real.pi * t / 2 + Real.pi * t / 2 = Real.pi * t by ring]
      exact (div_le_iff₀ hpt).mpr (by simpa only [mul_comm] using sinh_le_mul_exp (Real.pi * t))
    exact le_of_not_gt (fun h => (not_lt_of_ge hsq)
      (pow_lt_pow_left₀ h (Real.exp_nonneg _) (by norm_num)))
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hconj : starRingEnd ℂ (1 + (t : ℂ) * I) = 1 + ((-t : ℝ) : ℂ) * I := by simp
    have hnorm : ‖Gamma (1 + ((-t : ℝ) : ℂ) * I)‖ = ‖Gamma (1 + (t : ℂ) * I)‖ := by
      rw [← hconj, Gamma_conj, Complex.norm_conj]
    rw [abs_of_neg ht, ← hnorm]
    exact hpos (-t) (neg_pos.mpr ht)
  · simp
  · simpa only [abs_of_pos ht] using hpos t ht

theorem norm_Gamma_int_add_im_inv_le (n : ℕ) (t : ℝ) :
    ‖Gamma ((n : ℂ) + 1 + (t : ℂ) * I)‖⁻¹ ≤ Real.exp (Real.pi * |t| / 2) := by
  have hRe : 1 ≤ (1 + (t : ℂ) * I).re := by simp
  have hnorm := norm_Gamma_le_norm_Gamma_add_of_one_le_re hRe n
  rw [show 1 + (t : ℂ) * I + (n : ℂ) = (n : ℂ) + 1 + (t : ℂ) * I by ring] at hnorm
  have hbase : 0 < ‖Gamma (1 + (t : ℂ) * I)‖ := norm_pos_iff.mpr
    (Gamma_ne_zero_of_re_pos (by simp))
  exact (inv_anti₀ hbase hnorm).trans (norm_Gamma_one_add_im_inv_le t)

private def gammaProductNorm (s : ℂ) (n : ℕ) : ℝ :=
  ∏ j ∈ range (n + 1), ‖s + (j : ℂ)‖

private theorem gammaProductNorm_pos {s : ℂ} (hs : 0 < s.re) (n : ℕ) : 0 < gammaProductNorm s n := by
  apply prod_pos
  intro j _
  have h : 0 < (s + (j : ℂ)).re := by
    simpa only [add_re, natCast_re] using add_pos_of_pos_of_nonneg hs (Nat.cast_nonneg (α := ℝ) j)
  exact h.trans_le (re_le_norm _)

private theorem norm_GammaSeq_eq (s : ℂ) {n : ℕ} (hn : 0 < n) :
    ‖GammaSeq s n‖ = ((n : ℝ) ^ s.re * n.factorial) / gammaProductNorm s n := by
  rw [GammaSeq, norm_div, norm_mul, norm_prod, Complex.norm_natCast, ← ofReal_natCast,
    norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
  rfl

private theorem gamma_linear_factor_cmp {a : ℝ} (ha : 1 ≤ a) (t : ℝ) (j : ℕ) :
    ‖((a : ℂ) + (t : ℂ) * I) + (j : ℂ)‖ * ‖(1 : ℂ) + (j : ℂ)‖ ≤
      ‖((1 : ℂ) + (t : ℂ) * I) + (j : ℂ)‖ * ‖(a : ℂ) + (j : ℂ)‖ := by
  have hnorm (b v : ℝ) : ‖((b : ℂ) + (v : ℂ) * I) + (j : ℂ)‖ ^ 2 = (b + j) ^ 2 + v ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [mul_re, mul_im]
    ring
  have hnorma : ‖(a : ℂ) + (j : ℂ)‖ ^ 2 = (a + j) ^ 2 := by simpa using hnorm a 0
  have hnorm1 : ‖(1 : ℂ) + (j : ℂ)‖ ^ 2 = (1 + j : ℝ) ^ 2 := by simpa using hnorm 1 0
  have hnorm1t : ‖((1 : ℂ) + (t : ℂ) * I) + (j : ℂ)‖ ^ 2 = (1 + j) ^ 2 + t ^ 2 := by
    simpa only [ofReal_one] using hnorm 1 t
  have ha₂ : (1 + j : ℝ) ^ 2 ≤ (a + j) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hsq : (‖((a : ℂ) + (t : ℂ) * I) + (j : ℂ)‖ * ‖(1 : ℂ) + (j : ℂ)‖) ^ 2 ≤
      (‖((1 : ℂ) + (t : ℂ) * I) + (j : ℂ)‖ * ‖(a : ℂ) + (j : ℂ)‖) ^ 2 := by
    rw [mul_pow, mul_pow, hnorm a t, hnorm1t, hnorma, hnorm1]
    nlinarith only [mul_le_mul_of_nonneg_right ha₂ (sq_nonneg t)]
  exact le_of_not_gt (fun h => (not_lt_of_ge hsq) (pow_lt_pow_left₀ h (by positivity) (by norm_num)))

 
 
theorem norm_Gamma_vertical_comparison {a : ℝ} (ha : 1 ≤ a) (t : ℝ) :
    ‖Gamma (a : ℂ)‖ * ‖Gamma (1 + (t : ℂ) * I)‖ ≤ ‖Gamma ((a : ℂ) + (t : ℂ) * I)‖ := by
  let a₀ : ℂ := a
  let aₜ : ℂ := (a : ℂ) + (t : ℂ) * I
  let oneₜ : ℂ := 1 + (t : ℂ) * I
  have ha₀ : 0 < a₀.re := by simpa [a₀] using (show 0 < a by linarith)
  have haₜ : 0 < aₜ.re := by simpa [aₜ, mul_re] using (show 0 < a by linarith)
  have hₜ : 0 < oneₜ.re := by simp [oneₜ, mul_re]
  have h₁ : 0 < (1 : ℂ).re := by simp
  have hleft := (GammaSeq_tendsto_Gamma a₀).norm.mul (GammaSeq_tendsto_Gamma oneₜ).norm
  have hright := (GammaSeq_tendsto_Gamma aₜ).norm.mul (GammaSeq_tendsto_Gamma 1).norm
  have hle : ∀ᶠ n : ℕ in atTop,
      ‖GammaSeq a₀ n‖ * ‖GammaSeq oneₜ n‖ ≤ ‖GammaSeq aₜ n‖ * ‖GammaSeq 1 n‖ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < n := hn
    have hprod : gammaProductNorm aₜ n * gammaProductNorm 1 n ≤
        gammaProductNorm a₀ n * gammaProductNorm oneₜ n := by
      simp only [gammaProductNorm, ← prod_mul_distrib]
      exact prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => (gamma_linear_factor_cmp ha t j).trans_eq (mul_comm _ _))
    have hre₁ : oneₜ.re = (1 : ℂ).re := by simp [oneₜ, mul_re]
    have hrea : aₜ.re = a₀.re := by simp [aₜ, a₀, mul_re]
    simp only [norm_GammaSeq_eq _ hn', hre₁, hrea, div_mul_div_comm]
    exact div_le_div_of_nonneg_left (by positivity)
      (mul_pos (gammaProductNorm_pos haₜ n) (gammaProductNorm_pos h₁ n)) hprod
  have hlim := le_of_tendsto_of_tendsto hleft hright hle
  simpa [a₀, aₜ, oneₜ] using hlim

theorem exists_gamma_vertical_strip_bound (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Icc 1 A, ∀ t : ℝ,
      ‖Gamma ((a : ℂ) + (t : ℂ) * I)‖⁻¹ ≤ C * Real.exp (Real.pi * |t| / 2) := by
  let err (a : ℝ) := ‖Gamma (a : ℂ)‖⁻¹
  have herr : Continuous err := by
    have h := (differentiable_one_div_Gamma.continuous.comp Complex.continuous_ofReal).norm
    simpa [err, Function.comp_def] using h
  obtain ⟨M, hM⟩ := ((isCompact_Icc.image herr).bddAbove : BddAbove (err '' Icc 1 A))
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a ha t
  have ha' : 0 < a := zero_lt_one.trans_le ha.1
  have hpos (u : ℝ) (hu : 0 < u) (t : ℝ) : 0 < ‖Gamma ((u : ℂ) + (t : ℂ) * I)‖ :=
    norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by simpa [mul_re] using hu))
  have hpos₀ : 0 < ‖Gamma (a : ℂ)‖ := by simpa using hpos a ha' 0
  have hpos₁ : 0 < ‖Gamma (1 + (t : ℂ) * I)‖ := by simpa using hpos 1 zero_lt_one t
  have hr := inv_anti₀ (mul_pos hpos₀ hpos₁) (norm_Gamma_vertical_comparison ha.1 t)
  rw [mul_inv] at hr
  have herrM : err a ≤ max M 1 := (hM (mem_image_of_mem _ ha)).trans (le_max_left _ _)
  exact hr.trans (mul_le_mul herrM (norm_Gamma_one_add_im_inv_le t) (by positivity)
    ((zero_le_one.trans (le_max_right _ _))))

private theorem regularizedHGFun_zero_one_parameter (s z : ℂ) :
    regularizedHGFun 0 {s} z = ∑' j : ℕ, z ^ j * regularizedHGFunCoeff 0 {s} j := by
  unfold regularizedHGFun regularizedHGFunSeries
  rw [← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq]
  apply tsum_congr
  intro j
  rw [smul_eq_mul, mul_comm]

  
theorem norm_besselJ_le_of_gamma_bounds (s : ℂ) {x : ℝ} (hx : 0 < x) {M : ℝ}
    (hγ : ∀ j : ℕ, ‖Gamma (s + 1 + j)‖⁻¹ ≤ M) :
    ‖besselJ s x‖ ≤ (x / 2) ^ s.re * (M * Real.exp ((x / 2) ^ 2)) := by
  let w : ℂ := -((↑(x / 2) : ℂ) ^ 2)
  let v : ℝ := (x / 2) ^ 2
  have hw : ‖w‖ = v := by simp [w, v, norm_pow, abs_of_pos hx]
  have hcoeff (j : ℕ) : ‖regularizedHGFunCoeff 0 {s + 1} j‖ ≤ M / j.factorial := by
    simp only [regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
      Multiset.map_singleton, Multiset.prod_singleton, one_div, norm_inv, norm_mul, Complex.norm_natCast, mul_inv]
    rw [div_eq_mul_inv, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hγ j) (by positivity)
  have hHG : ‖regularizedHGFun 0 {s + 1} w‖ ≤ M * Real.exp v := by
    rw [regularizedHGFun_zero_one_parameter]
    have hsum : Summable (fun j => ‖w ^ j * regularizedHGFunCoeff 0 {s + 1} j‖) :=
      (summable_pow_mul_regularizedHGFunCoeff_zero (b := {s + 1}) w).norm
    calc
      _ ≤ ∑' j : ℕ, ‖w ^ j * regularizedHGFunCoeff 0 {s + 1} j‖ := norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' j : ℕ, M * (v ^ j / j.factorial) := by
        apply hsum.tsum_le_tsum _ ((Real.summable_pow_div_factorial v).mul_left M)
        intro j
        simp only [norm_mul, norm_pow, hw]
        calc
          _ ≤ v ^ j * (M / j.factorial) := mul_le_mul_of_nonneg_left (hcoeff j) (by positivity)
          _ = _ := by ring
      _ = _ := by rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hbase : ‖(↑(x / 2) : ℂ) ^ s‖ = (x / 2) ^ s.re :=
    norm_cpow_eq_rpow_re_of_pos (by positivity) _
  rw [show besselJ s x = (↑(x / 2) : ℂ) ^ s * regularizedHGFun 0 {s + 1} w by simp [besselJ, w],
    norm_mul, hbase]
  exact mul_le_mul_of_nonneg_left hHG (by positivity)

theorem norm_besselJ_nat_add_im_le (n : ℕ) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖besselJ ((n : ℂ) + (t : ℂ) * I) x‖ ≤
      (x / 2) ^ n * Real.exp (Real.pi * |t| / 2 + (x / 2) ^ 2) := by
  have hγ (j : ℕ) : ‖Gamma ((n : ℂ) + (t : ℂ) * I + 1 + j)‖⁻¹ ≤ Real.exp (Real.pi * |t| / 2) := by
    rw [show (n : ℂ) + (t : ℂ) * I + 1 + (j : ℂ) = (↑(n + j) : ℂ) + 1 + (t : ℂ) * I by push_cast; ring]
    exact norm_Gamma_int_add_im_inv_le (n + j) t
  simpa [mul_re, Real.exp_add] using norm_besselJ_le_of_gamma_bounds _ hx hγ

theorem exists_besselJ_vertical_strip_bound (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re ∈ Icc 0 A → ∀ x : ℝ, 0 < x →
      ‖besselJ s x‖ ≤ (x / 2) ^ s.re * (C * Real.exp (Real.pi * |s.im| / 2 + (x / 2) ^ 2)) := by
  obtain ⟨C, hC, hbound⟩ := exists_gamma_vertical_strip_bound (A + 1)
  refine ⟨C, hC, ?_⟩
  intro s hs x hx
  have hγ (j : ℕ) : ‖Gamma (s + 1 + j)‖⁻¹ ≤ C * Real.exp (Real.pi * |s.im| / 2) := by
    have hRe : 1 ≤ (s + 1).re := by simpa using hs.1
    have hpos : 0 < ‖Gamma (s + 1)‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by linarith))
    refine (inv_anti₀ hpos (norm_Gamma_le_norm_Gamma_add_of_one_le_re hRe j)).trans ?_
    have hmem : s.re + 1 ∈ Icc 1 (A + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs' : (↑(s.re + 1) : ℂ) + (s.im : ℂ) * I = s + 1 := by
      rw [ofReal_add, ofReal_one, add_right_comm, re_add_im]
    simpa only [hs'] using hbound (s.re + 1) hmem s.im
  simpa only [Real.exp_add, ← mul_assoc] using norm_besselJ_le_of_gamma_bounds s hx hγ

theorem norm_integral_besselJ_nat_add_im_le (n : ℕ) {x : ℝ} (hx : 0 < x)
    (W : ℝ → ℂ) (hW : Measurable W) (τ : ℝ → ℝ)
    (hJ : Measurable (fun t : ℝ => besselJ ((n : ℂ) + (τ t : ℂ) * I) x))
    (hmajorant : Integrable (fun t : ℝ => ‖W t‖ * Real.exp (Real.pi * |τ t| / 2))) :
    ‖∫ t : ℝ, W t * besselJ ((n : ℂ) + (τ t : ℂ) * I) x‖ ≤
      ((x / 2) ^ n * Real.exp ((x / 2) ^ 2)) * ∫ t : ℝ, ‖W t‖ * Real.exp (Real.pi * |τ t| / 2) := by
  let C := (x / 2) ^ n * Real.exp ((x / 2) ^ 2)
  let f (t : ℝ) := W t * besselJ ((n : ℂ) + (τ t : ℂ) * I) x
  have hpoint (t : ℝ) : ‖f t‖ ≤ C * (‖W t‖ * Real.exp (Real.pi * |τ t| / 2)) := by
    change ‖W t * besselJ ((n : ℂ) + (τ t : ℂ) * I) x‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_besselJ_nat_add_im_le n (τ t) hx) (norm_nonneg _)).trans ?_
    rw [Real.exp_add]
    dsimp only [C]
    exact le_of_eq (by ring)
  have hint : Integrable f :=
    (hmajorant.const_mul C).mono' (hW.mul hJ).aestronglyMeasurable (Filter.Eventually.of_forall hpoint)
  refine (norm_integral_le_integral_norm f).trans ?_
  rw [← integral_const_mul]
  exact integral_mono hint.norm (hmajorant.const_mul C) hpoint

 
 
theorem analyticAt_besselJ_order {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : -1 < s.re) :
    AnalyticAt ℂ (fun w : ℂ => besselJ w x) s := by
  let c (j : ℕ) (w : ℂ) := (Gamma (w + 1 + j))⁻¹
  have hc (j : ℕ) : Differentiable ℂ (c j) :=
    differentiable_one_div_Gamma.comp ((differentiable_id.add_const 1).add_const (j : ℂ))
  let M := ‖c 0 s‖ + ‖c 1 s‖ + 1
  let U := {w : ℂ | -1 < w.re} ∩ {w : ℂ | ‖c 0 w‖ < M} ∩ {w : ℂ | ‖c 1 w‖ < M}
  have hU : IsOpen U :=
    ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt (hc 0).continuous.norm continuous_const)).inter
      (isOpen_lt (hc 1).continuous.norm continuous_const)
  have hsU : s ∈ U := by
    refine ⟨⟨hs, ?_⟩, ?_⟩
    · change ‖c 0 s‖ < M
      dsimp only [M]
      linarith [norm_nonneg (c 1 s)]
    · change ‖c 1 s‖ < M
      dsimp only [M]
      linarith [norm_nonneg (c 0 s)]
  have hUbound (w : ℂ) (hw : w ∈ U) (j : ℕ) : ‖c j w‖ ≤ M := by
    cases j with
    | zero => exact hw.1.2.le
    | succ j =>
      have hRe : 1 ≤ (w + 1 + (1 : ℂ)).re := by
        have h : -1 < w.re := hw.1.1
        simp only [add_re, one_re]
        linarith
      have hγ := norm_Gamma_le_norm_Gamma_add_of_one_le_re hRe j
      have hpos : 0 < ‖Gamma (w + 1 + (1 : ℂ))‖ :=
        norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by linarith))
      have hstep := inv_anti₀ hpos hγ
      change ‖(Gamma (w + 1 + (j.succ : ℕ)))⁻¹‖ ≤ M
      rw [norm_inv, Nat.cast_succ]
      have hw₁' : ‖c 1 w‖ ≤ M := (show ‖c 1 w‖ < M from hw.2).le
      have hw₁ : ‖Gamma (w + 1 + (1 : ℂ))‖⁻¹ ≤ M := by
        simpa only [c, norm_inv, Nat.cast_one] using hw₁'
      rw [show w + 1 + ((j : ℂ) + 1) = w + 1 + 1 + (j : ℂ) by ring]
      exact hstep.trans hw₁
  let z : ℂ := -((↑(x / 2) : ℂ) ^ 2)
  have hcoef (j : ℕ) (w : ℂ) : regularizedHGFunCoeff 0 {w + 1} j =
      ((j.factorial : ℂ)⁻¹) * c j w := by simp [regularizedHGFunCoeff, c, mul_comm]
  have hseries : DifferentiableOn ℂ (fun w => regularizedHGFun 0 {w + 1} z) U := by
    simp_rw [regularizedHGFun_zero_one_parameter, hcoef, ← mul_assoc]
    apply Complex.differentiableOn_tsum_of_summable_norm
      ((Real.summable_pow_div_factorial ‖z‖).mul_right M)
    · exact fun j => ((hc j).const_mul _).differentiableOn
    · exact hU
    · intro j w hw
      simp only [norm_mul, norm_pow, norm_inv, Complex.norm_natCast, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (hUbound w hw j) (by positivity)
  have hpow : Differentiable ℂ (fun w : ℂ => (↑(x / 2) : ℂ) ^ w) :=
    fun w => differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast (show 0 < x / 2 by positivity).ne'))
  rw [show (fun w => besselJ w (x : ℂ)) =
    (fun w : ℂ => (↑(x / 2) : ℂ) ^ w) * (fun w => regularizedHGFun 0 {w + 1} z) by
      funext w
      simp [besselJ, z]]
  exact (hpow.differentiableOn.mul hseries).analyticOnNhd hU s hsU

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module BesselJArgumentODE

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

private theorem regularizedHGFun_zero_singleton_tsum (s z : ℂ) :
    regularizedHGFun 0 {s} z = ∑' j : ℕ, z ^ j * regularizedHGFunCoeff 0 {s} j := by
  unfold regularizedHGFun regularizedHGFunSeries
  rw [← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq]
  apply tsum_congr
  intro j
  rw [smul_eq_mul, mul_comm]

private theorem regularizedHGFunCoeff_zero_singleton_succ (s : ℂ) (n : ℕ) :
    regularizedHGFunCoeff 0 {s} (n + 1) = regularizedHGFunCoeff 0 {s + 1} n / ((n : ℂ) + 1) := by
  simp only [regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  rw [show s + ((n : ℂ) + 1) = s + 1 + (n : ℂ) by ring]
  simp only [div_eq_mul_inv, mul_inv, one_mul]
  ring

set_option maxHeartbeats 800000 in
theorem hasDerivAt_regularizedHGFun_zero_singleton (s z : ℂ) :
    HasDerivAt (regularizedHGFun 0 {s}) (regularizedHGFun 0 {s + 1} z) z := by
  let c (j : ℕ) := regularizedHGFunCoeff 0 {s + 1} j
  let g (j : ℕ) (w : ℂ) := w ^ (j + 1) * (c j / ((j : ℂ) + 1))
  let g' (j : ℕ) (w : ℂ) := w ^ j * c j
  let R := ‖z‖ + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  let S := Metric.ball (0 : ℂ) R
  have hC : Summable (fun j => R ^ j * ‖c j‖) := by
    simpa only [c, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] using
      (summable_pow_mul_regularizedHGFunCoeff_zero (b := {s + 1}) (R : ℂ)).norm
  have hDiff (j : ℕ) (w : ℂ) : HasDerivAt (g j) (g' j w) w := by
    convert (((hasDerivAt_id w).pow (j + 1)).mul_const (c j / ((j : ℂ) + 1))) using 1
    · rfl
    · simp only [g', id_eq, Nat.add_sub_cancel, Nat.cast_succ, mul_one]
      have hj : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      field_simp
  have hDom (j : ℕ) (w : ℂ) (hw : w ∈ S) : ‖g' j w‖ ≤ R ^ j * ‖c j‖ := by
    have hw' : ‖w‖ < R := by simpa only [S, Metric.mem_ball, dist_zero_right] using hw
    simp only [g', norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw'.le _) (norm_nonneg _)
  have hSum₀ : Summable (fun j => g j (0 : ℂ)) := by simp [g]
  have hzS : z ∈ S := by simpa only [S, Metric.mem_ball, dist_zero_right, R] using lt_add_one ‖z‖
  have hS₀ : (0 : ℂ) ∈ S := Metric.mem_ball_self hR
  have hSum := hasDerivAt_tsum_of_isPreconnected hC Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected (fun j w _ => hDiff j w) hDom hS₀ hSum₀ hzS
  have hSumEq (w : ℂ) : regularizedHGFun 0 {s} w = regularizedHGFunCoeff 0 {s} 0 + ∑' j : ℕ, g j w := by
    let f (j : ℕ) := w ^ j * regularizedHGFunCoeff 0 {s} j
    have hf : Summable f := summable_pow_mul_regularizedHGFunCoeff_zero w
    calc
      _ = ∑' j, f j := regularizedHGFun_zero_singleton_tsum s w
      _ = (∑ j ∈ Finset.range 1, f j) + ∑' j, f (j + 1) := (hf.sum_add_tsum_nat_add 1).symm
      _ = _ := by
        rw [Finset.sum_range_one, show f 0 = regularizedHGFunCoeff 0 {s} 0 by simp [f]]
        congr 1
        apply tsum_congr
        intro j
        exact congrArg (w ^ (j + 1) * ·) (regularizedHGFunCoeff_zero_singleton_succ s j)
  have hForm : regularizedHGFun 0 {s} = fun w : ℂ => regularizedHGFunCoeff 0 {s} 0 + ∑' j : ℕ, g j w := funext hSumEq
  rw [hForm, regularizedHGFun_zero_singleton_tsum]
  exact hSum.const_add _

set_option maxHeartbeats 250000 in
 
 
theorem hasDerivAt_besselJ_positive_argument (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => besselJ ν (y : ℂ))
      (ν / (x : ℂ) * besselJ ν (x : ℂ) - besselJ (ν + 1) (x : ℂ)) x := by
  let z := (x : ℂ)
  let q := z / 2
  let arg (w : ℂ) := -(w / 2) ^ 2
  have hqRe : 0 < q.re := by dsimp only [q, z]; rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]; positivity
  have hq : q ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hqRe)
  have hz₀ : z ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hq₀ : q ≠ 0 := div_ne_zero hz₀ (by norm_num)
  have hBase : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) z := by
    exact (hasDerivAt_id z).div_const 2
  have hPowAdd : q ^ (ν + 1) = q ^ ν * q := by rw [Complex.cpow_add _ _ hq₀, Complex.cpow_one]
  have hPowSub : q ^ (ν - 1) * q = q ^ ν := by
    calc
      _ = q ^ (ν - 1) * q ^ (1 : ℂ) := by rw [Complex.cpow_one]
      _ = _ := by rw [← Complex.cpow_add _ _ hq₀, sub_add_cancel]
  have hEq : ν * q ^ (ν - 1) * (1 / 2 : ℂ) = ν / z * q ^ ν := by
    rw [← hPowSub]
    dsimp only [q]
    field_simp
  have hPower : HasDerivAt (fun w : ℂ => (w / 2) ^ ν) (ν / z * q ^ ν) z := by
    rw [← hEq]
    exact hBase.cpow_const (c := ν) hq
  have hArg : HasDerivAt arg (-q) z := by
    convert (hBase.pow 2).neg using 1
    norm_num [q, id_eq]
    ring
  have hG := hasDerivAt_regularizedHGFun_zero_singleton (ν + 1) (arg z)
  have hHG := hG.comp z hArg
  have hProd : HasDerivAt (besselJ ν)
      ((ν / z * q ^ ν) * regularizedHGFun 0 {ν + 1} (-q ^ 2) + q ^ ν *
        (regularizedHGFun 0 {ν + 1 + 1} (-q ^ 2) * (-q))) z := hPower.mul hHG
  have hValue : (ν / z * q ^ ν) * regularizedHGFun 0 {ν + 1} (-q ^ 2) + q ^ ν *
      (regularizedHGFun 0 {ν + 1 + 1} (-q ^ 2) * (-q)) = ν / z * besselJ ν z - besselJ (ν + 1) z := by
    change _ = ν / z * (q ^ ν * regularizedHGFun 0 {ν + 1} (-q ^ 2)) -
      q ^ (ν + 1) * regularizedHGFun 0 {ν + 1 + 1} (-q ^ 2)
    rw [hPowAdd]
    ring
  rw [hValue] at hProd
  exact hProd.comp_ofReal (z := x)

theorem besselJ_positive_argument_equation (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    let J (y : ℝ) := besselJ ν (y : ℂ)
    (x : ℂ) ^ 2 * deriv (deriv J) x + (x : ℂ) * deriv J x + ((x : ℂ) ^ 2 - ν ^ 2) * J x = 0 := by
  let J (y : ℝ) := besselJ ν (y : ℂ)
  let K (y : ℝ) := besselJ (ν + 1) (y : ℂ)
  let L (y : ℝ) := besselJ (ν + 1 + 1) (y : ℂ)
  let z := (x : ℂ)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hJ : HasDerivAt J (ν / z * J x - K x) x := hasDerivAt_besselJ_positive_argument ν hx
  have hK : HasDerivAt K ((ν + 1) / z * K x - L x) x := hasDerivAt_besselJ_positive_argument (ν + 1) hx
  have hQuot : HasDerivAt (fun y : ℝ => ν / (y : ℂ)) (-ν / z ^ 2) x := by
    have h : HasDerivAt (fun y : ℝ => y⁻¹) (-1 / x ^ 2) x := by
      exact (hasDerivAt_id x).inv hx.ne'
    convert h.ofReal_comp.const_mul ν using 1
    · funext y
      simp only [Complex.ofReal_inv, div_eq_mul_inv]
    · simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_pow, z]
      ring
  have hDiff : HasDerivAt (deriv J)
      ((-ν / z ^ 2) * J x + (ν / z) * (ν / z * J x - K x) - ((ν + 1) / z * K x - L x)) x := by
    have h := (hQuot.mul hJ).sub hK
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hasDerivAt_besselJ_positive_argument ν hy).deriv
  have hRec : 2 * (ν + 1) * K x = z * J x + z * L x := by
    have h := Complex.two_mul_self_mul_besselJ (ν + 1) z
    rwa [add_sub_cancel_right] at h
  change z ^ 2 * deriv (deriv J) x + z * deriv J x + (z ^ 2 - ν ^ 2) * J x = 0
  rw [hDiff.deriv, hJ.deriv]
  field_simp
  linear_combination -z * hRec

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module KuznetsovPositiveJBound

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

private def normalizedBesselJOrder (x : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-(s * (Real.log (x / 2) : ℂ))) * besselJ s x

private theorem analyticAt_normalizedBesselJOrder {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : -1 < s.re) :
    AnalyticAt ℂ (normalizedBesselJOrder x) s := by
  have hExp : AnalyticAt ℂ (fun z : ℂ => Complex.exp (-(z * (Real.log (x / 2) : ℂ)))) s := by fun_prop
  exact hExp.mul (analyticAt_besselJ_order hx hs)

private theorem exists_normalizedBesselJOrder_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
      ∀ s : ℂ, ‖s‖ ≤ 3 → -(3 / 4 : ℝ) ≤ s.re → ‖normalizedBesselJOrder x s‖ ≤ M := by
  let c (j : ℕ) (s : ℂ) := (Gamma (s + 1 + j))⁻¹
  have hc (j : ℕ) : Continuous (fun s => ‖c j s‖) :=
    (differentiable_one_div_Gamma.comp ((differentiable_id.add_const 1).add_const (j : ℂ))).continuous.norm
  have hBound (j : ℕ) : ∃ A : ℝ, ∀ s : ℂ, ‖s‖ ≤ 3 → ‖c j s‖ ≤ A := by
    obtain ⟨A, hA⟩ := ((isCompact_closedBall (0 : ℂ) 3).image (hc j)).bddAbove
    exact ⟨A, fun s hs => hA (mem_image_of_mem _ (by simpa only [Metric.mem_closedBall, dist_zero_right] using hs))⟩
  obtain ⟨A₀, h₀⟩ := hBound 0
  obtain ⟨A₁, h₁⟩ := hBound 1
  let C := max 1 (max A₀ A₁)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C * Real.exp (1 / 4), mul_pos hC (Real.exp_pos _), fun x hx hx₁ s hs hre => ?_⟩
  have hγ (j : ℕ) : ‖Gamma (s + 1 + j)‖⁻¹ ≤ C := by
    cases j with
    | zero =>
      have h : ‖c 0 s‖ ≤ C := (h₀ s hs).trans ((le_max_left _ _).trans (le_max_right _ _))
      simpa only [c, norm_inv, Nat.cast_zero] using h
    | succ j =>
      have hRe : 1 ≤ (s + 1 + (1 : ℂ)).re := by simp only [Complex.add_re, Complex.one_re]; linarith
      have hPos : 0 < ‖Gamma (s + 1 + (1 : ℂ))‖ :=
        norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (zero_lt_one.trans_le hRe))
      rw [Nat.cast_succ, show s + 1 + ((j : ℂ) + 1) = s + 1 + 1 + (j : ℂ) by ring]
      have h : ‖c 1 s‖ ≤ C := (h₁ s hs).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact (inv_anti₀ hPos (norm_Gamma_le_norm_Gamma_add_of_one_le_re hRe j)).trans
        (by simpa only [c, norm_inv, Nat.cast_one] using h)
  have hJ := norm_besselJ_le_of_gamma_bounds s hx hγ
  have hPos : 0 < x / 2 := by positivity
  have hExp : (x / 2) ^ s.re = Real.exp (Real.log (x / 2) * s.re) := Real.rpow_def_of_pos hPos _
  have hE : ‖Complex.exp (-(s * (Real.log (x / 2) : ℂ)))‖ =
      Real.exp (-(Real.log (x / 2) * s.re)) := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re, mul_comm]
  have hSq : (x / 2) ^ 2 ≤ 1 / 4 := by nlinarith only [hx, hx₁]
  rw [normalizedBesselJOrder, norm_mul, hE]
  refine (mul_le_mul_of_nonneg_left hJ (Real.exp_nonneg _)).trans ?_
  rw [hExp, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hSq) hC.le

private theorem normalizedBesselJOrder_deriv_le {M x : ℝ} (hx : 0 < x)
    (hBound : ∀ s : ℂ, ‖s‖ ≤ 3 → -(3 / 4 : ℝ) ≤ s.re → ‖normalizedBesselJOrder x s‖ ≤ M)
    {s : ℂ} (hs : ‖s‖ ≤ 2) (hRe : -(1 / 2 : ℝ) ≤ s.re) : ‖deriv (normalizedBesselJOrder x) s‖ ≤ 4 * M := by
  have hBox (z : ℂ) (hz : z ∈ Metric.closedBall s (1 / 4 : ℝ)) : ‖z‖ ≤ 3 ∧ -(3 / 4 : ℝ) ≤ z.re := by
    have hz' : ‖z - s‖ ≤ 1 / 4 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    have hRe' : -(1 / 4 : ℝ) ≤ (z - s).re :=
      (abs_le.mp ((Complex.abs_re_le_norm (z - s)).trans hz')).1
    have hNorm : ‖z‖ ≤ ‖z - s‖ + ‖s‖ := by simpa only [sub_add_cancel] using norm_add_le (z - s) s
    simp only [Complex.sub_re] at hRe'
    exact ⟨by linarith, by linarith⟩
  have hd : DiffContOnCl ℂ (normalizedBesselJOrder x) (Metric.ball s (1 / 4 : ℝ)) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hz' := hBox z (Metric.closure_ball_subset_closedBall hz)
    exact (analyticAt_normalizedBesselJOrder hx (by linarith [hz'.2])).differentiableAt.differentiableWithinAt
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4) hd
    (fun z hz => let h := hBox z (Metric.sphere_subset_closedBall hz); hBound z h.1 h.2)
  exact h.trans_eq (by ring)

private theorem besselJ_eq_exp_mul_normalized (x : ℝ) (s : ℂ) :
    besselJ s x = Complex.exp (s * (Real.log (x / 2) : ℂ)) * normalizedBesselJOrder x s := by
  rw [normalizedBesselJOrder, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem exists_besselJ_order_deriv_bound_small_argument :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → x ≤ 1 → ∀ a : ℝ, 0 ≤ a → a ≤ 1 / 2 →
      ∀ s : ℂ, ‖s‖ ≤ 2 → |s.re| ≤ a →
        ‖deriv (fun w : ℂ => besselJ w x) s‖ ≤
          C * (4 + |Real.log (x / 2)|) * (x / 2) ^ (-a) := by
  obtain ⟨C, hC, hBound⟩ := exists_normalizedBesselJOrder_bound
  refine ⟨C, hC, fun x hx hx₁ a ha ha' s hs hre => ?_⟩
  let ℓ := Real.log (x / 2)
  let N := normalizedBesselJOrder x
  have hRe : -(1 / 2 : ℝ) ≤ s.re := (neg_le_neg ha').trans (abs_le.mp hre).1
  have hN := hBound x hx hx₁ s (hs.trans (by norm_num)) (by linarith)
  have hN' := normalizedBesselJOrder_deriv_le hx (hBound x hx hx₁) hs hRe
  have hNd := (analyticAt_normalizedBesselJOrder hx (show -1 < s.re by linarith)).differentiableAt.hasDerivAt
  have hE := ((hasDerivAt_id s).mul_const (ℓ : ℂ)).cexp
  have hJ : HasDerivAt (fun w : ℂ => besselJ w x)
      (Complex.exp (s * (ℓ : ℂ)) * ((ℓ : ℂ) * N s + deriv N s)) s := by
    convert hE.mul hNd using 1
    · funext w
      exact besselJ_eq_exp_mul_normalized x w
    · simp only [id_eq, one_mul]
      ring
  have hℓ : ℓ ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
  have hEB : ‖Complex.exp (s * (ℓ : ℂ))‖ ≤ (x / 2) ^ (-a) := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    change s.re * ℓ ≤ ℓ * (-a)
    rw [mul_comm s.re]
    exact mul_le_mul_of_nonpos_left (abs_le.mp hre).1 hℓ
  rw [hJ.deriv, norm_mul]
  calc
    _ ≤ (x / 2) ^ (-a) * (‖(ℓ : ℂ) * N s‖ + ‖deriv N s‖) :=
      mul_le_mul hEB (norm_add_le _ _) (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)
    _ ≤ (x / 2) ^ (-a) * (|ℓ| * C + 4 * C) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hN (abs_nonneg _)) hN') (by positivity)
    _ = _ := by dsimp only [ℓ]; ring

private theorem norm_besselJ_order_difference_le {x a D : ℝ} (hx : 0 < x) (ha' : a ≤ 1 / 2)
    (hD : ∀ s : ℂ, ‖s‖ ≤ 2 → |s.re| ≤ a → ‖deriv (fun w : ℂ => besselJ w x) s‖ ≤ D)
    {s : ℂ} (hs : ‖s‖ ≤ 2) (hs' : |s.re| ≤ a) :
    ‖besselJ s x - besselJ (-s) x‖ ≤ 2 * D * ‖s‖ := by
  let J (w : ℂ) := besselJ w x
  let F (u : ℝ) := J ((u : ℂ) * s)
  let F' (u : ℝ) := deriv J ((u : ℂ) * s) * s
  have hBox (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) : ‖(u : ℂ) * s‖ ≤ 2 ∧ |((u : ℂ) * s).re| ≤ a := by
    have hu' : |u| ≤ 1 := abs_le.mpr hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, abs_mul]
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) hu').trans hs,
      (mul_le_of_le_one_left (abs_nonneg _) hu').trans hs'⟩
  have hDer (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) : HasDerivWithinAt F (F' u) (Icc (-1 : ℝ) 1) u := by
    have hRe : -1 < ((u : ℂ) * s).re := by linarith [(abs_le.mp (hBox u hu).2).1]
    have hd := (analyticAt_besselJ_order hx hRe).differentiableAt.hasDerivAt.comp (u : ℂ)
      ((hasDerivAt_id (u : ℂ)).mul_const s)
    simpa only [F, F', J, id_eq, one_mul, Function.comp_def] using hd.comp_ofReal.hasDerivWithinAt
  have hBound (u : ℝ) (hu : u ∈ Ico (-1 : ℝ) 1) : ‖F' u‖ ≤ D * ‖s‖ := by
    have h := hBox u (Ico_subset_Icc_self hu)
    exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hD _ h.1 h.2) (norm_nonneg _))
  have hDiff := norm_image_sub_le_of_norm_deriv_le_segment' hDer hBound 1 (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)
  calc
    ‖besselJ s x - besselJ (-s) x‖ = ‖F 1 - F (-1)‖ := by simp [F, J]
    _ ≤ D * ‖s‖ * (1 - (-1 : ℝ)) := hDiff
    _ = _ := by ring

 
 
def kuznetsovPositiveJKernel (t : ℂ) (x : ℝ) : ℂ :=
  if t = 0 then -8 * deriv (fun s : ℂ => besselJ s x) 0 else
    (2 * (Real.pi : ℂ) * I / Complex.sinh ((Real.pi : ℂ) * t)) *
      (besselJ (2 * I * t) x - besselJ (-(2 * I * t)) x)

theorem exists_kuznetsovPositiveJKernel_exceptional_small_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 / 4 → ∀ x : ℝ, 0 < x → x ≤ 1 →
      ‖kuznetsovPositiveJKernel ((σ : ℂ) * I) x‖ ≤ C * (4 + |Real.log (x / 2)|) * (x / 2) ^ (-(2 * σ)) := by
  obtain ⟨C, hC, hB⟩ := exists_besselJ_order_deriv_bound_small_argument
  refine ⟨4 * Real.pi * C, by positivity, fun σ hσ hσ' x hx hx' => ?_⟩
  let a := 2 * σ
  let D := C * (4 + |Real.log (x / 2)|) * (x / 2) ^ (-a)
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have ha' : a ≤ 1 / 2 := by dsimp only [a]; linarith
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hDer := hB x hx hx' a ha ha'
  change _ ≤ 4 * Real.pi * C * (4 + |Real.log (x / 2)|) * (x / 2) ^ (-a)
  by_cases h₀ : σ = 0
  · have hD0 := hDer 0 (by norm_num) (by simp [ha])
    have hNu : (σ : ℂ) * I = 0 := by simp [h₀]
    rw [hNu, kuznetsovPositiveJKernel, ite_eq_left rfl, norm_mul,
      show ‖(-8 : ℂ)‖ = (8 : ℝ) by simp]
    refine (mul_le_mul_of_nonneg_left hD0 (by norm_num)).trans ?_
    calc
      8 * D ≤ (4 * Real.pi) * D := mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) hD
      _ = _ := by dsimp only [D]; ring
  · have hσ₀ : 0 < σ := lt_of_le_of_ne hσ (Ne.symm h₀)
    have ha₀ : 0 < a := by dsimp only [a]; positivity
    have hν : 2 * I * ((σ : ℂ) * I) = -(a : ℂ) := by
      calc
        _ = (2 * (σ : ℂ)) * I ^ 2 := by ring
        _ = _ := by rw [Complex.I_sq, mul_neg_one]; push_cast [a]; ring
    let s : ℂ := -(a : ℂ)
    have hsN : ‖s‖ = a := by simp [s, abs_of_nonneg ha]
    have hsRe : |s.re| = a := by simp [s, abs_of_nonneg ha]
    have hDiff := norm_besselJ_order_difference_le hx ha' hDer
      (s := s) (hsN.trans_le (ha'.trans (by norm_num))) hsRe.le
    have hSin : a ≤ Real.sin (Real.pi * σ) := by
      have h := Real.le_sin_mul ha (ha'.trans (by norm_num))
      convert h using 2
      dsimp only [a]
      ring
    have hS : ‖Complex.sinh ((Real.pi : ℂ) * ((σ : ℂ) * I))‖ = Real.sin (Real.pi * σ) := by
      rw [← mul_assoc, Complex.sinh_mul_I, norm_mul, norm_I, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_sin,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha.trans hSin)]
    have hNu : (σ : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr h₀) Complex.I_ne_zero
    rw [kuznetsovPositiveJKernel, ite_eq_right hNu, hν, norm_mul, norm_div, hS]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg Real.pi_pos.le, norm_I, mul_one]
    change (2 * Real.pi / Real.sin (Real.pi * σ)) * ‖besselJ s x - besselJ (-s) x‖ ≤ _
    refine (mul_le_mul (div_le_div_of_nonneg_left (by positivity) ha₀ hSin)
      (hDiff.trans_eq (by rw [hsN])) (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp [ha₀.ne']
    ring

private theorem norm_complex_sinh_real_parameter (t : ℝ) :
    ‖Complex.sinh ((Real.pi : ℂ) * (t : ℂ))‖ = Real.sinh (Real.pi * |t|) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh, Complex.norm_real, Real.norm_eq_abs, Real.abs_sinh,
    abs_mul, abs_of_nonneg Real.pi_pos.le]

theorem exists_kuznetsovPositiveJKernel_regular_small_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t x : ℝ, 0 < x → x ≤ 1 →
      ‖kuznetsovPositiveJKernel (t : ℂ) x‖ ≤ C * (4 + |Real.log (x / 2)|) := by
  obtain ⟨C, hC, hB⟩ := exists_besselJ_order_deriv_bound_small_argument
  let M := 8 * C + 16 * Real.pi * Real.exp (1 / 4)
  refine ⟨M, by dsimp only [M]; positivity, fun t x hx hx' => ?_⟩
  let D := C * (4 + |Real.log (x / 2)|)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hDer : ∀ s : ℂ, ‖s‖ ≤ 2 → |s.re| ≤ 0 → ‖deriv (fun w : ℂ => besselJ w x) s‖ ≤ D := by
    simpa only [D, neg_zero, Real.rpow_zero, mul_one] using hB x hx hx' 0 le_rfl (by norm_num)
  have hDterm : 8 * D ≤ M * (4 + |Real.log (x / 2)|) := by
    rw [show 8 * D = (8 * C) * (4 + |Real.log (x / 2)|) by dsimp only [D]; ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  by_cases ht : t = 0
  · rw [ht, Complex.ofReal_zero, kuznetsovPositiveJKernel, ite_eq_left rfl, norm_mul,
      show ‖(-8 : ℂ)‖ = (8 : ℝ) by simp]
    exact (mul_le_mul_of_nonneg_left (hDer 0 (by norm_num) (by simp)) (by norm_num)).trans hDterm
  have hNZ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  let s : ℂ := 2 * I * (t : ℂ)
  have hsN : ‖s‖ = 2 * |t| := by
    simp [s, Complex.norm_real, Real.norm_eq_abs]
  have hsRe : |s.re| = 0 := by simp [s, Complex.mul_re, Complex.mul_im]
  have hPiT : 0 < Real.pi * |t| := mul_pos Real.pi_pos (abs_pos.mpr ht)
  rw [kuznetsovPositiveJKernel, ite_eq_right hNZ, norm_mul, norm_div, norm_complex_sinh_real_parameter]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le,
    norm_I, mul_one]
  change 2 * Real.pi / Real.sinh (Real.pi * |t|) * ‖besselJ s x - besselJ (-s) x‖ ≤ _
  by_cases ht₁ : |t| ≤ 1
  · have hs := norm_besselJ_order_difference_le hx (by norm_num : (0 : ℝ) ≤ 1 / 2) hDer
      (by rw [hsN]; linarith) hsRe.le
    have hS := Real.self_le_sinh_iff.mpr hPiT.le
    rw [hsN] at hs
    refine (mul_le_mul (div_le_div_of_nonneg_left (by positivity) hPiT hS) hs (norm_nonneg _) (by positivity)).trans ?_
    apply le_trans _ hDterm
    apply le_of_eq
    field_simp [Real.pi_ne_zero, (abs_pos.mpr ht).ne']
    ring
  · let p := Real.pi * |t|
    have hp : 1 ≤ p := by
      have h := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge ht₁)) Real.pi_pos.le
      dsimp only [p]
      linarith [Real.pi_gt_three]
    have hS : Real.exp p / 4 ≤ Real.sinh p := by
      have he : 2 ≤ Real.exp p := (show 2 ≤ p + 1 by linarith).trans (Real.add_one_le_exp p)
      have h₀ : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [Real.sinh_eq]
      linarith
    have hJ (u : ℝ) : ‖besselJ ((u : ℂ) * I) x‖ ≤ Real.exp (Real.pi * |u| / 2 + 1 / 4) := by
      have h := norm_besselJ_nat_add_im_le 0 u hx
      simp only [Nat.cast_zero, zero_add, pow_zero, one_mul] at h
      exact h.trans (Real.exp_le_exp.mpr (by nlinarith only [hx, hx']))
    have hJPos : ‖besselJ s x‖ ≤ Real.exp (p + 1 / 4) := by
      have hs' : s = ((2 * t : ℝ) : ℂ) * I := by dsimp only [s]; push_cast; ring
      rw [hs']
      convert hJ (2 * t) using 2
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp only [p]
      ring
    have hJNeg : ‖besselJ (-s) x‖ ≤ Real.exp (p + 1 / 4) := by
      have hs' : -s = ((2 * (-t) : ℝ) : ℂ) * I := by dsimp only [s]; push_cast; ring
      rw [hs']
      convert hJ (2 * (-t)) using 2
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp only [p]
      ring
    have hDiff : ‖besselJ s x - besselJ (-s) x‖ ≤ 2 * Real.exp (p + 1 / 4) :=
      (norm_sub_le _ _).trans ((add_le_add hJPos hJNeg).trans_eq (by ring))
    change (2 * Real.pi / Real.sinh p) * _ ≤ _
    refine (mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hS)
      hDiff (norm_nonneg _) (by positivity)).trans ?_
    have hA : 0 ≤ 16 * Real.pi * Real.exp (1 / 4) := by positivity
    calc
      _ = 16 * Real.pi * Real.exp (1 / 4) := by
        rw [Real.exp_add]
        field_simp
        ring
      _ ≤ M := le_add_of_nonneg_left (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by dsimp only [M]; positivity) (by linarith [abs_nonneg (Real.log (x / 2))])

theorem tendsto_kuznetsovPositiveJKernel_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℂ => kuznetsovPositiveJKernel t x) (𝓝[≠] 0) (𝓝 (kuznetsovPositiveJKernel 0 x)) := by
  let J (z : ℂ) := besselJ z x
  let P (z : ℂ) := J (2 * I * z) - J (-(2 * I * z))
  let G (z : ℂ) := Complex.sinh ((Real.pi : ℂ) * z)
  have hD : HasDerivAt J (deriv J 0) 0 :=
    (analyticAt_besselJ_order hx (s := 0) (by norm_num)).differentiableAt.hasDerivAt
  have hLin (k : ℂ) : HasDerivAt (fun w : ℂ => k * w) k 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℂ)).const_mul k
  have hJ (k : ℂ) : HasDerivAt (fun w : ℂ => J (k * w)) (deriv J 0 * k) 0 := by
    have hd : HasDerivAt J (deriv J 0) (k * 0) := by simpa only [mul_zero] using hD
    exact hd.comp 0 (hLin k)
  have hP : HasDerivAt P (4 * I * deriv J 0) 0 := by
    convert (hJ (2 * I)).sub (hJ (-(2 * I))) using 1
    · funext z
      simp only [P, Pi.sub_apply, neg_mul]
    · ring
  have hG : HasDerivAt G (Real.pi : ℂ) 0 := by
    have hg := (Complex.hasDerivAt_sinh ((Real.pi : ℂ) * 0)).comp 0 (hLin (Real.pi : ℂ))
    simpa only [G, Function.comp_def, mul_zero, Complex.cosh_zero, one_mul] using hg
  have hP₀ : P 0 = 0 := by simp [P]
  have hG₀ : G 0 = 0 := by simp [G]
  have htP : Tendsto (fun t : ℂ => t⁻¹ * P t) (𝓝[≠] 0) (𝓝 (4 * I * deriv J 0)) := by
    simpa only [zero_add, hP₀, sub_zero, smul_eq_mul] using hP.tendsto_slope_zero
  have htG : Tendsto (fun t : ℂ => t⁻¹ * G t) (𝓝[≠] 0) (𝓝 (Real.pi : ℂ)) := by
    simpa only [zero_add, hG₀, sub_zero, smul_eq_mul] using hG.tendsto_slope_zero
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hLim := (htP.div htG hπ).const_mul (2 * (Real.pi : ℂ) * I)
  have hVal : 2 * (Real.pi : ℂ) * I * (4 * I * deriv J 0 / (Real.pi : ℂ)) = kuznetsovPositiveJKernel 0 x := by
    rw [kuznetsovPositiveJKernel, ite_eq_left rfl]
    change _ = -8 * deriv J 0
    calc
      _ = (8 * I ^ 2) * deriv J 0 := by field_simp; ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [hVal] at hLim
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  change 2 * (Real.pi : ℂ) * I * ((t⁻¹ * P t) / (t⁻¹ * G t)) = kuznetsovPositiveJKernel t x
  rw [mul_div_mul_left _ _ (inv_ne_zero ht), kuznetsovPositiveJKernel, ite_eq_right ht]
  change 2 * (Real.pi : ℂ) * I * (P t / G t) = 2 * (Real.pi : ℂ) * I / G t * P t
  ring

private theorem continuousOn_kuznetsovPositiveJKernel_of_ne_zero {t : ℂ} (ht : t ≠ 0) {S : Set ℝ}
    (hS : ∀ x ∈ S, 0 < x) : ContinuousOn (kuznetsovPositiveJKernel t) S := by
  have hJ (ν : ℂ) : ContinuousOn (fun x : ℝ => besselJ ν (x : ℂ)) S := by
    intro x hx
    have h : (x : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (hS x hx))
    exact ((Complex.analyticAt_besselJ ν h).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  unfold kuznetsovPositiveJKernel
  simp only [ite_eq_right ht]
  exact continuousOn_const.mul ((hJ _).sub (hJ _))

private theorem aestronglyMeasurable_kuznetsovPositiveJKernel {X : ℝ} (hX : 0 < X) (t : ℂ) :
    AEStronglyMeasurable (kuznetsovPositiveJKernel t) (volume.restrict (Icc X (2 * X))) := by
  let S := Icc X (2 * X)
  have hPos (x : ℝ) (hx : x ∈ S) : 0 < x := hX.trans_le hx.1
  by_cases ht : t = 0
  · subst t
    let ε (j : ℕ) : ℂ := ((1 / ((j : ℝ) + 1) : ℝ) : ℂ)
    have hε (j : ℕ) : ε j ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hε₀ : Tendsto ε atTop (𝓝 (0 : ℂ)) := by
      have h := Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))
      simpa only [ε, Function.comp_def, Complex.ofReal_zero] using h.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    have hε₁ : Tendsto ε atTop (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hε₀, Eventually.of_forall hε⟩
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun j => kuznetsovPositiveJKernel (ε j)) (fun j => ?_) ?_
    · exact (continuousOn_kuznetsovPositiveJKernel_of_ne_zero (hε j) hPos).aestronglyMeasurable measurableSet_Icc
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc : MeasurableSet S)] with x hx
      exact (tendsto_kuznetsovPositiveJKernel_zero (hPos x hx)).comp hε₁
  · exact (continuousOn_kuznetsovPositiveJKernel_of_ne_zero ht hPos).aestronglyMeasurable measurableSet_Icc

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7KernelJ

-/
section
open Complex
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r7_radial_J (ν : ℂ) :
    R7RadialODE 1 (ν^2) (fun x => besselJ ν (x:ℂ)) := by
  let J (x : ℝ) := besselJ ν (x:ℂ)
  refine ⟨deriv J,deriv (deriv J),fun x hx => ?_⟩
  have h : (x:ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hx)
  have hj : AnalyticAt ℝ (besselJ ν) (x:ℂ) := (Complex.analyticAt_besselJ ν h).restrictScalars
  have hd : AnalyticAt ℝ J x := hj.comp (Complex.ofRealCLM.analyticAt x)
  refine ⟨hd.differentiableAt.hasDerivAt,hd.deriv.differentiableAt.hasDerivAt,?_⟩
  rw [one_mul]
  exact besselJ_positive_argument_equation ν hx

theorem r7_radial_positive {t : ℂ} (ht : t ≠ 0) :
    R7RadialODE 1 (-((2*t)^2)) (kuznetsovPositiveJKernel t) := by
  simp only [show kuznetsovPositiveJKernel t = fun x : ℝ =>
    (2 * (Real.pi : ℂ) * I / Complex.sinh ((Real.pi : ℂ) * t)) *
      (besselJ (2 * I * t) x - besselJ (-(2 * I * t)) x) by
      funext x; simp only [kuznetsovPositiveJKernel,if_neg ht]]
  have h := r7_radial_J (2*I*t)
  have h' := r7_radial_J (-(2*I*t))
  rw [neg_sq] at h'
  have heq : (2*I*t)^2 = -(2*t)^2 := by
    rw [mul_right_comm,mul_pow,I_sq,mul_neg_one]
  rw [heq] at h h'
  exact (h.sub h').const_mul _

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7KernelK

-/
section
open Filter MeasureTheory Set
open scoped Topology
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

private theorem one_add_sq_div_two_le_cosh (t : ℝ) : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
  have hs := Real.hasSum_cosh t
  rw [← hs.tsum_eq]
  have h := hs.summable.sum_le_tsum (Finset.range 2) (fun j _ => div_nonneg (by
    rw [pow_mul]; positivity) (by positivity))
  simpa [Finset.sum_range_succ, add_comm] using h

private theorem cosh_pow_mul_exp_neg_le_gaussian (j : ℕ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Real.cosh t ^ j * Real.exp (-x * Real.cosh t) ≤
      ((j.factorial : ℝ) / (x / 2) ^ j) * Real.exp (-(x / 4) * t ^ 2) := by
  let b : ℝ := x / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : 0 < b ^ j := pow_pos hb _
  have hC : 0 ≤ Real.cosh t := (Real.cosh_pos t).le
  have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < j.factorial)).mp
    (Real.pow_div_factorial_le_exp (b * Real.cosh t) (mul_nonneg hb.le hC) j)
  rw [mul_pow] at h1
  have hpow : Real.cosh t ^ j ≤ ((j.factorial : ℝ) / b ^ j) * Real.exp (b * Real.cosh t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb']
    simpa only [mul_comm] using h1
  have hshift : b * Real.cosh t + -x * Real.cosh t = -b * Real.cosh t := by dsimp [b]; ring
  calc
    _ ≤ (((j.factorial : ℝ) / b ^ j) * Real.exp (b * Real.cosh t)) * Real.exp (-x * Real.cosh t) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = ((j.factorial : ℝ) / b ^ j) * Real.exp (-b * Real.cosh t) := by rw [mul_assoc, ← Real.exp_add, hshift]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have ht : t ^ 2 / 2 ≤ Real.cosh t := by linarith [one_add_sq_div_two_le_cosh t]
      have h := mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hb.le)
      convert h using 1
      dsimp [b]
      ring

private theorem tendsto_cosh_pow_exp_neg_mul_cosh (j : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ => Real.cosh t ^ j * Real.exp (-x * Real.cosh t)) atTop (𝓝 0) := by
  have hpos : 0 < x / 4 := by positivity
  have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hm := (tendsto_const_mul_atTop_of_pos hpos).mpr hsq
  have he : Tendsto (fun t : ℝ => Real.exp (-(x / 4) * t ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm)
  exact squeeze_zero (fun _ => by positivity) (cosh_pow_mul_exp_neg_le_gaussian j hx)
    (by simpa only [mul_zero] using he.const_mul ((j.factorial : ℝ) / (x / 2) ^ j))

 
 
theorem maassBesselK_equation (r : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * maassBesselKDerivative r 2 x + x * maassBesselKDerivative r 1 x +
      (r ^ 2 - x ^ 2) * maassBesselKDerivative r 0 x = 0 := by
  let E (t : ℝ) := Real.exp (-x * Real.cosh t)
  let F (j : ℕ) (t : ℝ) := (-Real.cosh t) ^ j * E t * Real.cos (r * t)
  let G (t : ℝ) := E t * (-x * Real.sinh t * Real.cos (r * t) + r * Real.sin (r * t))
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hF (j : ℕ) : Integrable (F j) μ := by
    apply (integrable_cosh_pow_exp_neg_mul_cosh j hx).integrableOn.mono'
      (show Measurable (F j) from by dsimp only [F, E]; fun_prop).aestronglyMeasurable
    filter_upwards with t
    simp only [F, E, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg (Real.cosh_pos t).le,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hG (t : ℝ) : HasDerivAt G (x ^ 2 * F 2 t + x * F 1 t + (r ^ 2 - x ^ 2) * F 0 t) t := by
    have hE := ((Real.hasDerivAt_cosh t).const_mul (-x)).exp
    have harg := (hasDerivAt_id t).const_mul r
    have hs := (Real.hasDerivAt_sinh t).const_mul (-x)
    have hpoly := (hs.mul harg.cos).add (harg.sin.const_mul r)
    convert hE.mul hpoly using 1
    · funext u
      simp [G, E, Pi.mul_apply]
    · simp [E, F, pow_two, neg_mul, mul_neg]
      linear_combination
        (x ^ 2 * Real.exp (-(x * Real.cosh t)) * Real.cos (r * t)) * (Real.cosh_sq_sub_sinh_sq t)
  have hGnorm (t : ℝ) : ‖G t‖ ≤
      x * (Real.cosh t ^ 1 * E t) + |r| * (Real.cosh t ^ 0 * E t) := by
    have hsinh : |Real.sinh t| ≤ Real.cosh t := by
      have hs := Real.cosh_sq_sub_sinh_sq t
      rw [← sq_abs (Real.sinh t)] at hs
      by_contra! hh
      exact (not_lt_of_ge (show |Real.sinh t| ^ 2 ≤ Real.cosh t ^ 2 by linarith))
        (pow_lt_pow_left₀ hh (Real.cosh_pos t).le (by norm_num))
    dsimp only [G]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)).trans ?_
    simp only [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hx, pow_one, pow_zero, one_mul]
    have hcos : x * |Real.sinh t| * |Real.cos (r * t)| ≤ x * Real.cosh t :=
      (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans (mul_le_mul_of_nonneg_left hsinh hx.le)
    have hsin : |r| * |Real.sin (r * t)| ≤ |r| := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    dsimp only [E]
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hcos hsin) (Real.exp_nonneg (-x * Real.cosh t))]
  have hzero : Tendsto G atTop (𝓝 0) := by
    apply squeeze_zero_norm hGnorm
    simpa only [E, mul_zero, add_zero] using
      ((tendsto_cosh_pow_exp_neg_mul_cosh 1 hx).const_mul x).add
        ((tendsto_cosh_pow_exp_neg_mul_cosh 0 hx).const_mul |r|)
  have hInt : IntegrableOn (fun t => x ^ 2 * F 2 t + x * F 1 t + (r ^ 2 - x ^ 2) * F 0 t) (Ioi 0) :=
    (((hF 2).const_mul _).add ((hF 1).const_mul _)).add ((hF 0).const_mul _)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hG t) hInt hzero
  have hA : Integrable (fun t => x ^ 2 * F 2 t) μ := (hF 2).const_mul _
  have hB : Integrable (fun t => x * F 1 t) μ := (hF 1).const_mul _
  have hC : Integrable (fun t => (r ^ 2 - x ^ 2) * F 0 t) μ := (hF 0).const_mul _
  rw [show G 0 = 0 by simp [G], sub_zero] at h
  have hAB : (∫ t, x ^ 2 * F 2 t + x * F 1 t ∂μ) =
      (∫ t, x ^ 2 * F 2 t ∂μ) + (∫ t, x * F 1 t ∂μ) := integral_add hA hB
  have hABC : (∫ t, x ^ 2 * F 2 t + x * F 1 t + (r ^ 2 - x ^ 2) * F 0 t ∂μ) =
      (∫ t, x ^ 2 * F 2 t + x * F 1 t ∂μ) + (∫ t, (r ^ 2 - x ^ 2) * F 0 t ∂μ) := by
    simpa only [Pi.add_apply] using integral_add (hA.add hB) hC
  change (∫ t, x ^ 2 * F 2 t + x * F 1 t + (r ^ 2 - x ^ 2) * F 0 t ∂μ) = 0 at h
  rw [hABC, hAB] at h
  simpa only [integral_const_mul, F, E, μ, maassBesselKDerivative] using h

theorem r7_radial_K (r : ℝ) :
    R7RadialODE (-1) (-((r:ℂ)^2)) (eisensteinBesselK ((r:ℂ)*Complex.I)) := by
  refine ⟨fun x => ↑(maassBesselKDerivative r 1 x),
          fun x => ↑(maassBesselKDerivative r 2 x),fun x hx => ?_⟩
  have he : eisensteinBesselK ((r:ℂ)*Complex.I) =ᶠ[𝓝 x]
      fun y => (maassBesselKDerivative r 0 y:ℂ) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact eisensteinBesselK_imaginary r hy
  refine ⟨(maassBesselKDerivative_hasDerivAt r 0 hx).ofReal_comp.congr_of_eventuallyEq he,
    (maassBesselKDerivative_hasDerivAt r 1 hx).ofReal_comp,?_⟩
  have h := congrArg Complex.ofReal (maassBesselK_equation r hx)
  push_cast at h
  rw [eisensteinBesselK_imaginary r hx]
  linear_combination h

theorem r7_radial_K_twice (t : ℝ) :
    R7RadialODE (-1) (-((2*(t:ℂ))^2)) (eisensteinBesselK (2*Complex.I*(t:ℂ))) := by
  have h := r7_radial_K (2*t)
  push_cast at h
  rwa [mul_right_comm (2:ℂ)] at h

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7KernelHol

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex MeasureTheory Set NormedSpace
open scoped ComplexConjugate

noncomputable section

open BilateralLocal.Petersson

private theorem cuspPhase_norm (m : ℤ) (x : ℝ) : ‖cuspPhase m x‖ = 1 := by
  rw [cuspPhase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem besselJ_nat_twice_eq_peterssonSeries (j : ℕ) (v : ℂ) :
    besselJ (j : ℂ) (2 * v) =
      v ^ j * ∑' l : ℕ, (-v ^ 2) ^ l / ((l.factorial : ℂ) * ((j + l).factorial : ℂ)) := by
  rw [besselJ_def, mul_comm (2 : ℂ) v]
  dsimp only
  rw [mul_div_cancel_right₀ _ (by norm_num : (2 : ℂ) ≠ 0),
    Complex.cpow_natCast]
  congr 1
  unfold regularizedHGFun regularizedHGFunSeries
  rw [← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq]
  apply tsum_congr
  intro l
  have hG : Gamma ((j : ℂ) + 1 + (l : ℂ)) = ((j + l).factorial : ℂ) := by
    rw [show (j : ℂ) + 1 + (l : ℂ) = ((j + l : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  simp only [regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, smul_eq_mul, hG]
  ring

private theorem cuspPhase_neg_eq_conj (n : ℤ) (t : ℝ) : cuspPhase (-n) t = conj (cuspPhase n t) := by
  unfold cuspPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    Int.cast_neg]
  ring

private theorem cuspPhase_pow_nat (n : ℤ) (j : ℕ) (t : ℝ) :
    cuspPhase n t ^ j = cuspPhase ((j : ℤ) * n) t := by
  rw [cuspPhase, ← Complex.exp_nat_mul, cuspPhase]
  congr 1
  push_cast
  ring

private theorem cuspPhase_add_freq' (m n : ℤ) (t : ℝ) :
    cuspPhase (m + n) t = cuspPhase m t * cuspPhase n t := by
  unfold cuspPhase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

 
 
theorem besselJ_nat_twice_eq_cuspPhase_integral (n : ℕ) (v : ℝ) :
    besselJ (n : ℂ) (2 * (v : ℂ)) =
      ∫ t in Ico (0 : ℝ) 1,
        Complex.exp ((v : ℂ) * (cuspPhase 1 t - cuspPhase (-1) t)) * cuspPhase (-(n : ℤ)) t := by
  classical
  let S := Ico (0 : ℝ) 1
  let μ := (volume : Measure ℝ).restrict S
  let F (p : ℕ × ℕ) : ℂ := ((v : ℂ) ^ p.1 / (p.1.factorial : ℂ)) *
    ((-(v : ℂ)) ^ p.2 / (p.2.factorial : ℂ))
  let u (p : ℕ × ℕ) (t : ℝ) : ℂ := F p * cuspPhase ((p.1 : ℤ) - (p.2 : ℤ) - (n : ℤ)) t
  have hμ : μ univ = 1 := by simp [μ, S]
  have hFs : Summable (fun p => ‖F p‖) := by
    simpa only [F, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast, Complex.norm_real]
      using (Real.summable_pow_div_factorial ‖v‖).mul_of_nonneg
        (Real.summable_pow_div_factorial ‖v‖) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hu_norm (p : ℕ × ℕ) (t : ℝ) : ‖u p t‖ = ‖F p‖ := by
    dsimp only [u]
    rw [norm_mul, cuspPhase_norm, mul_one]
  have hu_int (p : ℕ × ℕ) : Integrable (u p) μ := by
    have : IsFiniteMeasure μ := ⟨by rw [hμ]; simp⟩
    exact (integrable_const ‖F p‖).mono' (by unfold u cuspPhase; fun_prop)
      (Filter.Eventually.of_forall fun t ↦ (hu_norm p t).le)
  have hu_int_norm : Summable (fun p ↦ ∫ t, ‖u p t‖ ∂μ) := by
    simpa [hu_norm, hμ, measureReal_def] using hFs
  have hrow (t : ℝ) : HasSum (fun p ↦ u p t)
      (Complex.exp ((v : ℂ) * (cuspPhase 1 t - cuspPhase (-1) t)) * cuspPhase (-(n : ℤ)) t) := by
    let A : ℂ := (v : ℂ) * cuspPhase 1 t
    let B : ℂ := -(v : ℂ) * cuspPhase (-1) t
    have hP : Summable (fun p : ℕ × ℕ ↦ (A ^ p.1 / (p.1.factorial : ℂ)) *
        (B ^ p.2 / (p.2.factorial : ℂ))) := by
      apply Summable.of_norm
      simpa [A, B, F, norm_mul, norm_pow, cuspPhase_norm] using hFs
    have h := ((expSeries_div_hasSum_exp A).mul (expSeries_div_hasSum_exp B) hP).mul_right
      (cuspPhase (-(n : ℤ)) t)
    simp only [← Complex.exp_eq_exp_ℂ] at h
    rw [← Complex.exp_add,
      show A + B = (v : ℂ) * (cuspPhase 1 t - cuspPhase (-1) t) by dsimp [A, B]; ring] at h
    convert h using 1
    funext p
    simp only [u, A, B, F, mul_pow, cuspPhase_pow_nat, mul_one, mul_neg_one]
    rw [sub_eq_add_neg, sub_eq_add_neg, cuspPhase_add_freq', cuspPhase_add_freq']
    ring
  have hInt (p : ℕ × ℕ) : (∫ t, u p t ∂μ) =
      if (p.1 : ℤ) - (p.2 : ℤ) - (n : ℤ) = 0 then F p else 0 := by
    dsimp only [u, μ, S]
    rw [integral_const_mul, integral_cuspPhase]
    split_ifs <;> simp
  have hi : (∫ t, Complex.exp ((v : ℂ) * (cuspPhase 1 t - cuspPhase (-1) t)) *
      cuspPhase (-(n : ℤ)) t ∂μ) = ∑' p, if (p.1 : ℤ) - (p.2 : ℤ) - (n : ℤ) = 0 then F p else 0 := by
    simp_rw [← (hrow _).tsum_eq, ← integral_tsum_of_summable_integral_norm hu_int hu_int_norm, hInt]
  let T : Set (ℕ × ℕ) := {p | (p.1 : ℤ) - (p.2 : ℤ) - (n : ℤ) = 0}
  let e : ℕ ≃ ↥T := {
    toFun j := ⟨(n + j, j), by simp [T]⟩
    invFun p := p.val.2
    left_inv _ := rfl
    right_inv p := by
      apply Subtype.ext
      apply Prod.ext
      · have hp := p.property
        change (p.val.1 : ℤ) - (p.val.2 : ℤ) - (n : ℤ) = 0 at hp
        change n + p.val.2 = p.val.1
        omega
      · rfl }
  have hcollected : (∑' p, if (p.1 : ℤ) - (p.2 : ℤ) - (n : ℤ) = 0 then F p else 0) =
      ∑' j : ℕ, F (n + j, j) := by
    calc
      _ = ∑' p, T.indicator F p := by simp only [T, Set.indicator, Set.mem_ofPred_eq]; congr 1; funext p; split_ifs <;> rfl
      _ = ∑' p : T, F p.val := (tsum_subtype T F).symm
      _ = _ := (e.tsum_eq (fun p : T ↦ F p.val)).symm
  change _ = ∫ t, _ ∂μ
  rw [hi, hcollected, besselJ_nat_twice_eq_peterssonSeries, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  dsimp only [F]
  rw [pow_add, show -(v : ℂ) ^ 2 = (v : ℂ) * -(v : ℂ) by ring, mul_pow]
  ring

 
 
theorem norm_besselJ_nat_real_le_one (n : ℕ) (x : ℝ) : ‖besselJ (n : ℂ) (x : ℂ)‖ ≤ 1 := by
  rw [show (x : ℂ) = 2 * ((x / 2 : ℝ) : ℂ) by push_cast; ring,
    besselJ_nat_twice_eq_cuspPhase_integral]
  refine (norm_setIntegral_le_of_norm_le_const (by simp : (volume : Measure ℝ) (Ico (0 : ℝ) 1) < ⊤)
    (C := 1) fun t _ ↦ ?_).trans_eq (by simp [measureReal_def])
  rw [norm_mul, cuspPhase_norm, mul_one, Complex.norm_exp]
  have hRe : ((↑(x / 2) : ℂ) * (cuspPhase 1 t - cuspPhase (-1) t)).re = 0 := by
    rw [show (-1 : ℤ) = -(1 : ℤ) by norm_num, cuspPhase_neg_eq_conj]
    simp [Complex.mul_re, Complex.sub_re]
  rw [hRe, Real.exp_zero]

end
end Goldbach.Dyadic2k.HighModulus
end

