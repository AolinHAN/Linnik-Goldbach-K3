import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Statement
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Selberg

section

noncomputable section
namespace WeakChenS1.Geo
open Filter Finset
open Goldbach.Dyadic2k.HighModulus

def tiny (H : ℕ) : ℝ := (H:ℝ)^(1/20000:ℝ)

structure Slow (H : ℕ) : Prop where
  big : 4 ≤ H
  const : 8 ≤ tiny H
  log : 1 + Real.log ((2*H:ℕ):ℝ) ≤ tiny H
  tau : ∀ t : ℕ, t≤4*H^2 → (t.divisors.card:ℝ) ≤ tiny H

theorem slow_eventually : ∀ᶠ H : ℕ in atTop, Slow H := by
  obtain ⟨a,ha⟩ := exists_nat_gt (120000:ℝ)
  have hap : 0 < a := by exact_mod_cast (show (0:ℝ) < a by linarith)
  have ht : Tendsto (fun H : ℕ => (H:ℝ)^(1/40000:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/40000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,ht.eventually (eventually_ge_atTop 120001),
    ht.eventually (eventually_ge_atTop ((a:ℝ)^(2^a:ℕ)))] with H hH h1 h2
  have h : (4:ℝ) ≤ H := by exact_mod_cast hH
  have hH1 : (1:ℝ) ≤ H := by linarith
  have hp : (0:ℝ) < H := by linarith
  have hh : tiny H = (H:ℝ)^(1/40000:ℝ) * (H:ℝ)^(1/40000:ℝ) := by
    rw [tiny,← Real.rpow_add hp]
    norm_num
  have hm : 4*(H:ℝ)^2 ≤ (H:ℝ)^3 := by
    rw [pow_succ]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  have hz {y : ℝ} (hy : 0≤y) (hY : y≤4*(H:ℝ)^2) {δ : ℝ} (hδ : 0≤δ)
      (hu : δ≤1/120000) : y^δ ≤ (H:ℝ)^(1/40000:ℝ) := by
    apply (Real.rpow_le_rpow hy (hY.trans hm) hδ).trans
    rw [← Real.rpow_natCast_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_le hH1
    norm_num
    linarith
  refine ⟨hH,?_,?_,?_⟩
  · rw [hh]
    nlinarith
  · have h3 : ((2*H:ℕ):ℝ) ≤ 4*(H:ℝ)^2 := by push_cast; nlinarith
    have hc := (Real.log_le_rpow_div (Nat.cast_nonneg (2*H))
      (by norm_num : (0:ℝ) < 1/120000)).trans
      (div_le_div_of_nonneg_right (hz (Nat.cast_nonneg _) h3 (by norm_num) le_rfl)
        (by norm_num))
    rw [hh]
    nlinarith
  · intro t hT
    rw [hh]
    by_cases ht : t = 0
    · rw [ht,Nat.divisors_zero,card_empty,Nat.cast_zero]
      positivity
    apply (card_divisors_le_rpow a t hap ht).trans
    apply mul_le_mul h2 _ (by positivity) (by positivity)
    have hT' : (t:ℝ) ≤ 4*(H:ℝ)^2 := by exact_mod_cast hT
    exact hz (Nat.cast_nonneg _) hT' (by positivity)
      (one_div_le_one_div_of_le (by norm_num) ha.le)

theorem Slow.tiny_one {H : ℕ} (h : Slow H) : 1 ≤ tiny H := by linarith [h.const]
theorem Slow.tiny_pos {H : ℕ} (h : Slow H) : 0 < tiny H := by linarith [h.const]
theorem Slow.huge {H : ℕ} (h : Slow H) : (4:ℝ) ≤ H := by exact_mod_cast h.big
theorem Slow.one {H : ℕ} (h : Slow H) : (1:ℝ) ≤ H := by linarith [h.huge]
theorem Slow.pos {H : ℕ} (h : Slow H) : 0 < H := lt_of_lt_of_le (by decide) h.big

theorem Slow.cost {H : ℕ} (h : Slow H) {L σ : ℕ} (hl : 0 < L) (hs : 0 < σ)
    (hL : L ≤ H) (hσ : σ ≤ H) :
    (L.divisors.card:ℝ) * (∑ d ∈ Icc 1 (2*H), loss L σ d) ≤ tiny H^3 := by
  have hl' : L ≤ 4*H^2 := by nlinarith [h.big]
  have hs' : L*σ ≤ 4*H^2 := (Nat.mul_le_mul hL hσ).trans (by nlinarith)
  have hd := loss_sum (Nat.mul_pos hl hs) (2*H)
  have h0 := h.tiny_pos
  calc
    _ ≤ (L.divisors.card:ℝ) * (tiny H * tiny H) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hd.trans <| (mul_le_mul_of_nonneg_left h.log (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (h.tau _ hs') h0.le)
    _ ≤ tiny H * (tiny H * tiny H) := mul_le_mul_of_nonneg_right (h.tau _ hl') (by positivity)
    _ = _ := by ring

end WeakChenS1.Geo
end

noncomputable section
namespace WeakChenS1.Geo
open MeasureTheory Filter Finset
open scoped ContDiff SchwartzMap FourierTransform
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

def geoProf (Y D : ℝ) (x : ℝ) : 𝓢(ℂ,ℂ) :=
  profile r6_CW_complex ((𝓕 r5DispersionSchwartzTest).smooth ⊤) Y D x

theorem geoProf_zero (Y : ℝ) {D : ℝ} (hd : 0 < D) :
    ∀ x < Real.exp (-6)/2*D, geoProf Y D x = 0 := by
  intro x hx
  exact profile_lower r6_CW_complex ((𝓕 r5DispersionSchwartzTest).smooth ⊤)
    (show (0:ℝ) < 1 by norm_num) (show (0:ℝ) < 2 by norm_num) hd
    (fun _ hA => r5_CW_support (fun h => hA (by simp only [h,Complex.ofReal_zero]))) Y x hx

theorem geoPhi_zero (Y : ℝ) {D : ℝ} (hd : 0 < D) (ξ : ℂ) :
    ∀ x < Real.exp (-6)/2*D, geoPhi Y D ξ x = 0 := by
  intro x hx
  change 𝓕 (geoProf Y D x) ξ = 0
  simp [geoProf_zero Y hd x hx]

theorem freq_dilate {T : Finset ℕ} {V : ℝ} {L : ℕ} (ht : freqBox T V) (hl : 0 < L) :
    freqBox (T.image (L * ·)) (L*V) := by
  have hL : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L from hl)
  have hV : 0 < V := by linarith [ht.1]
  refine ⟨ht.1.trans (le_mul_of_one_le_left hV.le hL),?_⟩
  intro n hn
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
  obtain ⟨h1,h2⟩ := ht.2 _ hk
  rw [Nat.cast_mul]
  exact ⟨mul_lt_mul_of_pos_left h1 (by positivity),
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg L)).trans_eq (by ring)⟩

def wave (U V : ℝ) (L : ℕ) (p : ℕ × ℕ) (ξ : ℂ) : ℂ :=
  phase ξ (leftCoord U p.1) * star (phase ξ (rightCoord (L*V) (L*p.2)))

theorem wave_norm (U V : ℝ) (L : ℕ) (p : ℕ × ℕ) (ξ : ℂ) :
    ‖wave U V L p ξ‖ = 1 := by
  rw [wave,norm_mul,norm_star,norm_phase,norm_phase,one_mul]

def physicalEntry (L r s e N : ℕ) (C : ℝ) (t τ : ℤ) (p : ℕ × ℕ) : ℂ :=
  ∑' c, r3GeoWeight e s (fun c => r5CW ((c:ℝ)/C)) r5DispersionSchwartzTest N τ p.1 c *
    geomTerm r s c (τ*t) (fun _ => 1) p.1 (L*p.2)

def entry (L r s : ℕ) (ε : ℤ) (U V Y D : ℝ) (p : ℕ × ℕ) (ξ : ℂ) : ℂ :=
  wave U V L p ξ * geom r s ε (geoPhi Y D ξ) p.1 (L*p.2)

theorem physical_eq {L r s e N : ℕ} {C : ℝ} (hl : 0 < L) (hr : 0 < r)
    (hs : 0 < s) (he : 0 < e) (hn : 0 < N) (hc : 0 < C)
    {U V : ℝ} {S T : Finset ℕ} (hS : freqBox S U) (hT : freqBox T V)
    (t τ : ℤ) {p : ℕ × ℕ} (hp : p ∈ S ×ˢ T) :
    let Y := dualScale τ e s C N U
    let D := xScale r s 0 C U (L*V)
    Integrable (entry L r s (τ*t) U V Y D p) volume ∧
      physicalEntry L r s e N C t τ p = ∫ ξ, entry L r s (τ*t) U V Y D p ξ := by
  let Y := dualScale τ e s C N U
  let D := xScale r s 0 C U (L*V)
  obtain ⟨hm,hk⟩ := mem_product.mp hp
  have hT' := freq_dilate hT hl
  have hU : 0 < U := by linarith [hS.1]
  have hV : 0 < V := by linarith [hT.1]
  have hd : 0 < D := xScale_pos hr hs 0 hc hU (by positivity)
  have hδ : 0 < Real.exp (-6)/2*D := by positivity
  have sep := schwartz_separation hr hs hδ (τ*t) p.1 (L*p.2)
    (leftCoord U p.1) (rightCoord (L*V) (L*p.2)) (geoProf Y D) (geoProf_zero Y hd)
  refine ⟨sep.2.1,Eq.trans ?_ sep.2.2⟩
  refine tsum_congr fun c => ?_
  have hx := profile_evaluation r6_CW_complex ((𝓕 r5DispersionSchwartzTest).smooth ⊤)
    hr hs he hc (show (0:ℝ) < N by positivity) hS hT' τ 0 hm
    (mem_image_of_mem (L * ·) hk) c
  simp only [pow_zero,one_mul] at hx
  exact congrArg (fun z => z * geomTerm r s c (τ*t) (fun _ => 1) p.1 (L*p.2)) hx.symm

def integrand (L r s : ℕ) (ε : ℤ) (U V Y D : ℝ) (S T : Finset ℕ)
    (a b : ℕ → ℂ) (ξ : ℂ) : ℂ :=
  ∑ p ∈ S ×ˢ T, a p.1 * star (b p.2) * entry L r s ε U V Y D p ξ

theorem complete_eq {L r σ e N C z : ℕ} (hl : 0 < L) (hr : 0 < r)
    (hs : 0 < σ) (he : 0 < e) (hn : 0 < N) (hc : 0 < C) (hz : 0 < z)
    {U V : ℝ} {S T : Finset ℕ} (hS : freqBox S U) (hT : freqBox T V)
    (t τ : ℤ) (a b : ℕ → ℂ) :
    let Y := dualScale τ e (z*σ) ((C:ℝ)/z) N U
    let D := xScale r (z*σ) 0 ((C:ℝ)/z) U (L*V)
    let F := integrand L r (z*σ) (τ*t) U V Y D S T a b
    Integrable F volume ∧ r6CompleteBox L r σ e N C z t τ S T a b = ∫ ξ, F ξ := by
  let Y := dualScale τ e (z*σ) ((C:ℝ)/z) N U
  let D := xScale r (z*σ) 0 ((C:ℝ)/z) U (L*V)
  let F := fun (p : ℕ × ℕ) (ξ : ℂ) => a p.1 * star (b p.2) * entry L r (z*σ) (τ*t) U V Y D p ξ
  have sep := fun p (hp : p ∈ S ×ˢ T) => physical_eq hl hr (Nat.mul_pos hz hs) he hn
    (show (0:ℝ) < (C:ℝ)/z by positivity) hS hT t τ hp
  have hi : ∀ p ∈ S ×ˢ T, Integrable (F p) volume :=
    fun p hp => (sep p hp).1.const_mul _
  refine ⟨integrable_finsetSum _ hi,?_⟩
  change _ = ∫ ξ, ∑ p ∈ S ×ˢ T, F p ξ
  rw [integral_finsetSum _ hi,r6CompleteBox,r3_box_tsum]
  · rw [sum_product]
    refine sum_congr rfl fun m hm => sum_congr rfl fun k hk => ?_
    unfold F
    rw [integral_const_mul]
    exact congrArg (_ * ·) (sep (m,k) (mem_product.mpr ⟨hm,hk⟩)).2
  · intro m _ c hc'
    simp only [r3GeoWeight,r6_complete_support hc hz _ hc',Complex.ofReal_zero,zero_mul]

end WeakChenS1.Geo
end

noncomputable section
namespace WeakChenS1.Geo
open MeasureTheory Filter Finset
open scoped ContDiff SchwartzMap FourierTransform
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

/-- An integrable majorant lets us use the same estimate without proving
    separate measurability of coefficients depending on the Fourier variable. -/
def Pay (F : ℂ → ℂ) (C : ℝ) : Prop :=
  ∃ W : ℂ → ℝ, (∀ ξ, ‖F ξ‖ ≤ W ξ) ∧ Integrable W volume ∧ (∫ ξ, W ξ) ≤ C

theorem Pay.zero {C : ℝ} (h : 0 ≤ C) : Pay (fun _ => 0) C :=
  ⟨fun _ => 0,fun _ => by simp,integrable_zero _ _ _,by simpa using h⟩

theorem Pay.mono {F : ℂ → ℂ} {C D : ℝ} (h : Pay F C) (hle : C ≤ D) : Pay F D := by
  obtain ⟨W,hw,hi,hc⟩ := h
  exact ⟨W,hw,hi,hc.trans hle⟩

theorem Pay.add {F G : ℂ → ℂ} {C D : ℝ} (h : Pay F C) (h' : Pay G D) :
    Pay (fun ξ => F ξ + G ξ) (C+D) := by
  obtain ⟨W,hw,hi,hc⟩ := h
  obtain ⟨V,hv,hj,hd⟩ := h'
  exact ⟨fun ξ => W ξ + V ξ,fun ξ =>
    (norm_add_le _ _).trans (add_le_add (hw ξ) (hv ξ)),hi.add hj,by
      rw [integral_add hi hj]
      exact add_le_add hc hd⟩

theorem Pay.sum {α : Type*} (S : Finset α) {F : α → ℂ → ℂ} {c : α → ℝ}
    (h : ∀ x ∈ S, Pay (F x) (c x)) :
    Pay (fun ξ => ∑ x ∈ S, F x ξ) (∑ x ∈ S, c x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Pay.zero (C:=0) le_rfl
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun x hx => h x (mem_insert_of_mem hx))

theorem Pay.integral {F : ℂ → ℂ} {C : ℝ} (h : Pay F C) (hi : Integrable F volume) :
    ‖∫ ξ, F ξ‖ ≤ C := by
  obtain ⟨W,hw,hj,hc⟩ := h
  exact (norm_integral_le_integral_norm F).trans
    ((integral_mono hi.norm hj hw).trans hc)

/-- Size before summation over Selberg divisors. -/
def target (H : ℕ) (U V P B F D : ℝ) :=
  (H:ℝ)^(1/2000:ℝ) * (max 1 D⁻¹ * (H:ℝ)^(1/4:ℝ) *
    (4 * Real.sqrt (tiny H) * Real.sqrt (U*V) / P *
      (Real.sqrt P * B + Real.sqrt U * Real.sqrt F)))

theorem target_nonneg {H : ℕ} {U V P B F D : ℝ} (hp : 0 ≤ P) (hb : 0 ≤ B) :
    0 ≤ target H U V P B F D := by
  unfold target
  positivity

theorem single_pay {H : ℕ} (h : SingleAt H)
    {r s A : ℕ} (hr : Odd r) (hs : Odd s) (hc : r.Coprime s)
    (ha : 0 < A) (hal : A ≤ H) (hp : ((r*s:ℕ):ℝ) ≤ (H:ℝ)^(49/100:ℝ))
    (hg : ((A.gcd (r*s)):ℝ) ≤ (H:ℝ)^(1/100000:ℝ))
    {ε : ℤ} (he : |ε| = 1) {D Y J : ℝ}
    (hd : (H:ℝ)^(-(10:ℝ)) ≤ D) (hD : D ≤ (H:ℝ)^(1/20000:ℝ))
    (hy : |Y| ≤ (H:ℝ)^(1/100000:ℝ)) (hj : J ≤ (H:ℝ)^4)
    {S : Finset ℕ} (hS : freqBox S J) (a : ℂ → ℕ → ℂ)
    {X : ℝ} (hx : 0 ≤ X)
    (hbound : ∀ ξ, Real.sqrt (1+J/((r*s:ℕ):ℝ)) * Real.sqrt (coeffSq S (a ξ)) /
      Real.sqrt ((r*s:ℕ):ℝ) ≤ X) :
    Pay (fun ξ => ∑ n ∈ S, a ξ n * geom r s ε (geoPhi Y D ξ) A n)
      ((H:ℝ)^(1/2000:ℝ) * (max 1 D⁻¹ * (H:ℝ)^(1/4:ℝ) * X)) := by
  obtain ⟨W,hw,hi,hw',hW⟩ := h _ _ _ hr hs hc ha hal hp hg ε he D Y J hd hD hy hj S hS
  let K := max 1 D⁻¹ * (H:ℝ)^(1/4:ℝ)
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨fun ξ => W ξ * (K * X),?_,hi.mul_const _,?_⟩
  · intro ξ
    apply (hW ξ (a ξ)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hbound ξ) hk) (hw ξ))
    unfold K
    exact le_of_eq (by ring)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hw' (mul_nonneg hk hx)

structure Box (H L r σ z : ℕ) (ε : ℤ) (U V D Y : ℝ) : Prop where
  slow : Slow H
  single : SingleAt H
  Lpos : 0 < L
  Lhigh : L ≤ H
  rodd : Odd r
  sodd : Odd σ
  zodd : Odd z
  coprime : r.Coprime (z * σ)
  Lcop : L.Coprime (r*σ)
  zsize : (z:ℝ) ≤ (H:ℝ)^(1/100000:ℝ)
  psize : ((r*(z*σ):ℕ):ℝ) ≤ (H:ℝ)^(49/100:ℝ)
  unit : |ε| = 1
  Uhigh : U ≤ H
  Vhigh : V ≤ H
  Dlow : (H:ℝ)^(-(10:ℝ)) ≤ D
  Dhigh : D ≤ (H:ℝ)^(1/20000:ℝ)
  Ysize : |Y| ≤ (H:ℝ)^(1/100000:ℝ)

section
variable {H L r σ z d j : ℕ} {ε : ℤ} {U V D Y B J : ℝ}
  {S T : Finset ℕ} {a : ℂ → ℕ × ℕ → ℂ} {b : ℕ → ℂ}
  {E : Pairs}

theorem Box.hsigma (h : Box H L r σ z ε U V D Y) : σ ≤ H := by
  have hc : σ ≤ r*(z*σ) := (Nat.le_mul_of_pos_left _ h.zodd.pos).trans
      (Nat.le_mul_of_pos_left _ h.rodd.pos)
  apply Nat.cast_le (α:=ℝ) |>.mp
  exact ((Nat.cast_le.mpr hc).trans h.psize).trans
    ((Real.rpow_le_rpow_of_exponent_le h.slow.one (by norm_num : (49/100:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _))

theorem Box.shrink (h : Box H L r σ z ε U V D Y)
    (hd : 0 < d) (hj : j∣L) (hj' : 0 < j) (hu : 0 < U) (hv : 0 < V)
    (hb : 0≤B) {F Z : ℝ} (hf : 0≤F) (hz : 0≤Z)
    (hj0 : 0≤J) (hJ : J ≤ 1+2*band U V L d j)
    (h1 : Z ≤ tiny H * (2*U/d * (2*V/stride L d * B^2)))
    (h2 : Z ≤ tiny H * (2*U/d * F)) :
    Real.sqrt (1+J/((r*moduli (z*σ) d j:ℕ):ℝ)) * Real.sqrt Z /
        Real.sqrt ((r*moduli (z*σ) d j:ℕ):ℝ) ≤
      4 * Real.sqrt (tiny H) * loss L σ d * Real.sqrt (U*V) / ((r*σ:ℕ):ℝ) *
        (Real.sqrt ((r*σ:ℕ):ℝ) * B + Real.sqrt U * Real.sqrt F) := by
  have hs := Nat.mul_pos h.zodd.pos h.sodd.pos
  have hr := h.rodd.pos
  have hp := Nat.mul_pos hr h.sodd.pos
  have hst := stride_pos L hd
  have hR := Nat.mul_pos hr (moduli_pos hs d j)
  have hf' : (d:ℝ)*stride L d ≤ (factor L d j:ℝ) := by
    exact_mod_cast (show d * stride L d ≤ factor L d j from Nat.le_mul_of_pos_right _ hj')
  have hx : 2*band U V L d j ≤ 2*(U*V)/(d*stride L d) := by
    rw [band,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hf'
  exact scale_bound (P:=((r*σ:ℕ):ℝ)) (R:=((r*moduli (z*σ) d j:ℕ):ℝ))
    (d:=(d:ℝ)) (u:=(stride L d:ℝ)) (g:=((L*σ).gcd d:ℝ)) (by positivity) (by exact_mod_cast (show 1 ≤ r*moduli (z*σ) d j from hR))
    (by positivity) (by exact_mod_cast (show 1 ≤ stride L d from hst)) (Nat.cast_nonneg _)
    hu hv hb h.slow.tiny_pos.le hf hz hj0
    (by exact_mod_cast rejoin h.Lcop hj hd hr hs) (by exact_mod_cast stride_scale L σ hd)
    (hJ.trans (add_le_add_right hx _)) h1 h2

theorem Box.band_high (h : Box H L r σ z ε U V D Y) (hu : 0 < U) (hv : 0 < V)
    (hd : 0 < d) (hj : 0 < j) (hJ : J ≤ 1+2*band U V L d j) : J ≤ (H:ℝ)^4 := by
  have hm : (1:ℝ) ≤ factor L d j := by
    exact_mod_cast (show 1 ≤ factor L d j from factor_pos L hd hj)
  have h' : band U V L d j ≤ (H:ℝ)^2 := by
    exact (div_le_self (mul_nonneg hu.le hv.le) hm).trans
      ((mul_le_mul h.Uhigh h.Vhigh hv.le (by positivity)).trans_eq (by ring))
  have h2 : (4:ℝ) ≤ (H:ℝ)^2 := by nlinarith [h.slow.huge]
  nlinarith

def block (r s L d j : ℕ) (ε : ℤ) (Y D : ℝ) (E : Pairs)
    (a : ℂ → ℕ × ℕ → ℂ) (ξ : ℂ) : ℂ :=
  ∑ p ∈ E, a ξ p * geom r (moduli s d j) ε (geoPhi Y D ξ)
    (sing L d j) (value L d j p)

theorem Box.one_band (h : Box H L r σ z ε U V D Y)
    (hd : 0 < d) (hj : 0 < j) (hj' : j∣L)
    (hs : freqBox S U) (ht : freqBox T V) (hs' : E ⊆ packetSet r L d j S T)
    (hE : freqBox (E.image (value L d j)) J) (hJ : J ≤ 1+2*band U V L d j)
    (hB : 0≤B) (hb : ∀ k ∈ T, ‖b k‖ ≤ B) (ha : ∀ ξ p, p ∈ E → ‖a ξ p‖ ≤ ‖b p.2‖) :
    Pay (block r (z*σ) L d j ε Y D E a)
      (loss L σ d * target H U V ((r*σ:ℕ):ℝ) B (coeffSq T b) D) := by
  by_cases h0 : E.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h0]
    have ht' := target_nonneg (H:=H) (U:=U) (V:=V) (F:=coeffSq T b) (D:=D)
      (Nat.cast_nonneg (r*σ)) hB
    have hzero : block r (z*σ) L d j ε Y D ∅ a = fun _ => 0 := by
      funext ξ
      simp only [block,sum_empty]
    rw [hzero]
    exact Pay.zero (mul_nonneg (show 0 ≤ loss L σ d by unfold loss; positivity) ht')
  obtain ⟨p,hp⟩ := h0
  have hjc := (packet_mem (hs' hp)).2.2.2.2.2.2.1
  have hu := freq_pos hs
  have hv := freq_pos ht
  have hP := Nat.mul_pos h.zodd.pos h.sodd.pos
  have hrp := Nat.mul_pos h.rodd.pos hP
  have hsmod := moduli_dvd (z*σ) d j
  have hx := (h.zodd.mul h.sodd).of_dvd_nat hsmod
  have hc := h.coprime.coprime_dvd_right hsmod
  have hal := (Nat.le_of_dvd h.Lpos (sing_dvd hjc)).trans h.Lhigh
  have hsm : ((r*moduli (z*σ) d j:ℕ):ℝ) ≤ (H:ℝ)^(49/100:ℝ) :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hrp (mul_dvd_mul_left _ hsmod))).trans h.psize
  have hsg : ((sing L d j).gcd (r*moduli (z*σ) d j):ℝ) ≤ (H:ℝ)^(1/100000:ℝ) :=
    (Nat.cast_le.mpr (Nat.le_of_dvd h.zodd.pos (level_gcd h.Lcop hjc))).trans h.zsize
  let X := 4 * Real.sqrt (tiny H) * loss L σ d * Real.sqrt (U*V) / ((r*σ:ℕ):ℝ) *
    (Real.sqrt ((r*σ:ℕ):ℝ) * B + Real.sqrt U * Real.sqrt (coeffSq T b))
  have hx0 : 0 ≤ X := by unfold X loss; positivity
  let A := fun ξ => folded (value L d j) E (a ξ)
  have hza : ∀ ξ, Real.sqrt (1+J/((r*moduli (z*σ) d j:ℕ):ℝ)) *
      Real.sqrt (coeffSq (E.image (value L d j)) (A ξ)) /
      Real.sqrt ((r*moduli (z*σ) d j:ℕ):ℝ) ≤ X := by
    intro ξ
    have hz := packet_both hs ht h.Uhigh h.Vhigh hd hs' (a ξ) b (ha ξ) hb h.slow.tiny_pos.le
      h.slow.tau
    exact h.shrink (F:=coeffSq T b) (Z:=coeffSq (E.image (value L d j)) (A ξ))
      hd hj' hj hu hv hB (coeffSq_nonneg _ _) (coeffSq_nonneg _ _)
      (freq_pos hE).le hJ hz.1 hz.2
  have hp' := single_pay h.single h.rodd hx hc (sing_pos h.Lpos hj hjc) hal hsm hsg
    h.unit h.Dlow h.Dhigh h.Ysize (h.band_high hu hv hd hj hJ) hE A hx0 hza
  have heq : block r (z*σ) L d j ε Y D E a =
      fun ξ => ∑ n ∈ E.image (value L d j),
        A ξ n * geom r (moduli (z*σ) d j) ε (geoPhi Y D ξ) (sing L d j) n := by
    funext ξ
    exact (folded_mul _ _ _ _).symm
  rw [heq]
  apply hp'.mono
  unfold target X
  exact le_of_eq (by ring)

end

section
variable {H L r σ z d j : ℕ} {ε : ℤ} {U V D Y B : ℝ}
  {S T : Finset ℕ} {a : ℂ → ℕ × ℕ → ℂ} {b : ℕ → ℂ}

theorem Box.bands (h : Box H L r σ z ε U V D Y)
    (hd : 0 < d) (hj : 0 < j) (hj' : j∣L)
    (hs : freqBox S U) (ht : freqBox T V)
    (hB : 0≤B) (hb : ∀ k ∈ T, ‖b k‖ ≤ B)
    (ha : ∀ ξ p, p ∈ packetSet r L d j S T → ‖a ξ p‖ ≤ ‖b p.2‖) :
    Pay (block r (z*σ) L d j ε Y D (packetSet r L d j S T) a)
      (2 * (loss L σ d * target H U V ((r*σ:ℕ):ℝ) B (coeffSq T b) D)) := by
  let E := packetSet r L d j S T
  let J := band U V L d j
  let f := value L d j
  let low := fun (p : ℕ × ℕ) => (f p:ℝ) ≤ 2*J
  let P := E.filter low
  let Q := E.filter (fun p => ¬low p)
  have hp : P ⊆ E := filter_subset _ _
  have hq : Q ⊆ E := filter_subset _ _
  have hu := freq_pos hs
  have hv := freq_pos ht
  have hM := factor_pos L hd hj
  have hJ : 0 < J := by unfold J band; positivity
  have hP : freqBox (P.image f) (max (1/2) J) := by
    exact dyadic_image hJ fun p h' => ⟨(packet_value hs ht hd hj (hp h')).1,(mem_filter.mp h').2⟩
  have hQ : freqBox (Q.image f) (max (1/2) (2*J)) := by
    refine dyadic_image (by positivity) fun p h' => ⟨lt_of_not_ge (mem_filter.mp h').2,?_⟩
    exact (packet_value hs ht hd hj (hq h')).2.trans_eq (show 4*J = 2*(2*J) by ring)
  have h1 := h.one_band (a:=a) hd hj hj' hs ht hp hP
    (show max (1/2) J ≤ 1+2*J from max_le (by linarith) (by linarith))
    hB hb (fun ξ p h' => ha ξ p (hp h'))
  have h2 := h.one_band (a:=a) hd hj hj' hs ht hq hQ
    (show max (1/2) (2*J) ≤ 1+2*J from max_le (by linarith) (by linarith))
    hB hb (fun ξ p h' => ha ξ p (hq h'))
  have hsum := h1.add h2
  have heq : block r (z*σ) L d j ε Y D E a =
      fun ξ => block r (z*σ) L d j ε Y D P a ξ + block r (z*σ) L d j ε Y D Q a ξ := by
    funext ξ
    exact (sum_filter_add_sum_filter_not E low _).symm
  rw [two_mul,heq]
  exact hsum

def packetCoef (L j : ℕ) (U V : ℝ) (a b : ℕ → ℂ)
    (ξ : ℂ) (p : ℕ × ℕ) : ℂ :=
  a p.1 * star (b p.2) * wave U V L p ξ * coeff true j

theorem packetCoef_norm {a : ℕ → ℂ} (ha : ∀ m ∈ S, ‖a m‖ ≤ 1)
    (ξ : ℂ) (p : ℕ × ℕ) (hp : p ∈ packetSet r L d j S T) :
    ‖packetCoef L j U V a b ξ p‖ ≤ ‖b p.2‖ := by
  rw [packetCoef,norm_mul,norm_mul,norm_mul,norm_star,wave_norm,mul_one]
  exact (mul_le_of_le_one_right (by positivity) (coeff_norm true j)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (ha _ (packet_mem hp).1))

def sliced (L r σ z : ℕ) (ε : ℤ) (U V D Y : ℝ)
    (S T : Finset ℕ) (a b : ℕ → ℂ) (d j : ℕ) :=
  block r (z*σ) L d j ε Y D (packetSet r L d j S T) (packetCoef L j U V a b)

theorem Box.split (h : Box H L r σ z ε U V D Y)
    (hs : freqBox S U) (_ht : freqBox T V) (a b : ℕ → ℂ) :
    integrand L r (z*σ) ε U V Y D S T a b =
      fun ξ => ∑ d ∈ Icc 1 (2*H), ∑ j ∈ L.divisors, sliced L r σ z ε U V D Y S T a b d j ξ := by
  have hD := lt_of_lt_of_le (show 0 < (H:ℝ)^(-(10:ℝ)) by
    have hh := h.slow.pos
    positivity) h.Dlow
  have hδ : 0 < Real.exp (-6)/2*D := by positivity
  funext ξ
  simp only [sliced,block,packetSet,sum_filter]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hm,hk⟩ := mem_product.mp hp
  rw [entry,shift (k:=p.2) h.rodd.pos (Nat.mul_pos h.zodd.pos h.sodd.pos)
    h.Lpos (freq_int_pos hs hm) (freq_le hs h.Uhigh hm) ε h.unit hδ (geoPhi_zero Y hD ξ)]
  simp only [mul_sum]
  refine sum_congr rfl fun d _ => sum_congr rfl fun j _ => ?_
  change _ * (_ * (if Good r L d j p then _ else _)) = _
  split
  · unfold packetCoef
    ring
  · rw [mul_zero,mul_zero]

theorem Box.pay (h : Box H L r σ z ε U V D Y)
    (hs : freqBox S U) (ht : freqBox T V) {a : ℕ → ℂ} (hB : 0≤B)
    (ha : ∀ m ∈ S, ‖a m‖ ≤ 1) (hb : ∀ k ∈ T, ‖b k‖ ≤ B) :
    Pay (integrand L r (z*σ) ε U V Y D S T a b)
      (2 * tiny H^3 * target H U V ((r*σ:ℕ):ℝ) B (coeffSq T b) D) := by
  let C := target H U V ((r*σ:ℕ):ℝ) B (coeffSq T b) D
  have hC : 0 ≤ C := target_nonneg (Nat.cast_nonneg _) hB
  let f := sliced L r σ z ε U V D Y S T a b
  have hb1 (d : ℕ) (hd : d ∈ Icc 1 (2*H)) (j : ℕ) (hj : j ∈ L.divisors) :
      Pay (f d j) (2 * (loss L σ d * C)) :=
    h.bands (a:=packetCoef L j U V a b) (mem_Icc.mp hd).1 (Nat.pos_of_mem_divisors hj)
      (Nat.dvd_of_mem_divisors hj) hs ht hB hb (packetCoef_norm ha)
  let c := fun (d j : ℕ) => 2 * (loss L σ d * C)
  have hp := Pay.sum (Icc 1 (2*H))
    (F:=fun d ξ => ∑ j ∈ L.divisors, f d j ξ)
    (c:=fun d => ∑ j ∈ L.divisors, c d j)
    (fun d hd => Pay.sum L.divisors (F:=f d) (c:=c d) (hb1 d hd))
  rw [h.split hs ht]
  apply hp.mono
  have hc := h.slow.cost h.Lpos h.sodd.pos h.Lhigh h.hsigma
  unfold c
  simp only [sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)) hC)

end

end WeakChenS1.Geo
end

noncomputable section
namespace WeakChenS1.Geo
open MeasureTheory Filter Finset
open scoped ContDiff SchwartzMap FourierTransform
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

theorem scale_exact {L r σ z C : ℕ} (hr : 0 < r) (hs : 0 < σ) (hz : 0 < z) (hc : 0 < C)
    {U V : ℝ} (hu : 0 < U) (hv : 0 < V) :
    (C:ℝ)*((r*σ:ℕ):ℝ)*xScale r (z*σ) 0 ((C:ℝ)/z) U (L*V) =
      (4*Real.pi*Real.sqrt L)*Real.sqrt r*Real.sqrt (U*V) := by
  have hr' : 0 < (r:ℝ) := by positivity
  have h' := Real.sqrt_pos.mpr hr'
  rw [xScale,pow_zero,one_mul,mul_left_comm U,Real.sqrt_mul (Nat.cast_nonneg L)]
  push_cast
  conv_lhs =>
    arg 1
    arg 2
    arg 1
    rw [← Real.sq_sqrt hr'.le]
  field_simp

theorem scale_min {H L r σ z C : ℕ} (_h : Slow H) (hL : H ≤ 2*L)
    (hr : 0 < r) (hs : 0 < σ) (hz : 0 < z) (hc : 0 < C)
    {U V : ℝ} (hu : 0 < U) (hv : 0 < V) :
    Real.sqrt H*Real.sqrt r*Real.sqrt (U*V) ≤
      (C:ℝ)*((r*σ:ℕ):ℝ)*xScale r (z*σ) 0 ((C:ℝ)/z) U (L*V) := by
  rw [scale_exact hr hs hz hc hu hv]
  have hL' : (H:ℝ) ≤ 2 * L := by exact_mod_cast hL
  have hx : Real.sqrt H ≤ 4*Real.pi*Real.sqrt L := by
    apply (Real.sqrt_le_sqrt hL').trans
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h₂ : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    linarith [Real.pi_gt_three]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (by positivity)) (by positivity)

theorem scale_low {H L r σ z C : ℕ} (h : Slow H) (hL : H ≤ 2*L)
    (hr : 0 < r) (hs : 0 < σ) (hz : 0 < z) (hc : 0 < C) (hC : C ≤ H^3)
    (hp : ((r*(z*σ):ℕ):ℝ) ≤ (H:ℝ)^(49/100:ℝ))
    {U V : ℝ} (hu : 1/2 ≤ U) (hv : 1/2 ≤ V) :
    (H:ℝ)^(-(10:ℝ)) ≤ xScale r (z*σ) 0 ((C:ℝ)/z) U (L*V) := by
  let D := xScale r (z*σ) 0 ((C:ℝ)/z) U (L*V)
  have hH := h.pos
  have hhu : 0 < U := by linarith
  have hhv : 0 < V := by linarith
  have hL' : 0 < L := by omega
  have hd : 0 < D := xScale_pos hr (Nat.mul_pos hz hs) 0 (by positivity) hhu (by positivity)
  have h0 : (1:ℝ) ≤ (C:ℝ) * ((r*σ:ℕ):ℝ) * D := by
    apply le_trans _ (scale_min h hL hr hs hz hc hhu hhv)
    have h1 : 2 ≤ Real.sqrt H := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      norm_num
      exact h.big
    have h2 : 1 ≤ Real.sqrt r := by
      rw [Real.le_sqrt (by norm_num) (by positivity),one_pow]
      exact_mod_cast (show 1≤r from hr)
    have h3 : 1/2 ≤ Real.sqrt (U*V) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact (le_of_eq (sq _)).trans (mul_le_mul hu hv (by norm_num) hhu.le)
    exact le_trans (by norm_num : (1:ℝ) ≤ 2*1*(1/2))
      (mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by positivity)) h3
        (by norm_num) (by positivity))
  have hP : ((r*σ:ℕ):ℝ) ≤ H :=
    ((Nat.cast_le.mpr (Nat.mul_le_mul_left r (Nat.le_mul_of_pos_left σ hz))).trans hp).trans
      ((Real.rpow_le_rpow_of_exponent_le h.one (by norm_num : (49/100:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _))
  have hC' : (C:ℝ) ≤ (H:ℝ)^3 := by exact_mod_cast hC
  have hCP : (C:ℝ) * ((r*σ:ℕ):ℝ) ≤ (H:ℝ)^10 := by
    apply (mul_le_mul hC' hP (by positivity) (by positivity)).trans
    rw [← pow_succ]
    exact pow_le_pow_right₀ h.one (by norm_num)
  rw [Real.rpow_neg (Nat.cast_nonneg H),show ((H:ℝ)^(10:ℝ)) = (H:ℝ)^10 by norm_cast]
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  exact h0.trans (mul_le_mul_of_nonneg_right hCP hd.le)

theorem slow_scale {H : ℕ} (h : Slow H) :
    (2 * tiny H^3 * (H:ℝ)^(1/2000:ℝ) * tiny H * (H:ℝ)^(1/4:ℝ) *
        (4*Real.sqrt (tiny H))) ≤ (H:ℝ)^(-(249/1000:ℝ)) * Real.sqrt H := by
  have hk := h.tiny_pos
  have hH : 0 < (H:ℝ) := by exact_mod_cast h.pos
  have h₁ : Real.sqrt (tiny H) ≤ tiny H := by
    rw [Real.sqrt_le_iff]
    exact ⟨hk.le,by nlinarith [h.tiny_one]⟩
  calc
    _ = 8 * Real.sqrt (tiny H) * tiny H^4 *
      ((H:ℝ)^(1/2000:ℝ) * (H:ℝ)^(1/4:ℝ)) := by ring
    _ ≤ tiny H * tiny H * tiny H^4 *
      ((H:ℝ)^(1/2000:ℝ) * (H:ℝ)^(1/4:ℝ)) := by
        gcongr
        exact h.const
    _ = tiny H^6 * ((H:ℝ)^(1/2000:ℝ) * (H:ℝ)^(1/4:ℝ)) := by ring
    _ ≤ _ := by
      rw [tiny,← Real.rpow_mul_natCast hH.le,Real.sqrt_eq_rpow,← Real.rpow_add hH,
        ← Real.rpow_add hH,← Real.rpow_add hH]
      exact Real.rpow_le_rpow_of_exponent_le h.one (by norm_num)

theorem normalized {H : ℕ} (h : Slow H) {P R C U V D F B : ℝ}
    (hp : 0 < P) (hd : 0 < D) (hb : 0≤B)
    (hD : D ≤ tiny H) (hx : Real.sqrt H*Real.sqrt R*Real.sqrt (U*V) ≤ C*P*D) :
    Real.sqrt R * (2 * tiny H^3 * target H U V P B F D) ≤
      (H:ℝ)^(-(249/1000:ℝ)) * C * (Real.sqrt P * B + Real.sqrt U * Real.sqrt F) := by
  let W := Real.sqrt P * B + Real.sqrt U * Real.sqrt F
  have hw : 0 ≤ W := by unfold W; positivity
  have hk := h.tiny_pos
  have hm : max 1 D⁻¹ ≤ tiny H / D := by
    exact max_le ((one_le_div hd).mpr hD) (by
      rw [← one_div]
      exact div_le_div_of_nonneg_right h.tiny_one hd.le)
  have he : Real.sqrt H * Real.sqrt R * Real.sqrt (U*V) / (P*D) ≤ C := by
    exact (div_le_iff₀ (by positivity : 0 < P*D)).mpr (hx.trans_eq (mul_assoc _ _ _))
  let K := 2 * tiny H^3 * (H:ℝ)^(1/2000:ℝ) * max 1 D⁻¹ * (H:ℝ)^(1/4:ℝ) *
        (4*Real.sqrt (tiny H))
  have hK : K ≤ (H:ℝ)^(-(249/1000:ℝ)) * Real.sqrt H / D := by
    apply le_trans _ (div_le_div_of_nonneg_right (slow_scale h) hd.le)
    unfold K
    calc
      _ ≤ 2 * tiny H^3 * (H:ℝ)^(1/2000:ℝ) * (tiny H/D) * (H:ℝ)^(1/4:ℝ) *
        (4*Real.sqrt (tiny H)) := by gcongr
      _ = _ := by ring
  calc
    _ = K * (Real.sqrt R * Real.sqrt (U*V) / P * W) := by
      unfold K W target
      ring
    _ ≤ ((H:ℝ)^(-(249/1000:ℝ)) * Real.sqrt H / D) *
        (Real.sqrt R * Real.sqrt (U*V) / P * W) :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    _ = (H:ℝ)^(-(249/1000:ℝ)) *
      (Real.sqrt H * Real.sqrt R * Real.sqrt (U*V) / (P*D)) * W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hw

theorem complete_at {H : ℕ} (h : Slow H) (hsingle : SingleAt H) : CompleteAt H := by
  intro L r σ e N C z t τ U V hL' hL hr hσ he hcop hco hze he' hp hn hc hC ht hτ hu hv
    hx hy S T hS hT a b B hB ha hb
  have h0 := h.pos
  have hz : Odd z := by rcases hze with rfl|rfl; exact odd_one; exact he
  have hz' : (z:ℝ) ≤ (H:ℝ)^(1/100000:ℝ) := by
    rcases hze with rfl|rfl
    · exact (Nat.cast_le.mpr (show 1≤e from he.pos)).trans he'
    · exact he'
  have hl : 0 < L := by omega
  have hε : |τ*t| = 1 := by rw [abs_mul,hτ,ht,one_mul]
  let Y := dualScale τ e (z*σ) ((C:ℝ)/z) N U
  let D := xScale r (z*σ) 0 ((C:ℝ)/z) U (L*V)
  have hmin := scale_low h hL' hr.pos hσ.pos hz.pos hc hC hp hS.1 hT.1
  have hbox : Box H L r σ z (τ*t) U V D Y :=
    ⟨h,hsingle,hl,hL,hr,hσ,hz,hcop,hco,hz',hp,hε,hu,hv,hmin,hx,hy⟩
  obtain ⟨hi,hg⟩ := complete_eq hl hr.pos hσ.pos he.pos hn hc hz.pos hS hT t τ a b
  rw [hg]
  have hi' := (hbox.pay hS hT hB ha hb).integral hi
  apply (mul_le_mul_of_nonneg_left hi' (Real.sqrt_nonneg _)).trans
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hmin
  exact normalized h (Nat.cast_pos.mpr (Nat.mul_pos hr.pos hσ.pos)) hD hB hx
    (scale_min h hL' hr.pos hσ.pos hz.pos hc (freq_pos hS) (freq_pos hT))

theorem complete_of_single (h : SingleInput) : CompleteInput := by
  unfold CompleteInput
  unfold SingleInput at h
  filter_upwards [slow_eventually,h] with H hH h'
  exact complete_at hH h'

end WeakChenS1.Geo
end

end
