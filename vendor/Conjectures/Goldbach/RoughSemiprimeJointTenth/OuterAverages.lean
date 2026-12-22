import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MixedMoment
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Square

/-! The outer mean square and the two ranges in the joint moment. -/

section
/-! Move a divisor of one of the moduli into the second outer variable.
The exact Fourier length is unchanged. No divisibility condition on the
new pair is used after Cauchy. -/

open Goldbach.Dyadic2k.HighModulus Finset
open scoped Classical ComplexConjugate FourierTransform SchwartzMap
noncomputable section
namespace JointTenth.Completion

abbrev Pair := ℕ × ℕ
abbrev Coeff := ℤ → Pair → ℂ

def row (p E : ℕ) (a : ℤ) (x : ℕ) :=
  if (x*E).Coprime p then dispersionInversePhase (x*E) a p else 0

def panel (P : Finset Pair) (I : Finset ℤ) (ξ : Coeff) (a : ℤ) (n x : ℕ) :=
  ∑ r ∈ P, ∑ h ∈ I, ξ h r * row (n*r.1) r.2 (a*h) x

def good (ξ : Coeff) (B : ℕ) (P : Finset Pair) :=
  ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1
end JointTenth.Completion

namespace JointTenth.Exchange
open Completion (Pair)

def attach (u : ℕ) (r : Pair) : Pair := (u*r.1,r.2)
def flip (p : R3Outer) (u : ℕ) : R3Outer := ⟨p.f,p.q,p.n,p.b,p.w*u⟩
def mode (e : ℕ) (t : ℤ) (p : R3Outer) : ℤ := e*t*p.f

lemma phase_zero (H d : ℕ) (p : R3Outer) (r : Pair) (j : ℤ) :
    r5Phase H d 0 0 p r j =
      crossCuspExp ((H:ℝ)*j / (((p.q*d:ℕ):ℝ)*r.1*((p.w*r.2:ℕ):ℝ)*p.n)) := by
  simp [r5Phase,dispersionInversePhase]

lemma first_flip {d e u : ℕ} {t : ℤ} {p : R3Outer} {r : Pair}
    (H : ℕ) (j : ℤ) (G : 𝓢(ℝ, ℂ)) (M : ℝ) :
    r5First H d e t G M p (attach u r) j =
      r5First H d 0 0 G M (flip p u) r j *
        dispersionInversePhase (p.n*p.w*r.2) ((H:ℤ)*mode e t p*j) (p.b*u*r.1) := by
  have hL : r5Length d M p (attach u r) = r5Length d M (flip p u) r := by
    simp only [r5Length,attach,flip,Nat.cast_mul]
    ring
  have he : ((p.q*d:ℕ):ℝ)*(attach u r).1*((p.w*(attach u r).2:ℕ):ℝ)*p.n =
      (((flip p u).q*d:ℕ):ℝ)*r.1*(((flip p u).w*r.2:ℕ):ℝ)*(flip p u).n := by
    simp only [attach,flip,Nat.cast_mul]
    ring
  rw [r5First,r5First,hL,phase_zero,r5Phase,he,mul_assoc _ (crossCuspExp _),
    mul_comm (crossCuspExp _)]
  simp only [R3Outer.v,mode,attach,mul_assoc]

end JointTenth.Exchange

end
end

section
/-! Cauchy after grouping the tag with the shorter of the old
variables. A fibre is counted by two ordinary divisor functions. -/

open Goldbach.Dyadic2k.HighModulus Finset
open scoped Classical
noncomputable section
namespace JointTenth.Exchange

abbrev Outer := R3Outer × ℕ
abbrev Ind := ℕ × ℕ × ℕ

def index (z : Outer) : Ind := (z.1.f,z.1.b*z.2,z.1.n*z.1.w)
def coords (z : Outer) : ℕ × ℕ := (z.2,z.1.n)

variable {d e Y : ℕ} {t : ℤ} {A Q I W U : Finset ℕ} {S : Finset R3Outer}

lemma inject_index (hd : 0 < d) (he : 0 < e) (ht : t ≠ 0)
    (h : ∀ p ∈ S, R3Admissible d e t A Q I W p) (hu : ∀ u ∈ U, 0 < u)
    (v : Ind) : Set.InjOn coords (((S ×ˢ U).filter fun z => index z = v) : Set Outer) := by
  rintro ⟨⟨f,q,n,b,w⟩,u⟩ hz ⟨⟨f',q',n',b',w'⟩,u'⟩ hz' heq
  obtain ⟨hp,hv⟩ := mem_filter.mp hz
  obtain ⟨hp',hv'⟩ := mem_filter.mp hz'
  have h₁ := h _ (mem_product.mp hp).1
  have h₂ := h _ (mem_product.mp hp').1
  have hf : 0 < f := h₁.posf
  have hn : 0 < n := h₁.posn
  have hu' : 0 < u := hu _ (mem_product.mp hp).2
  have hx := hv.trans hv'.symm
  simp only [index,coords,Prod.mk.injEq] at hx heq
  obtain ⟨rfl,rfl⟩ := heq
  obtain ⟨rfl,hb,hw⟩ := hx
  have hww : w = w' := Nat.mul_left_cancel hn hw
  have hbb : b = b' := Nat.mul_right_cancel hu' hb
  subst b'
  have hnz : (d:ℤ) * (e * (t * f)) ≠ 0 :=
    mul_ne_zero (by positivity) (mul_ne_zero (by positivity) (mul_ne_zero ht (by positivity)))
  have hqq : (q:ℤ) = q' := mul_right_cancel₀ hnz (h₁.eq.symm.trans h₂.eq)
  rw [Int.ofNat_inj.mp hqq,hww]

lemma count_index (hd : 0 < d) (he : 0 < e) (ht : t ≠ 0)
    (h : ∀ p ∈ S, R3Admissible d e t A Q I W p) (hu : ∀ u ∈ U, 0 < u)
    (v : Ind) (h₁ : 0 < v.2.1) (h₂ : 0 < v.2.2) (h₃ : v.2.1 ≤ Y) (h₄ : v.2.2 ≤ Y) :
    (((S ×ˢ U).filter fun z => index z = v).card:ℝ) ≤ (r3Tau Y:ℝ)^2 := by
  have hc : ((S ×ˢ U).filter fun z => index z = v).card ≤
      (v.2.1.divisors ×ˢ v.2.2.divisors).card := by
    refine card_le_card_of_injOn coords ?_ (inject_index hd he ht h hu v)
    intro z hz
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,h₁.ne'⟩,Nat.mem_divisors.mpr ⟨?_,h₂.ne'⟩⟩
    · rw [← (mem_filter.mp hz).2]
      exact dvd_mul_left _ _
    · rw [← (mem_filter.mp hz).2]
      exact dvd_mul_right _ _
  rw [card_product] at hc
  rw [sq]
  exact_mod_cast hc.trans (Nat.mul_le_mul (r3Tau_bound h₁ h₃) (r3Tau_bound h₂ h₄))

lemma group_index (hd : 0 < d) (he : 0 < e) (ht : t ≠ 0)
    (h : ∀ p ∈ S, R3Admissible d e t A Q I W p) (hu : ∀ u ∈ U, 0 < u)
    {N C : Finset ℕ} (hn : ∀ n ∈ N, 0 < n ∧ n ≤ Y) (hc : ∀ c ∈ C, 0 < c ∧ c ≤ Y)
    (hm : ∀ p ∈ S, ∀ u ∈ U, p.b*u ∈ N ∧ p.n*p.w ∈ C) (F : Ind → ℂ) :
    (∑ z ∈ S ×ˢ U, ‖F (index z)‖^2) ≤
      (r3Tau Y:ℝ)^2 * ∑ f ∈ A, ∑ n ∈ N, ∑ c ∈ C, ‖F (f,n,c)‖^2 := by
  have hm' : ∀ z ∈ S ×ˢ U, index z ∈ A ×ˢ N ×ˢ C := by
    intro z hz
    obtain ⟨hp,hz⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨(h _ hp).hf,mem_product.mpr (hm _ hp _ hz)⟩
  rw [← sum_fiberwise_of_maps_to hm' (fun z => ‖F (index z)‖^2)]
  have hf (v : Ind) (hv : v ∈ A ×ˢ N ×ˢ C) :
      (∑ z ∈ (S ×ˢ U).filter fun z => index z = v, ‖F (index z)‖^2) ≤
        (r3Tau Y:ℝ)^2 * ‖F v‖^2 := by
    obtain ⟨hv₁,hv₂⟩ := mem_product.mp (mem_product.mp hv).2
    have h₁ := hn _ hv₁
    have h₂ := hc _ hv₂
    have hk := count_index hd he ht h hu v h₁.1 h₂.1 h₁.2 h₂.2
    refine (sum_congr rfl (g := fun _ => ‖F v‖^2) fun z hz => by
      rw [(mem_filter.mp hz).2]).trans_le ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  refine (sum_le_sum hf).trans_eq ?_
  simp only [← mul_sum,sum_product]

end JointTenth.Exchange

end
end

section
/-! The single-frequency transform with a tagged divisor. The new
amplitude has no dependence on the inner row. -/

open Goldbach.Dyadic2k.HighModulus Finset MeasureTheory
open scoped Classical ComplexConjugate FourierTransform SchwartzMap
noncomputable section
namespace JointTenth.Exchange

open Completion (Pair row)

variable {d e H u : ℕ} {t : ℤ} {A Q I W : Finset ℕ} {p : R3Outer}
variable {r : Pair} {M R K Y : ℝ} {G : 𝓢(ℝ, ℂ)}

def mask (p : R3Outer) (u : ℕ) (r : Pair) :=
  p.v.1.Coprime (attach u r).1 ∧ p.v.2.Coprime (attach u r).2 ∧
    (attach u r).1.Coprime (attach u r).2

lemma unit_iff (h : R3Admissible d e t A Q I W p) :
    (p.n*p.w*r.2).Coprime (p.b*u*r.1) ↔ mask p u r := by
  have hh : (p.n*p.w).Coprime p.b := r3_outer_coprime h
  change (p.n*p.w*r.2).Coprime (p.b*u*r.1) ↔
    (p.n*p.w).Coprime (u*r.1) ∧ p.b.Coprime r.2 ∧ (u*r.1).Coprime r.2
  rw [Nat.coprime_mul_iff_left,← Nat.coprime_comm (m := r.2) (n := p.b*u*r.1)]
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right] at hh ⊢
  tauto

def marked (H d e : ℕ) (t : ℤ) (G : 𝓢(ℝ, ℂ)) (M : ℝ) (p : R3Outer)
    (u : ℕ) (r : Pair) (j : ℤ) :=
  if mask p u r then r5First H d e t G M p (attach u r) j else 0

lemma marked_eq (h : R3Admissible d e t A Q I W p) (u : ℕ) (r : Pair)
    (H : ℕ) (j : ℤ) (G : 𝓢(ℝ, ℂ)) (M : ℝ) :
    marked H d e t G M p u r j =
      r5First H d 0 0 G M (flip p u) r j *
        row (p.b*u*r.1) r.2 ((H:ℤ)*mode e t p*j) (p.n*p.w) := by
  rw [marked,row]
  by_cases hc : (p.n*p.w*r.2).Coprime (p.b*u*r.1)
  · rw [ite_eq_left hc,ite_eq_left ((unit_iff h).mp hc),first_flip]
  · rw [ite_eq_right hc,ite_eq_right (mt (unit_iff h).mpr hc),mul_zero]

lemma zero_inverse (m x : ℕ) : dispersionInversePhase m 0 x = 1 := by
  simp [dispersionInversePhase]

lemma integral_marked (h : R3Admissible d e t A Q I W p) (hd : 0 < d)
    (_hq : 0 < p.q) (_hb : 0 < p.b) (_hu : 0 < u)
    (hr : 0 < r.1) (hs : 0 < r.2)
    (hg : ∀ x ∉ Set.Icc (1/2:ℝ) (5/2), G x = 0)
    (hm : 0 < M) (hR : 0 < R) (hK : 0 < K)
    (hkw : K/2 ≤ (p.q:ℝ)*(p.w*u:ℕ)) (hy : |(H:ℝ)/(M*p.n)| ≤ Y)
    (c : Pair → ℂ) (j : ℤ) :
    c r * marked H d e t G M p u r j =
      ((M/((d:ℝ)*R):ℝ):ℂ) * ∫ x in r5Window K Y, r5Amp H G M x (flip p u) *
        (r5Xi d M R c x j r * row (p.b*u*r.1) r.2 ((H:ℤ)*mode e t p*j) (p.n*p.w)) := by
  have he := r5_first_integral hd H 0 0 G hg hm hR hK (flip p u) h.posn hkw hy r ⟨hr,hs⟩ c j
  simp only [Nat.cast_zero,mul_zero,zero_mul,zero_inverse,mul_one] at he
  rw [marked_eq h u r,← mul_assoc,he,mul_assoc,← integral_mul_const]
  simp only [mul_assoc]

end JointTenth.Exchange

end
end

section
/-! The tag is already part of the row index when taking the second
moment, so enlarging the row interval does not lose the tag length. -/

open Goldbach.Dyadic2k.HighModulus Finset Real
open scoped Classical
noncomputable section
namespace JointTenth.Exchange

open Completion (panel Pair Coeff good)
variable {d e Y L B : ℕ} {t : ℤ} {A Q I W U : Finset ℕ} {S : Finset R3Outer}
variable {N C : Finset ℕ} {P : Finset Pair} {α Z : ℝ}

def scene (L e B : ℕ) (t : ℤ) (P : Finset Pair) (ξ : Coeff) (v : Ind) :=
  panel P (r3SignedFrequencies B) ξ ((L:ℤ)*(e*t*v.1:ℤ)) v.2.1 v.2.2

def estimate (L e B : ℕ) (t : ℤ) (A N C : Finset ℕ) (P : Finset Pair) (Z : ℝ) :=
  ∀ ξ : Coeff, good ξ B P → ∑ f ∈ A,
    ∑ n ∈ N, ∑ c ∈ C, ‖scene L e B t P ξ (f,n,c)‖^2 ≤ Z

def mass (Y : ℕ) (A Q I W U : Finset ℕ) (Z : ℝ) :=
  ((A.card:ℝ)*Q.card*I.card*W.card*U.card) * ((r3Tau Y:ℝ)^2 * Z)

lemma index_sq (hd : 0 < d) (he : 0 < e) (ht : t ≠ 0)
    (h : ∀ p ∈ S, R3Admissible d e t A Q I W p) (hu : ∀ u ∈ U, 0 < u)
    (hn : ∀ n ∈ N, 0 < n ∧ n ≤ Y) (hc : ∀ c ∈ C, 0 < c ∧ c ≤ Y)
    (hm : ∀ p ∈ S, ∀ u ∈ U, p.b*u ∈ N ∧ p.n*p.w ∈ C)
    (hz : estimate L e B t A N C P Z) {ξ : Coeff} (hξ : good ξ B P) :
    (∑ z ∈ S ×ˢ U, ‖scene L e B t P ξ (index z)‖^2) ≤
      (r3Tau Y:ℝ)^2 * Z := by
  refine (group_index hd he ht h hu hn hc hm _).trans ?_
  exact mul_le_mul_of_nonneg_left (hz ξ hξ) (by positivity)

theorem outer_bound (hd : 0 < d) (he : 0 < e) (ht : t ≠ 0)
    (h : ∀ p ∈ S, R3Admissible d e t A Q I W p) (hu : ∀ u ∈ U, 0 < u)
    (hn : ∀ n ∈ N, 0 < n ∧ n ≤ Y) (hc : ∀ c ∈ C, 0 < c ∧ c ≤ Y)
    (hm : ∀ p ∈ S, ∀ u ∈ U, p.b*u ∈ N ∧ p.n*p.w ∈ C)
    (hz : estimate L e B t A N C P Z) {ξ : Coeff} (hξ : good ξ B P)
    {b : Outer → ℂ} (hb : ∀ z ∈ S ×ˢ U, ‖b z‖ ≤ α) (hα : 0 ≤ α) :
    ‖∑ z ∈ S ×ˢ U, b z * scene L e B t P ξ (index z)‖ ≤ α*√(mass Y A Q I W U Z) := by
  let F (z : Outer) := ‖scene L e B t P ξ (index z)‖
  have h₁ : ∑ z ∈ S ×ˢ U, ‖b z * scene L e B t P ξ (index z)‖ ≤
      α*∑ z ∈ S ×ˢ U, F z := by
    rw [mul_sum]
    exact sum_le_sum fun z hz => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb z hz) (norm_nonneg _)
  refine (norm_sum_le _ _).trans (h₁.trans (mul_le_mul_of_nonneg_left ?_ hα))
  have h₂ : (∑ z ∈ S ×ˢ U, F z)^2 ≤ ((S ×ˢ U).card:ℝ) * ∑ z ∈ S ×ˢ U, (F z)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (S ×ˢ U) (fun _ => (1:ℝ)) F
  have h₃ : ((S ×ˢ U).card:ℝ) ≤ A.card*(Q.card:ℝ)*I.card*W.card*U.card := by
    rw [card_product]
    exact_mod_cast Nat.mul_le_mul_right U.card (r3_outer_count h)
  apply Real.le_sqrt_of_sq_le
  exact h₂.trans (mul_le_mul h₃ (index_sq hd he ht h hu hn hc hm hz hξ)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

end JointTenth.Exchange

end
end

section
/-! Expansion and integration of the tagged nonzero contribution. -/

open Goldbach.Dyadic2k.HighModulus Finset MeasureTheory Real
open scoped Classical ComplexConjugate FourierTransform SchwartzMap
noncomputable section
namespace JointTenth.Exchange

open Completion (Pair Coeff good panel)
variable {d e H B : ℕ} {t : ℤ} {A Q I W U : Finset ℕ} {S : Finset R3Outer}
variable {P : Finset Pair} {M R K Y : ℝ} {G : 𝓢(ℝ, ℂ)}

def sumTag (H d e : ℕ) (t : ℤ) (G : 𝓢(ℝ, ℂ)) (M : ℝ) (B : ℕ)
    (S : Finset R3Outer) (U : Finset ℕ) (P : Finset Pair)
    (b : Outer → ℂ) (c : Pair → ℂ) :=
  ∑ z ∈ S ×ˢ U, b z * ∑ r ∈ P, c r * ∑ j ∈ r3SignedFrequencies B,
    marked H d e t G M z.1 z.2 r j

def term (H d e : ℕ) (t : ℤ) (G : 𝓢(ℝ, ℂ)) (M R : ℝ) (b : Outer → ℂ)
    (c : Pair → ℂ) (z : Outer) (r : Pair) (j : ℤ) (x : ℝ) :=
  (b z * r5Amp H G M x (flip z.1 z.2)) * (r5Xi d M R c x j r *
    Completion.row (z.1.b*z.2*r.1) r.2 ((H:ℤ)*mode e t z.1*j) (z.1.n*z.1.w))

lemma integral_sumTag (hd : 0 < d)
    (h : ∀ p ∈ S, R3Admissible d e t A Q I W p) (hu : ∀ u ∈ U, 0 < u)
    (hq : ∀ p ∈ S, 0 < p.q) (hb : ∀ p ∈ S, 0 < p.b)
    (hr : ∀ r ∈ P, 0 < r.1 ∧ 0 < r.2)
    (hg : ∀ x ∉ Set.Icc (1/2:ℝ) (5/2), G x = 0)
    (hm : 0 < M) (hR : 0 < R) (hK : 0 < K)
    (hkw : ∀ p ∈ S, ∀ u ∈ U, K/2 ≤ (p.q:ℝ)*(p.w*u:ℕ))
    (hy : ∀ p ∈ S, |(H:ℝ)/(M*p.n)| ≤ Y)
    (B : ℕ) (b : Outer → ℂ) (c : Pair → ℂ) :
    sumTag H d e t G M B S U P b c =
      ((M/((d:ℝ)*R):ℝ):ℂ) * ∫ x in r5Window K Y,
        ∑ z ∈ S ×ˢ U, (b z * r5Amp H G M x (flip z.1 z.2)) *
          scene H e B t P (r5Xi d M R c x) (index z) := by
  let F := term H d e t G M R b c
  let J := r3SignedFrequencies B
  have hf (z : Outer) (r : Pair) (j : ℤ) : IntegrableOn (F z r j) (r5Window K Y) := by
    apply Continuous.integrableOn_Icc
    have hG := G.continuous
    unfold F term r5Amp r5Xi crossCuspExp
    fun_prop
  have hf' (z : Outer) (r : Pair) :
      IntegrableOn (fun x => ∑ j ∈ J, F z r j x) (r5Window K Y) :=
    integrable_finsetSum J fun _ _ => hf _ _ _
  have hf'' (z : Outer) :
      IntegrableOn (fun x => ∑ r ∈ P, ∑ j ∈ J, F z r j x) (r5Window K Y) :=
    integrable_finsetSum P fun _ _ => hf' _ _
  have hpt (z : Outer) (x : ℝ) :
      (b z * r5Amp H G M x (flip z.1 z.2)) *
          scene H e B t P (r5Xi d M R c x) (index z) = ∑ r ∈ P, ∑ j ∈ J, F z r j x := by
    simp only [scene,panel,mul_sum]
    rfl
  simp_rw [hpt]
  rw [sumTag,integral_finsetSum _ (fun z _ => hf'' z),mul_sum]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨hp,hu'⟩ := mem_product.mp hz
  rw [integral_finsetSum _ (fun r _ => hf' z r),mul_sum,mul_sum]
  refine sum_congr rfl fun r hr' => ?_
  rw [integral_finsetSum _ (fun j _ => hf z r j),mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_marked (h _ hp) hd (hq _ hp) (hb _ hp) (hu _ hu') (hr _ hr').1
    (hr _ hr').2 hg hm hR hK (hkw _ hp _ hu') (hy _ hp) c j]
  simp only [F,term,mul_assoc,integral_const_mul]
  ring

end JointTenth.Exchange

end
end

section
/-! Estimate for a factored coefficient after the first Fourier
expansion. -/

open Goldbach.Dyadic2k.HighModulus Finset MeasureTheory Real
open scoped Classical ComplexConjugate FourierTransform SchwartzMap
noncomputable section
namespace JointTenth.Exchange

open Completion (Pair Coeff good panel)
variable {d e H B D : ℕ} {t : ℤ} {A Q I W U : Finset ℕ} {S : Finset R3Outer}
variable {P : Finset Pair} {M R K Y Z α β : ℝ} {G : 𝓢(ℝ, ℂ)}
variable {b : Outer → ℂ} {c : Pair → ℂ} {N C : Finset ℕ}

def price (d D : ℕ) (M R K Y Z : ℝ) (A Q I W U : Finset ℕ) :=
  M/((d:ℝ)*R) * (2*((5+2*Y)/K)) * √(mass D A Q I W U Z)

lemma price_nn (d D : ℕ) (A Q I W U : Finset ℕ) (Z : ℝ)
    (hm : 0 ≤ M) (hr : 0 ≤ R) (hk : 0 ≤ K) (hy : 0 ≤ Y) :
    0 ≤ price d D M R K Y Z A Q I W U := by unfold price;positivity

structure Input (H d e B D : ℕ) (t : ℤ) (S : Finset R3Outer)
    (A Q I W U N C : Finset ℕ) (P : Finset Pair) (M R K Y Z : ℝ) : Prop where
  divisor : 0 < d
  aux : 0 < e
  sign : t ≠ 0
  adm : ∀ p ∈ S, R3Admissible d e t A Q I W p
  tags : ∀ u ∈ U, 0 < u
  qpos : ∀ p ∈ S, 0 < p.q
  bpos : ∀ p ∈ S, 0 < p.b
  pos : ∀ r ∈ P, 0 < r.1 ∧ 0 < r.2
  mp : 0 < M
  rp : 0 < R
  kp : 0 < K
  yn : 0 ≤ Y
  large : ∀ p ∈ S, ∀ u ∈ U, K/2 ≤ (p.q:ℝ)*(p.w*u:ℕ)
  ratio : ∀ p ∈ S, |(H:ℝ)/(M*p.n)| ≤ Y
  small : ∀ r ∈ P, R ≤ (r.1:ℝ)*r.2
  first : ∀ n ∈ N, 0 < n ∧ n ≤ D
  second : ∀ j ∈ C, 0 < j ∧ j ≤ D
  cover : ∀ p ∈ S, ∀ u ∈ U, p.b*u ∈ N ∧ p.n*p.w ∈ C
  saving : estimate H e B t A N C P Z

lemma Input.one (h : Input H d e B D t S A Q I W U N C P M R K Y Z)
    (hg : ∀ x ∉ Set.Icc (1/2:ℝ) (5/2), G x = 0) (hG : ∀ x, ‖G x‖ ≤ 1)
    (hα : 0 ≤ α) (hb : ∀ z ∈ S ×ˢ U, ‖b z‖ ≤ α)
    (hc : ∀ r ∈ P, ‖c r‖ ≤ 1) :
    ‖sumTag H d e t G M B S U P b c‖ ≤ α * price d D M R K Y Z A Q I W U := by
  have hm := h.mp
  have hr := h.rp
  have hd := h.divisor
  have hk := h.kp
  have hy := h.yn
  rw [integral_sumTag hd h.adm h.tags h.qpos h.bpos h.pos hg hm hr hk h.large h.ratio,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  let L := (5+2*Y)/K
  have hpt (x : ℝ) (_ : x ∈ Set.Icc (-L) L) :
      ‖∑ z ∈ S ×ˢ U, (b z * r5Amp H G M x (flip z.1 z.2)) *
          scene H e B t P (r5Xi d M R c x) (index z)‖ ≤ α*√(mass D A Q I W U Z) := by
    apply outer_bound hd h.aux h.sign h.adm h.tags h.first h.second h.cover h.saving _ _ hα
    · exact fun j _ r h₀ => r5_xi_norm d M hr x j r (h.small r h₀) (hc r h₀)
    · intro z hz
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hG _)).trans (hb z hz)
  have hi := norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top (μ := volume)) hpt
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ M/((d:ℝ)*R))).trans_eq ?_
  have hL : 0 ≤ L := by unfold L; positivity
  rw [Real.volume_real_Icc_of_le (neg_le_self hL)]
  unfold L price
  ring

theorem Input.bound (h : Input H d e B D t S A Q I W U N C P M R K Y Z)
    (hg : ∀ x ∉ Set.Icc (1/2:ℝ) (5/2), G x = 0) (hG : ∀ x, ‖G x‖ ≤ 1)
    (hα : 0 ≤ α) (hβ : 0 < β) (hb : ∀ z ∈ S ×ˢ U, ‖b z‖ ≤ α)
    (hc : ∀ r ∈ P, ‖c r‖ ≤ β) :
    ‖sumTag H d e t G M B S U P b c‖ ≤ α * β * price d D M R K Y Z A Q I W U := by
  let f (r : Pair) := c r / (β:ℂ)
  have hf (r : Pair) (hr : r ∈ P) : ‖f r‖ ≤ 1 := by
    unfold f; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hβ]
    exact (div_le_one hβ).mpr (hc r hr)
  have he : sumTag H d e t G M B S U P b c = (β:ℂ) * sumTag H d e t G M B S U P b f := by
    rw [sumTag,sumTag,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_left_comm (β:ℂ)]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    unfold f
    rw [← mul_assoc (β:ℂ),mul_div_cancel₀ _ (by exact_mod_cast hβ.ne')]
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hβ]
  exact (mul_le_mul_of_nonneg_left (h.one hg hG hα hb hf) hβ.le).trans_eq (by ring)

end JointTenth.Exchange

end
end

section
/-! Factor the first copy of the sieve coefficient independently
of the given split of its second copy. Multiplicities in the
convolution are retained. -/

open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase
open scoped Classical ComplexConjugate
noncomputable section
namespace JointTenth.Exchange

open Completion (Pair)

structure Factor (x : Block) where
  U : Finset ℕ
  V : Finset ℕ
  a : ℕ → ℂ
  b : ℕ → ℂ
  tags : ∀ u ∈ U, PrimeSupport x.H u ∧ Odd u ∧ x.L.Coprime u ∧ u.Coprime x.e
  cols : ∀ v ∈ V, PrimeSupport x.H v ∧ Odd v ∧ x.L.Coprime v ∧ v.Coprime x.e
  law : ∀ m ∈ r4Rs x.H x.R, m.Coprime x.e →
    x.ell x.d m = ∑ z ∈ (U ×ˢ V).filter (fun z => z.1*z.2 = m), a z.1*b z.2

namespace Factor

variable {x : Block} (y : Factor x)

def P := (y.V ×ˢ x.ts).filter (fun r => r.2.Coprime x.e ∧ r.1.Coprime r.2)
def cut {x : Block} (u v : ℕ) := x.R ≤ u*v ∧ u*v < 2*x.R
def active (x : Block) := (r4Rs x.H x.R).filter fun m => m.Coprime x.e

lemma tagged_active (h : (r4Band x.R).Nonempty) {u v : ℕ} (hu : u ∈ y.U) (hv : v ∈ y.V) :
    u*v ∈ active x ↔ cut (x:=x) u v := by
  obtain ⟨h₁,h₂,_,h₃⟩ := y.tags u hu
  obtain ⟨k₁,k₂,_,k₃⟩ := y.cols v hv
  unfold active r4Rs
  rw [r5_band_eq h,mem_filter,mem_filter,mem_filter,mem_Ico]
  exact ⟨fun h => h.1.1.1,fun h =>
    ⟨⟨⟨h,Nat.odd_mul.mpr ⟨h₂,k₂⟩⟩,rough_product h₁ k₁⟩,h₃.mul_left k₃⟩⟩

lemma factor_sum (h : (r4Band x.R).Nonempty) (F : ℕ → ℂ) :
    ∑ m ∈ active x, x.ell x.d m * F m =
      ∑ u ∈ y.U, ∑ v ∈ y.V, y.a u * y.b v * F (u*v) *
        (if cut (x:=x) u v then 1 else 0) := by
  let T := (y.U ×ˢ y.V).filter fun z => cut (x:=x) z.1 z.2
  have hm (z : Pair) (hz : z ∈ T) : z.1*z.2 ∈ active x := by
    obtain ⟨hz,hc⟩ := mem_filter.mp hz
    exact (y.tagged_active h (mem_product.mp hz).1 (mem_product.mp hz).2).mpr hc
  calc
    _ = ∑ z ∈ T, y.a z.1*y.b z.2 * F (z.1*z.2) := by
      rw [← sum_fiberwise_of_maps_to hm (fun z => y.a z.1*y.b z.2 * F (z.1*z.2))]
      refine sum_congr rfl fun m hm' => ?_
      have heq : (T.filter fun z => z.1*z.2=m) =
          (y.U ×ˢ y.V).filter fun z => z.1*z.2=m := by
        ext z
        simp only [T,mem_filter]
        exact ⟨fun hz => ⟨hz.1.1,hz.2⟩,fun hz => ⟨⟨hz.1,
          (y.tagged_active h (mem_product.mp hz.1).1 (mem_product.mp hz.1).2).mp
            (by rw [hz.2]; exact hm')⟩,hz.2⟩⟩
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hm'
      rw [y.law m h₁ h₂,sum_mul,heq]
      exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
    _ = _ := by
      unfold T
      rw [sum_filter,sum_product]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split <;> simp

def second (x : Block) (b : ℕ → ℂ) (v : ℕ) := star (x.b v:ℂ)*b v

def allowed {x : Block} (p : R3Outer) (m v : ℕ) :=
  v.Coprime x.e ∧ p.v.1.Coprime m ∧ p.v.2.Coprime v ∧ m.Coprime v

lemma right_sum (x : Block) (p : R3Outer) (b : ℕ → ℂ) (f : Pair → ℂ) :
    ∑ r ∈ r5Mask p x.right, x.inner b r * f r =
    ∑ m ∈ active x, x.ell x.d m * ∑ t ∈ x.ts,
      if allowed (x:=x) p m t then second x b t * f (m,t) else 0 := by
  let T := ((active x) ×ˢ x.ts).filter (fun z => allowed (x:=x) p z.1 z.2)
  have he : r5Mask p x.right = T.filter fun r => x.ell x.d r.1 ≠ 0 := by
    ext r
    rw [r5Mask,mem_filter,Block.right_iff,mem_filter]
    unfold T
    rw [mem_filter,mem_product,active,mem_filter]
    unfold allowed
    tauto
  rw [he,sum_filter]
  calc
    _ = ∑ r ∈ T, x.ell x.d r.1 * (second x b r.2 * f r) := by
      refine sum_congr rfl fun r _ => ?_
      unfold Block.inner second
      split
      · ring
      · rename_i h
        simp [not_ne_iff.mp h]
    _ = _ := by
      unfold T
      rw [sum_filter,sum_product]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun t _ => by split <;> simp

end Factor
end JointTenth.Exchange

end
end

section
/-! Reindex the nonzero Poisson sum. The only remaining product
cutoff joins the tag to the first coordinate of the row. -/

open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase
open scoped Classical ComplexConjugate
noncomputable section
namespace JointTenth.Exchange.Factor

open Completion (Pair)
variable {x : Block} (y : Factor x)

def first (x : Block) (B : ℕ) (t : ℤ) (p : R3Outer) (r : Pair) :=
  ∑ j ∈ r3SignedFrequencies B, r5First x.L x.d x.e t r5DispersionSchwartzTest x.M p r j
def guarded (x : Block) (B : ℕ) (t : ℤ) (p : R3Outer) (u : ℕ) (r : Pair) :=
  ∑ j ∈ r3SignedFrequencies B,
    marked x.L x.d x.e t r5DispersionSchwartzTest x.M p u r j

lemma allowed_eq (x : Block) (p : R3Outer) (u : ℕ) (r : Pair) :
    allowed (x:=x) p (u*r.1) r.2 ↔ (r.2.Coprime x.e ∧ r.1.Coprime r.2) ∧ mask p u r := by
  unfold allowed mask attach
  simp only [Nat.coprime_mul_iff_left]
  tauto

lemma allowed_sum (x : Block) (B : ℕ) (t : ℤ) (p : R3Outer) (u : ℕ) (r : Pair) (b : ℕ → ℂ) :
    (if allowed (x:=x) p (u*r.1) r.2 then second x b r.2 * first x B t p (attach u r) else 0) =
    if r.2.Coprime x.e ∧ r.1.Coprime r.2 then second x b r.2 * guarded x B t p u r else 0 := by
  by_cases h : r.2.Coprime x.e ∧ r.1.Coprime r.2
  · rw [ite_eq_left h]
    by_cases hm : mask p u r
    · rw [ite_eq_left ((allowed_eq x p u r).mpr ⟨h,hm⟩)]
      simp only [guarded,marked,ite_eq_left hm,first]
    · rw [ite_eq_right (fun h => hm ((allowed_eq x p u r).mp h).2)]
      simp only [guarded,marked,ite_eq_right hm,sum_const_zero,mul_zero]
  · rw [ite_eq_right h,ite_eq_right (fun ha => h ((allowed_eq x p u r).mp ha).1)]

lemma indexed (h : (r4Band x.R).Nonempty) (B : ℕ) (t : ℤ) (p : R3Outer) (b : ℕ → ℂ) :
    ∑ r ∈ r5Mask p x.right, x.inner b r * first x B t p r =
      ∑ u ∈ y.U, ∑ r ∈ y.P, (y.a u * (y.b r.1 * second x b r.2) * guarded x B t p u r) *
        (if cut (x:=x) u r.1 then 1 else 0) := by
  rw [right_sum,y.factor_sum h]
  refine sum_congr rfl fun u _ => ?_
  rw [P,sum_filter,sum_product]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hh := allowed_sum x B t p u (v,j) b
  simp only [attach] at hh ⊢
  rw [hh]
  split
  · ring
  · simp

abbrev Position := Outer × Pair

def dom (t : ℤ) := ((x.branch t ×ˢ y.U) ×ˢ y.P)
def weight (B : ℕ) (t : ℤ) (g b : ℕ → ℂ) (z : Position) :=
  (x.outer g z.1.1.original * y.a z.1.2) *
    (y.b z.2.1 * second x b z.2.2) * guarded x B t z.1.1 z.1.2 z.2

def raw (x : Block) (B : ℕ) (t : ℤ) (g b : ℕ → ℂ) :=
  r5Nonzero x.L x.d x.e t (x.branch t) x.right (x.outer g) (x.inner b)
    r5DispersionSchwartzTest x.M B

lemma reindex (h : (r4Band x.R).Nonempty) (B : ℕ) (t : ℤ) (g b : ℕ → ℂ) :
    raw x B t g b = ∑ z ∈ y.dom t,
      y.weight B t g b z * (if x.R ≤ z.1.2*z.2.1 ∧ z.1.2*z.2.1 < 2*x.R then 1 else 0) := by
  change (∑ p ∈ x.branch t, x.outer g p.original *
    ∑ r ∈ r5Mask p x.right, x.inner b r * first x B t p r) = _
  rw [dom,sum_product,sum_product]
  refine sum_congr rfl fun p _ => ?_
  rw [y.indexed h,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  unfold weight cut
  dsimp only
  ring

def outCoef (g k : ℕ → ℂ) (z : Outer) := (x.outer g z.1.original * y.a z.2)*k z.2
def inCoef (b l : ℕ → ℂ) (r : Pair) := (y.b r.1 * second x b r.2)*l r.1

lemma uncut (B : ℕ) (t : ℤ) (g b k l : ℕ → ℂ) :
    (∑ z ∈ y.dom t, y.weight B t g b z * k z.1.2 * l z.2.1) =
      sumTag x.L x.d x.e t r5DispersionSchwartzTest x.M B (x.branch t)
        y.U y.P (y.outCoef g k) (y.inCoef b l) := by
  rw [dom,sum_product,sumTag]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  unfold weight outCoef inCoef guarded
  dsimp only
  ring

end JointTenth.Exchange.Factor

end
end

section
/-! Restrict the outer variables to units and control both coefficients
uniformly, including the two factors from removal of the cutoff. -/

open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold
open scoped Classical ComplexConjugate
noncomputable section
namespace JointTenth.Exchange.Factor

open Completion (Pair)
variable {x : Block} {y : Factor x} {g b l k : ℕ → ℂ}
variable {J F B : ℕ} {δ U Y : ℝ} {t : ℤ}

def live (x : Block) (t : ℤ) := (x.branch t).filter fun p => x.L.Coprime p.b

lemma restrict_sum (y : Factor x) (h : ShortUnits x.L x.A) (B : ℕ) (t : ℤ)
    (g b k l : ℕ → ℂ) :
    (∑ z ∈ y.dom t, y.weight B t g b z * k z.1.2 * l z.2.1) =
      sumTag x.L x.d x.e t r5DispersionSchwartzTest x.M B (live x t)
        y.U y.P (y.outCoef g k) (y.inCoef b l) := by
  rw [y.uncut]
  symm
  apply sum_subset (product_subset_product (filter_subset _ _) (Subset.refl _))
  intro z hz hne
  obtain ⟨hp,hu⟩ := mem_product.mp hz
  have h₀ : x.A z.1.b = 0 := by
    by_contra hh
    exact hne (mem_product.mpr ⟨mem_filter.mpr ⟨hp,h _ hh⟩,hu⟩)
  simp [outCoef,Block.outer,R3Outer.original,h₀]

def α (x : Block) (J : ℕ) := (r5DispU x.H x.N)^2 * (r5DispV J x.D x.R)^2
def β (x : Block) (J : ℕ) := (r5DispV J x.D x.R)^2

lemma α_pos (x : Block) (J : ℕ) : 0 < α x J := by unfold α r5DispU r5DispV;positivity
lemma β_pos (x : Block) (J : ℕ) : 0 < β x J := by unfold β r5DispV;positivity

lemma out_bound (v : x.Valid J F B δ U Y)
    (hu : ∀ u ∈ y.U, ‖y.a u‖ ≤ r5DispV J x.D x.R)
    (hg : ∀ m, ‖g m‖ ≤ 1) (hk : ∀ m, ‖k m‖ ≤ 1)
    (z : Outer) (hz : z ∈ live x t ×ˢ y.U) : ‖y.outCoef g k z‖ ≤ α x J := by
  obtain ⟨hp,h⟩ := mem_product.mp hz
  have hv : 0 ≤ r5DispV J x.D x.R := by unfold r5DispV;positivity
  rw [outCoef,norm_mul,norm_mul]
  refine (mul_le_of_le_one_right (by positivity) (hk _)).trans ?_
  exact (mul_le_mul (v.outer_bound hg (mem_filter.mp hp).1) (hu _ h) (norm_nonneg _)
    (by positivity)).trans_eq (by unfold α;ring)

lemma in_bound (v : x.Valid J F B δ U Y)
    (hu : ∀ u ∈ y.V, ‖y.b u‖ ≤ r5DispV J x.D x.R)
    (hb : ∀ m, ‖b m‖ ≤ 1) (hl : ∀ m, ‖l m‖ ≤ 1)
    (r : Pair) (hr : r ∈ y.P) : ‖y.inCoef b l r‖ ≤ β x J := by
  obtain ⟨hp,h⟩ := mem_product.mp (mem_filter.mp hr).1
  have hv : 0 ≤ r5DispV J x.D x.R := by unfold r5DispV;positivity
  rw [inCoef,norm_mul,norm_mul,second,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,β,sq]
  refine (mul_le_of_le_one_right (by positivity) (hl _)).trans ?_
  exact mul_le_mul (hu _ hp) ((mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans
    (v.coefT _ h)) (by positivity) hv

lemma remove (y : Factor x) (h : (r4Band x.R).Nonempty) (hu : ShortUnits x.L x.A)
    (hr : 1 ≤ x.R) (hR : 2*x.R ≤ x.H) (hlog : 1 ≤ Real.log x.H)
    (hf : ∀ u ∈ y.U, u ≤ x.H) (hf' : ∀ u ∈ y.V, u ≤ x.H)
    (B : ℕ) (t : ℤ) (g b : ℕ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hM : ∀ k l : ℕ → ℂ, (∀ m, ‖k m‖ ≤ 1) → (∀ m, ‖l m‖ ≤ 1) →
      ‖sumTag x.L x.d x.e t r5DispersionSchwartzTest x.M B (live x t)
        y.U y.P (y.outCoef g k) (y.inCoef b l)‖ ≤ K) :
    ‖raw x B t g b‖ ≤ 120*Real.log x.H*K := by
  have hH : 1 < (x.H:ℝ) := by exact_mod_cast (show 1 < x.H by omega)
  have hs (z : Position) (hz : z ∈ y.dom t) :
      0 < z.1.2 ∧ z.1.2 ≤ x.H ∧ 0 < z.2.1 ∧ z.2.1 ≤ x.H := by
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    have ha := (mem_product.mp hp).2
    have hb' := (mem_product.mp (mem_filter.mp hq).1).1
    exact ⟨(y.tags _ ha).1.1,hf _ ha,(y.cols _ hb').1.1,hf' _ hb'⟩
  rw [y.reindex h]
  exact remove_band (y.dom t) (fun z => z.1.2) (fun z => z.2.1)
    (y.weight B t g b) hr hR hH hlog le_rfl hs hK
      (fun k l hk hl => by rw [y.restrict_sum hu]; exact hM k l hk hl)

end JointTenth.Exchange.Factor

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real WeakChenS1.Geo
open scoped Classical
noncomputable section
namespace JointTenth.Exchange
open Completion (panel Pair Coeff good row)

variable {L F e B X V : ℕ} {t : ℤ} {P : Finset Pair} {ξ : Coeff}

/-! Match the row mask, including the rows whose two coordinates have a
common prime factor. -/

lemma row_sum (hr : ∀ r ∈ P, r.1.Coprime r.2) (c n f : ℕ) :
    scene L e B t P ξ (f,n,c) =
      if c.Coprime n then r3Inner B ((L:ℤ)*e*t) P ξ (f,c,n) else 0 := by
  have h (r : Pair) (h : r ∈ P) :
      (c*r.2).Coprime (n*r.1) ↔ c.Coprime n ∧ c.Coprime r.1 ∧ n.Coprime r.2 := by
    rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right,
      Nat.coprime_comm (m:=r.2) (n:=n)]
    have hh := (hr _ h).symm
    tauto
  rw [scene,panel]
  dsimp only
  by_cases hcn : c.Coprime n
  · rw [ite_eq_left hcn,r3Inner,sum_filter]
    refine sum_congr rfl fun r hr' => ?_
    dsimp only
    by_cases hc : c.Coprime r.1 ∧ n.Coprime r.2
    · rw [ite_eq_left hc]
      have hp := (h r hr').mpr ⟨hcn,hc⟩
      simp only [row,ite_eq_left hp,mul_assoc]
    · rw [ite_eq_right hc]
      exact sum_eq_zero (fun _ _ => by rw [row,ite_eq_right
        (mt (fun he => ((h r hr').mp he).2) hc),mul_zero])
  rw [ite_eq_right hcn]
  exact sum_eq_zero (fun r hr' => sum_eq_zero (fun _ _ =>
    by rw [row,ite_eq_right (mt (fun he => ((h r hr').mp he).1) hcn),mul_zero]))

def uncutSquare (L X V F B : ℕ) (P : Finset Pair) (ξ : Coeff) :=
  r3SecondExponentialSquare B 1 ((L:ℤ)*1) (Icc 1 F) (Icc V (4*V) ×ˢ Ioc X (2*X)) P ξ
    (fun _ => 1)

lemma as_square (hr : ∀ r ∈ P, r.1.Coprime r.2) (ht : t = 1 ∨ t = -1) :
    (∑ f ∈ Icc 1 F, ∑ n ∈ Ioc X (2*X), ∑ c ∈ Icc V (4*V),
       ‖scene L 1 B t P ξ (f,n,c)‖^2) =
    uncutSquare L X V F B P (fun h r => ξ (t*h) r) := by
  rw [uncutSquare,← r3_inner_square,sum_product]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_filter,sum_product,sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun n _ => ?_
  dsimp only
  rw [row_sum hr,r3_inner_sign _ _ _ _ _ ht]
  split <;> simp

lemma estimate_of_square {Z : ℝ} (hr : ∀ r ∈ P, r.1.Coprime r.2) (ht : t = 1 ∨ t = -1)
    (h : ∀ ξ, good ξ B P → uncutSquare L X V F B P ξ ≤ Z) :
    estimate L 1 B t (Icc 1 F) (Ioc X (2*X)) (Icc V (4*V)) P Z := by
  intro ξ hξ
  rw [as_square hr ht]
  exact h _ (r3_signed_weight ht hξ)

end JointTenth.Exchange

end
end

section
/-! Two dyadic intervals cover the product of the short input with
the tag. The common divisor bound is taken at the same height. -/

open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real
open scoped Classical
noncomputable section
namespace JointTenth.Exchange

open Completion (Pair Coeff good)

open WeakChenS1.Geo

lemma estimate.join {L e B X : ℕ} {t : ℤ} {A C : Finset ℕ} {P : Finset Pair} {Z : ℝ}
    (h : estimate L e B t A (Ioc X (2*X)) C P Z)
    (h' : estimate L e B t A (Ioc (2*X) (2*(2*X))) C P Z) :
    estimate L e B t A (Ioc X (4*X)) C P (2*Z) := by
  intro ξ hw
  have hi : Ioc X (4*X) = Ioc X (2*X) ∪ Ioc (2*X) (2*(2*X)) := by
    ext n; simp only [mem_union,mem_Ioc];omega
  have hd : Disjoint (Ioc X (2*X)) (Ioc (2*X) (2*(2*X))) := by
    rw [disjoint_left]
    intro i h₁ h₂; exact (mem_Ioc.mp h₂).1.not_ge (mem_Ioc.mp h₁).2
  simp only [hi,sum_union hd,sum_add_distrib,two_mul Z]
  exact add_le_add (h ξ hw) (h' ξ hw)

namespace Factor

variable {x : Block} {y : Factor x} {A D F J B : ℕ} {M Z : ℝ} {t : ℤ}

structure Split (y : Factor x) (A D J : ℕ) : Prop where
  ap : 0 < A
  dp : 0 < D
  tag : ∀ u ∈ y.U, A ≤ u ∧ u ≤ 2*A ∧ u ≤ x.H
  col : ∀ v ∈ y.V, D ≤ v ∧ v ≤ 2*D ∧ v ≤ x.H
  a : ∀ u ∈ y.U, ‖y.a u‖ ≤ r5DispV J x.D x.R
  b : ∀ v ∈ y.V, ‖y.b v‖ ≤ r5DispV J x.D x.R

def cs (x : Block) := Icc (x.N*x.W) (4*(x.N*x.W))
def limit (x : Block) (A : ℕ) := Ioc (x.N*A) (4*(x.N*A))

def Fits (x : Block) (D F B X : ℕ) (Z : ℝ) : Prop :=
  x.e = 1 ∧ ∀ P, Rows x.L D x.T 1 P → ∀ ξ, good ξ B P →
    uncutSquare x.L X (x.N*x.W) F B P ξ ≤ Z

lemma Split.rows (w : y.Split A D J) :
    Rows x.L D x.T 1 y.P := by
  refine ⟨?_,?_⟩
  · intro r h
    obtain ⟨hv,ht⟩ := mem_product.mp (mem_filter.mp h).1
    exact ⟨mem_Icc.mpr ⟨(w.col _ hv).1,(w.col _ hv).2.1⟩,(mem_filter.mp ht).1⟩
  · intro r h
    obtain ⟨hv,ht⟩ := mem_product.mp (mem_filter.mp h).1
    exact ⟨(y.cols _ hv).2.1,(mem_filter.mp ht).2.2.1,Nat.coprime_one_right _,
      Nat.coprime_one_right _,(y.cols _ hv).2.2.1,(mem_filter.mp ht).2.2.2.1,
      (mem_filter.mp h).2.2⟩

lemma Split.slot_estimate (w : y.Split A D J)
    (ht : t = 1 ∨ t = -1) {X : ℕ} (h : Fits x D F B X Z) :
    estimate x.L x.e B t (Icc 1 F) (Ioc X (2*X)) (cs x) y.P Z := by
  rw [h.1]
  exact estimate_of_square (fun _ h => (mem_filter.mp h).2.2) ht (h.2 _ w.rows)

end Factor
end JointTenth.Exchange

end
end

section
/-! Connect the two intervals with the amplitude, phase and height
hypotheses of the tagged estimate. -/

open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real
open scoped Classical
noncomputable section
namespace JointTenth.Exchange.Factor

open Completion (Pair)
variable {x : Block} {y : Factor x} {A D F J B : ℕ} {Z δ U Y : ℝ} {t : ℤ}

def qsize (x : Block) (A : ℕ) := (x.Q:ℝ)*x.W*A
def rsize (x : Block) (D : ℕ) := (D:ℝ)*x.T
def targetSize (x : Block) := (x.H:ℝ)/((x.M:ℝ)*x.N)

lemma Split.input {B₀ : ℕ} (w : y.Split A D J) (v : x.Valid J F B₀ δ U Y)
    (ha : A ≤ x.H) (ht : t = 1 ∨ t = -1)
    (h₁ : Fits x D F B (x.N*A) Z)
    (h₂ : Fits x D F B (2*(x.N*A)) Z) :
    Input x.L x.d x.e B (4*x.H^2) t (live x t)
      (Icc 1 F) (r4Band x.Q) (Ioc x.N (2*x.N)) (Icc x.W (2*x.W))
      y.U (limit x A) (cs x) y.P x.M (rsize x D) (qsize x A) (targetSize x) (2*Z) := by
  have hn := v.Npos
  have hw := v.Wpos
  have hq := v.Qpos
  have ht' := v.Tpos
  have hA := w.ap
  have hD := w.dp
  have hm' := v.Mpos
  have hwH : x.W ≤ x.H := (Nat.le_mul_of_pos_right _ ht').trans (v.wmax.trans v.Rle)
  have hq₀ : 0 < qsize x A := by unfold qsize; positivity
  have hd : 0 < x.d := v.Dpos.trans_le
    (mem_Ico.mp (mem_filter.mp (mem_filter.mp v.dband).1).1).1
  have hB (p : R3Outer) (hp : p ∈ live x t) : 0 < p.b :=
    hn.trans (mem_Ioc.mp (Block.bounds (mem_filter.mp hp).1).2.1).1
  have hQ (p : R3Outer) (hp : p ∈ live x t) : 0 < p.q :=
    (mem_filter.mp (Block.admissible hn v.dband v.aux v.cut t p (mem_filter.mp hp).1).hq).2.1.pos
  refine ⟨hd,x.he,by rcases ht with rfl|rfl <;> decide,
    fun p h => Block.admissible hn v.dband v.aux v.cut t p (mem_filter.mp h).1,
    fun u hu => (y.tags _ hu).1.1,hQ,hB,?_,by positivity,by unfold rsize; positivity,
    hq₀,by unfold targetSize;positivity,?_,?_,?_,?_,?_,?_,
    estimate.join (w.slot_estimate ht h₁) (w.slot_estimate ht h₂)⟩
  · intro r hr
    obtain ⟨hh,hh'⟩ := mem_product.mp (mem_filter.mp hr).1
    exact ⟨(y.cols _ hh).1.1,(mem_filter.mp hh').2.2.1.pos⟩
  · intro p hp u hu
    have he := Nat.mul_le_mul (Block.bounds (mem_filter.mp hp).1).2.2.1 (w.tag _ hu).1
    refine (half_le_self hq₀.le).trans ?_
    rw [qsize]
    exact_mod_cast he.trans_eq (Nat.mul_assoc _ _ _)
  · intro p hp
    have hl := (Block.bounds (mem_filter.mp hp).1).2.2.2.2.2
    have hh := v.Lle
    rw [abs_of_nonneg (by positivity),targetSize]
    gcongr
  · intro r hr
    obtain ⟨hv,hu⟩ := mem_product.mp (mem_filter.mp hr).1
    rw [rsize]
    exact_mod_cast Nat.mul_le_mul (w.col _ hv).1 (mem_Icc.mp (mem_filter.mp hu).1).1
  · intro n h
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    exact ⟨Nat.zero_lt_of_lt hl,hu.trans
      (Nat.mul_le_mul_left 4 ((Nat.mul_le_mul v.Nle ha).trans_eq (sq x.H).symm))⟩
  · intro n h
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    exact ⟨(Nat.mul_pos hn hw).trans_le hl,hu.trans
      (Nat.mul_le_mul_left 4 ((Nat.mul_le_mul v.Nle hwH).trans_eq (sq x.H).symm))⟩
  · intro p hp u hu
    obtain ⟨ha,hb,_⟩ := Block.bounds (mem_filter.mp hp).1
    obtain ⟨h₃,h₄⟩ := mem_Ioc.mp hb
    refine ⟨mem_Ioc.mpr ⟨(Nat.mul_lt_mul_of_pos_right h₃ hA).trans_le (Nat.mul_le_mul_left _ (w.tag _ hu).1),
      (Nat.mul_le_mul h₄ (w.tag _ hu).2.1).trans_eq (by ring)⟩,?_⟩
    obtain ⟨h₅,h₆⟩ := mem_Ico.mp ha
    exact mem_Icc.mpr ⟨h₅,Nat.le_of_lt_succ h₆⟩

end JointTenth.Exchange.Factor

end
end

section
/-! The enlarged cost only involves the dyadic lengths. -/

open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real
open scoped Classical
noncomputable section
namespace JointTenth.Exchange.Factor

variable {x : Block} {y : Factor x} {A D F J B : ℕ} {Z δ U Y : ℝ} {t : ℤ}

def envelope (H M N Q W T A D F : ℕ) (Z : ℝ) :=
  (M:ℝ)/(D*T:ℕ) * (2*((5+2*((H:ℝ)/((M:ℝ)*N)))/((Q:ℝ)*W*A))) *
    √((F:ℝ)*Q*N*(2*(W:ℝ))*(2*(A:ℝ))*((r3Tau (4*H^2):ℝ)^2 * (2*Z)))

lemma envelope_nn (H M N Q W T A D F : ℕ) (Z : ℝ) :
    0 ≤ envelope H M N Q W T A D F Z := by unfold envelope;positivity

lemma Split.envelope_le (w : y.Split A D J) (hw : 0 < x.W) (hZ : 0 ≤ Z) (F : ℕ) :
    price x.d (4*x.H^2) x.M (rsize x D) (qsize x A) (targetSize x) (2*Z)
      (Icc 1 F) (r4Band x.Q) (Ioc x.N (2*x.N)) (Icc x.W (2*x.W)) y.U ≤
    envelope x.H x.M x.N x.Q x.W x.T A D F Z := by
  have h₁ : (r4Band x.Q).card ≤ x.Q := by
    exact (card_filter_le _ _).trans_eq (by rw [Nat.card_Ico]; omega)
  have h₂ : (Icc x.W (2*x.W)).card ≤ 2*x.W :=
    (card_le_card (show Icc x.W (2*x.W) ⊆ Icc 1 (2*x.W) from
      fun _ h => mem_Icc.mpr ⟨hw.trans_le (mem_Icc.mp h).1,(mem_Icc.mp h).2⟩)).trans_eq (by simp [Nat.card_Icc])
  have h₃ : y.U.card ≤ 2*A := by
    refine (card_le_card (show y.U ⊆ Icc 1 (2*A) from fun u hu =>
      mem_Icc.mpr ⟨(y.tags _ hu).1.1,(w.tag _ hu).2.1⟩)).trans_eq ?_
    simp [Nat.card_Icc]
  have h₄ : (Ioc x.N (2*x.N)).card = x.N := by rw [Nat.card_Ioc];omega
  have h₅ : (Icc 1 F).card = F := by simp [Nat.card_Icc]
  unfold price envelope mass rsize qsize targetSize
  rw [h₅,h₄,x.hd,Nat.cast_one,one_mul,Nat.cast_mul D]
  have h₂' : ((Icc x.W (2*x.W)).card:ℝ) ≤ 2*x.W := by exact_mod_cast h₂
  have h₃' : (y.U.card:ℝ) ≤ 2*A := by exact_mod_cast h₃
  gcongr

def fullPrice (H M N Q R W T A D J F : ℕ) (Z : ℝ) :=
  120*Real.log H * (((r5DispU H N)^2*(r5DispV J 1 R)^2)*(r5DispV J 1 R)^2 *
    envelope H M N Q W T A D F Z)

theorem Split.raw_bound {B₀ : ℕ} (w : y.Split A D J) (v : x.Valid J F B₀ δ U Y)
    (hb : (r4Band x.R).Nonempty) (hu : ShortUnits x.L x.A)
    (ha : A ≤ x.H) (ht : t = 1 ∨ t = -1) (hlog : 1 ≤ Real.log x.H)
    (hZ : 0 ≤ Z) (h₁ : Fits x D F B (x.N*A) Z)
    (h₂ : Fits x D F B (2*(x.N*A)) Z) {g b : ℕ → ℂ}
    (hg : ∀ m, ‖g m‖ ≤ 1) (hb' : ∀ m, ‖b m‖ ≤ 1) :
    ‖raw x B t g b‖ ≤ fullPrice x.H x.M x.N x.Q x.R x.W x.T A D J F Z := by
  have hd : x.D = 1 := Nat.le_antisymm
    (((mem_Ico.mp (mem_filter.mp (mem_filter.mp v.dband).1).1).1).trans_eq x.hd) v.Dpos
  have h := w.input (B:=B) v ha ht h₁ h₂
  unfold fullPrice
  have hα := α_pos x J
  have hβ := β_pos x J
  have h₀ := envelope_nn x.H x.M x.N x.Q x.W x.T A D F Z
  rw [← hd]
  refine y.remove hb hu v.Rpos v.Rle hlog (fun u h => (w.tag u h).2.2)
    (fun v h => (w.col v h).2.2) B t g b
    (mul_nonneg (mul_nonneg hα.le hβ.le) h₀) ?_
  intro k l hk hl
  exact (h.bound r5_test_closed r5_test_norm hα.le hβ
    (out_bound v w.a hg hk) (in_bound v w.b hb' hl)).trans
      (mul_le_mul_of_nonneg_left (w.envelope_le v.Wpos hZ F) (mul_nonneg hα.le hβ.le))

end JointTenth.Exchange.Factor

end
end

section
/-! Use the integer part of the actual Fourier cutoff. This includes
the empty frequency interval in the bound. Based on Part014 in
Dyadic2kLitHighModulusGhClosure in Goldbach-Proofs, f4c721348ad9eaa771f94ca31ca511989fca50c4,
Apache-2.0. -/

open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase
open scoped Classical FourierTransform SchwartzMap
noncomputable section
namespace JointTenth.Exchange.Factor

theorem floor_first {d e : ℕ} {t : ℤ} {A Q I W : Finset ℕ} {p : R3Outer}
    (h : R3Admissible d e t A Q I W p) (hd : 0 < d) (he : 0 < e) (hq : 0 < p.q)
    (H : ℕ) (r : ℕ × ℕ) (hr : 0 < r.1 ∧ 0 < r.2 ∧ r.1.Coprime r.2)
    (hm : p.v.1.Coprime r.1 ∧ p.v.2.Coprime r.2)
    (G : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M) (T : Finset ℕ)
    (hg : ∀ m : ℤ, G ((m:ℝ)/M) ≠ 0 → ∃ b ∈ T, m = b)
    (B : ℝ) (k : ℕ) {Z : ℝ} (hz : 0 < Z) (hb : Z * r5Length d M p r ≤ B) :
    ‖r5Sharp H d e he T G M p r - (r5Zero d G M p r +
      ∑ j ∈ r3SignedFrequencies ⌊B⌋₊, r5First H d e t G M p r j)‖ ≤
      r3TailCost G k 1 (r5Length d M p r) Z := by
  have h₁ := hr.1
  have h₂ := hr.2.1
  have hw := h.posw
  have hL : 0 < r5Length d M p r := by unfold r5Length; positivity
  have hh := norm_r3Completion_truncation_le G k hL hz zero_le_one hb
    (r5Phase H d e t p r) (fun j => (r5_phase_norm _ _ _ _ _ _ j).le)
  have hB : 0 ≤ B := le_trans (by positivity) hb
  have hf : (⌊B⌋₊ : ℤ) = ⌊B⌋ := Int.natCast_floor_eq_floor hB
  have hzero : (0:ℤ) ∈ Icc (-(⌊B⌋₊:ℤ)) ⌊B⌋₊ := by simp
  rw [r5_sharp_joint h hd he hq H r hr hm G hM T hg, ← r5_first_zero H d e t,
    r3SignedFrequencies, add_sum_erase _ _ hzero]
  simpa only [← hf, r5First, r3TailCost] using hh

variable {H d e : ℕ} {P : Finset (ℕ × ℕ)} {S : Finset R3Outer} {t : ℤ}
  {A Q I W : Finset ℕ} {a : R5Pair → ℂ} {c : ℕ × ℕ → ℂ}

theorem floor_paired (h : ∀ p ∈ S, R3Admissible d e t A Q I W p)
    (hd : 0 < d) (he : 0 < e) (hq : ∀ p ∈ S, 0 < p.q)
    (hr : ∀ r ∈ P, 0 < r.1 ∧ 0 < r.2 ∧ r.1.Coprime r.2)
    (G : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M) (T : Finset ℕ)
    (hg : ∀ m : ℤ, G ((m:ℝ)/M) ≠ 0 → ∃ b ∈ T, m = b)
    (B : ℝ) (k : ℕ) {Z L U V : ℝ} (hz : 0 < Z) (hl : 0 ≤ L) (hb : Z * L ≤ B)
    (hL : ∀ p ∈ S, ∀ r ∈ P, r5Length d M p r ≤ L)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (ha : ∀ p ∈ S, ‖a p.original‖ ≤ U) (hc : ∀ r ∈ P, ‖c r‖ ≤ V) :
    ‖r5Paired S P a c (r5Sharp H d e he T G M) -
      (r5Paired S P a c (r5Zero d G M) + r5Nonzero H d e t S P a c G M ⌊B⌋₊)‖ ≤
      ((A.card:ℝ)*Q.card*I.card*W.card) *
        (U * ((P.card:ℝ) * (V * r3TailCost G k 1 L Z))) := by
  let g (p : R3Outer) (r : ℕ × ℕ) := r5Sharp H d e he T G M p r -
    (r5Zero d G M p r + ∑ j ∈ r3SignedFrequencies ⌊B⌋₊, r5First H d e t G M p r j)
  have hD : 0 ≤ r3TailCost G k 1 L Z := by
    have := apply_nonneg (SchwartzMap.seminorm ℝ (k + 2) 0) (𝓕 G)
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  have hgg (p : R3Outer) (hp : p ∈ S) (r : ℕ × ℕ) (hm : r ∈ r5Mask p P) :
      ‖g p r‖ ≤ r3TailCost G k 1 L Z := by
    obtain ⟨hr',hmask⟩ := mem_filter.mp hm
    have hle := hL p hp r hr'
    exact (floor_first (h _ hp) hd he (hq _ hp) H r (hr r hr') hmask G hM T hg B k hz
      ((mul_le_mul_of_nonneg_left hle hz.le).trans hb)).trans
        (r3_tail_mono G k hz zero_le_one (by unfold r5Length; positivity) le_rfl hle)
  have hn := (r5_paired_norm hu hv hD ha hc hgg).trans
    (mul_le_mul_of_nonneg_right
      (show (S.card:ℝ) ≤ (A.card:ℝ)*Q.card*I.card*W.card from by exact_mod_cast r3_outer_count h)
      (by positivity))
  simpa only [r5Nonzero, r5Paired, g, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] using hn

def boundB (H M Q D R : ℕ) := ⌊r6BoxU H * r5LengthCap M Q D R⌋₊
def countB (x : Block) := boundB x.H x.M x.Q x.D x.R

end JointTenth.Exchange.Factor

end
end
