import Conjectures.Goldbach.RoughSemiprimeJointTenth.OuterAverages
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.Separate

/- MomentDefs -/
section

/-!
The shape is adapted from RoughSemiprimeJointTenth.SpectralMoment and
PortWangSieveS2SecondCutoffBaseLower.SpectralMoment (Apache-2.0).
The right-hand weight has two representations with distinct upper bounds.
-/

open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace BB.Rates

structure Shape (H J R W T : ℕ) (ell : ℕ → ℕ → ℂ) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  c : ∀ n, |a n| ≤ (n.divisors.card:ℝ)^J
  d : ∀ n, |b n| ≤ (n.divisors.card:ℝ)^J
  s : ∀ n, a n ≠ 0 → PrimeSupport H n
  t : ∀ n, b n ≠ 0 → PrimeSupport H n
  w : InBox W a
  v : InBox T b
  conv : ∀ r ∈ r4Rs H R, ell 1 r = (divisorConvolution a b r:ℂ)

structure Fit (H M N Q R A K : ℕ) : Prop where
  mp : 0 < M
  np : 0 < N
  qp : 0 < Q
  rp : 0 < R
  ap : 0 < A
  kp : 0 < K
  ml : H ≤ 10000000*M*N
  mu : M*N ≤ H
  ad : R ≤ 4*A*K ∧ A*K ≤ 2*R
  nlo : 0.024 ≤ r6Log H N
  nhi : r6Log H N ≤ 0.4045
  qhi : r6Log H Q + 0.000009 ≤ r6Log H N
  total : r6Log H N + r6Log H R ≤ 0.594971
  diag : 2*(r6Log H N+r6Log H R)-1+0.00015 ≤ r6Log H K
  dual : r6Log H K+(r6Log H N-r6Log H Q)/2 ≤ 0.24694

def Contract (H J M N Q R : ℕ) (ell : ℕ → ℕ → ℂ) : Prop :=
  ∃ A K : ℕ, Fit H M N Q R A K ∧ Nonempty (Shape H J R R 1 ell) ∧
    ∃ y : Shape H J R A K ell, ∀ n, y.b n ≠ 0 → Squarefree n

end BB.Rates

end

end

/- MomentInput -/
section

open Goldbach.Dyadic2k.HighModulus Finset
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.Rates

def pulse (L K : ℕ) (t : ℤ) (v B : ℝ) (f x c d : ℕ) : ℂ :=
  if (x*d).Coprime c then
    ∑' j : ℤ, if j = 0 then 0 else
      𝓕 (Separate.test (v*((d:ℝ)/K)) : ℝ → ℂ) ((j:ℝ)/B) *
      dispersionInversePhase c ((L:ℤ)*t*f*j) (x*d)
  else 0

def moment (L F V C K : ℕ) (t : ℤ) (v B : ℝ) (S : Finset ℕ) (b : ℕ → ℂ) :=
  ∑ f ∈ Icc 1 F, ∑ x ∈ Ioc V (4*V), ∑ c ∈ Icc C (4*C),
    ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖^2

def MomentAt (H m : ℕ) : Prop :=
  ∀ {M N Q R A K L : ℕ}, Fit H M N Q R A K → H ≤ 2*L → L ≤ H →
    ∀ (t : ℤ), (t = 1 ∨ t = -1) → ∀ (v : ℝ) (S : Finset ℕ) (b : ℕ → ℂ),
    (∀ d ∈ S, K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
    (∀ d ∈ S, ‖b d‖ ≤ 1) →
    moment L (N/Q) (N*A) (N*R) K t v ((Q:ℝ)*R^2/M) S b ≤
      (1+|v|)^m * (H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2

end BB.Rates

end

end

/- MomentLarge -/
section

open Finset
noncomputable section
namespace BB.Rates

def LargeAt (H m : ℕ) : Prop :=
  ∀ {M N Q R A K L : ℕ}, Fit H M N Q R A K → H ≤ 2*L → L ≤ H →
    (H:ℝ)^(-(1/10000000:ℝ)) ≤ (Q:ℝ)*R^2/M →
    ∀ (t : ℤ), (t = 1 ∨ t = -1) → ∀ (v : ℝ) (S : Finset ℕ) (b : ℕ → ℂ),
    (∀ d ∈ S, K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
    (∀ d ∈ S, ‖b d‖ ≤ 1) →
    moment L (N/Q) (N*A) (N*R) K t v ((Q:ℝ)*R^2/M) S b ≤
      (1+|v|)^m * (H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2

end BB.Rates

end

end

/- MomentPrice -/
section

open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset Real
noncomputable section
namespace BB.Rates

def quota (H N R A K : ℕ) :=
  (H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2

def price (H M N Q R A K J : ℕ) (D : ℝ) :=
  (((Q:ℝ)*R^2/M)⁻¹) *
    ((r5DispU H N)^2 * (r5DispV J 1 R)^2 * (r5DispV J 1 R)^2 *
      √(mass (4*H^2) (Icc 1 (N/Q)) (r4Band Q) (Ioc N (2*N))
        (Icc R (2*R)) (Icc A (2*A)) (quota H N R A K)) * D)

end BB.Rates

end

end

/- MomentIndex -/
section

/-!
The outer Cauchy estimate retains the full frequency sum. Adapted from
RoughSemiprimeJointTenth.OuterAverages, 5612b251809fbc85ad69ce026046599dcc768c52,
Apache-2.0.
-/

open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset Real
open scoped Classical
noncomputable section
namespace BB.Rates

variable {H M N Q R A K L m : ℕ} {t : ℤ} {S : Finset R3Outer} {U P : Finset ℕ}

def scene (L K : ℕ) (t : ℤ) (v B : ℝ) (P : Finset ℕ) (b : ℕ → ℂ) (i : Ind) :=
  ∑ d ∈ P, b d * pulse L K t v B i.1 i.2.1 i.2.2 d

def budget (H N Q R A K : ℕ) : ℝ :=
  √(mass (4*H^2) (Icc 1 (N/Q)) (r4Band Q) (Ioc N (2*N))
    (Icc R (2*R)) (Icc A (2*A)) (quota H N R A K))

theorem outer_cs (h : Fit H M N Q R A K) (hL : H ≤ 2*L) (hl : L ≤ H)
    (hM : MomentAt H m) (ht : t = 1 ∨ t = -1)
    (hs : ∀ p ∈ S, R3Admissible 1 1 t (Icc 1 (N/Q)) (r4Band Q)
      (Ioc N (2*N)) (Icc R (2*R)) p)
    (hu : U ⊆ Icc A (2*A))
    (hn : ∀ n ∈ Ioc (N*A) (4*(N*A)), 0 < n ∧ n ≤ 4*H^2)
    (hc : ∀ c ∈ Icc (N*R) (4*(N*R)), 0 < c ∧ c ≤ 4*H^2)
    (hi : ∀ p ∈ S, ∀ u ∈ U,
      p.b*u ∈ Ioc (N*A) (4*(N*A)) ∧ p.n*p.w ∈ Icc (N*R) (4*(N*R)))
    (hp : ∀ d ∈ P, K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d)
    (v : ℝ) {a : Outer → ℂ} {b : ℕ → ℂ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (ha : ∀ z ∈ S ×ˢ U, ‖a z‖ ≤ α) (hb : ∀ d ∈ P, ‖b d‖ ≤ β) :
    ‖∑ z ∈ S ×ˢ U, a z * scene L K t v ((Q:ℝ)*R^2/M) P b (index z)‖ ≤
      α * β * budget H N Q R A K * (1 + |v|)^m := by
  let b' : ℕ → ℂ := fun d => b d / (β:ℂ)
  have hb' : ∀ d ∈ P, ‖b' d‖ ≤ 1 := by
    intro d hd
    unfold b'
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hβ]
    exact (div_le_one hβ).2 (hb d hd)
  have ht' : t ≠ 0 := by rcases ht with h | h <;> omega
  let F := scene L K t v ((Q:ℝ)*R^2/M) P b'
  have hid (i : Ind) : scene L K t v ((Q:ℝ)*R^2/M) P b i = (β:ℂ)*F i := by
    simp only [F,scene,b',mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [← mul_assoc,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hβ.ne')]
  have hsum : (∑ z ∈ S ×ˢ U, ‖F (index z)‖^2) ≤
      (r3Tau (4*H^2):ℝ)^2 * ((1+|v|)^m * quota H N R A K) := by
    refine (group_index one_pos one_pos ht' hs
      (fun _ h₀ => h.ap.trans_le (mem_Icc.mp (hu h₀)).1) hn hc hi F).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simpa only [moment,F,scene,quota,mul_assoc] using hM h hL hl t ht v P b' hp hb'
  have hcard : ((S ×ˢ U).card:ℝ) ≤ ((Icc 1 (N/Q)).card:ℝ)*(r4Band Q).card*
      (Ioc N (2*N)).card*(Icc R (2*R)).card*(Icc A (2*A)).card := by
    rw [card_product]
    exact_mod_cast Nat.mul_le_mul (r3_outer_count hs) (card_le_card hu)
  have hcs : (∑ z ∈ S ×ˢ U, ‖F (index z)‖)^2 ≤
      ((S ×ˢ U).card:ℝ) * ∑ z ∈ S ×ˢ U, ‖F (index z)‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (S ×ˢ U) (fun _ => (1:ℝ)) (fun z => ‖F (index z)‖)
  have hq : 0 ≤ quota H N R A K := by unfold quota; positivity
  have hcs' := hcs.trans (mul_le_mul hcard hsum (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity))
  have hn' : (∑ z ∈ S ×ˢ U, ‖F (index z)‖) ≤ budget H N Q R A K * (1+|v|)^m := by
    apply le_of_sq_le_sq _ (by unfold budget; positivity)
    rw [mul_pow, budget, sq_sqrt (by unfold mass; positivity)]
    refine hcs'.trans ?_
    have hw : 1 ≤ (1+|v|)^m := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
    unfold mass
    rw [sq ((1+|v|)^m)]
    exact (le_mul_of_one_le_right (by positivity) hw).trans_eq (by ring)
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc (α * β)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn' (mul_nonneg hα hβ.le))
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [hid,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hβ,mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha _ hz) (by positivity)

end BB.Rates

end

end
