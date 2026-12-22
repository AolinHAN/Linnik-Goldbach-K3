import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrFullMomentDefs
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPriceDefs

/-!
Based on the MomentIndex section of PortWangSieveSbbSameBandPairLowerPremise.
The outer Cauchy estimate retains the full frequency sum. Adapted from
RoughSemiprimeJointTenth.OuterAverages, 5612b251809fbc85ad69ce026046599dcc768c52,
Apache-2.0.
-/

open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset Real
open scoped Classical
noncomputable section
open BB.Rates (scene moment quota)
namespace MR.Rates

variable {ε : ℝ} {H M N Q R A K L m : ℕ} {t t' : ℤ} {S : Finset R3Outer} {U P : Finset ℕ}

private theorem weight_exp {T X Y D Z W : ℝ} (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hw : 1 ≤ W)
    (h : T ^ 2 * X ^ 2 ≤ Y * (D ^ 2 * (W * Z))) :
    T * X ≤ √(Y * (D ^ 2 * Z)) * W := by
  have hw' : 0 ≤ W := zero_le_one.trans hw
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
  exact h.trans ((le_mul_of_one_le_right (by positivity) hw).trans_eq (by ring))

private theorem outer_sum_bound {ι : Type} (I : Finset ι) (a f g : ι → ℂ)
    {T α β B : ℝ} (hT : 0 < T) (hα : 0 ≤ α) (hβ : 0 < β)
    (ha : ∀ z ∈ I, ‖a z‖ ≤ α) (hid : ∀ z, f z = (β:ℂ)*g z)
    (hn : T * (∑ z ∈ I, ‖g z‖) ≤ B) :
    T * ‖∑ z ∈ I, a z * f z‖ ≤ α * β * B := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hT.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (mul_nonneg hα hβ.le))
  rw [mul_left_comm (α * β)]
  apply mul_le_mul_of_nonneg_left _ hT.le
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [hid,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hβ,mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha _ hz) (by positivity)

theorem outer_cs (h : Fit ε H M N Q R A K) (hL : 0 < L) (hl : (L:ℝ) ≤ (H:ℝ)^(1+0.30*ε:ℝ))
    (hM : FullMomentAt ε m H) (ht : t = 1 ∨ t = -1) (ht' : t' = 1 ∨ t' = -1)
    (hs : ∀ p ∈ S, R3Admissible 1 1 t (Icc 1 (N/Q)) (Ico Q (2*Q))
      (Ioc N (2*N)) (Icc R (2*R)) p)
    (hu : U ⊆ Icc A (2*A))
    (hn : ∀ n ∈ Ioc (N*A) (4*(N*A)), 0 < n ∧ n ≤ 4*H^2)
    (hc : ∀ c ∈ Icc (N*R) (4*(N*R)), 0 < c ∧ c ≤ 4*H^2)
    (hi : ∀ p ∈ S, ∀ u ∈ U,
      p.b*u ∈ Ioc (N*A) (4*(N*A)) ∧ p.n*p.w ∈ Icc (N*R) (4*(N*R)))
    (hp : ∀ d ∈ P, K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d)
    (T v v' : ℝ) (hT : 0 < T)
    (hreg : (L ≤ 16*H ∧ (H:ℝ)^(-(1/10^18:ℝ)) ≤ T ∧ T ≤ 16 ∧ v' = v) ∨
      (16*H < L ∧ T = (L:ℝ)/H ∧ v' = T*v))
    {a : Outer → ℂ} {b : ℕ → ℂ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (ha : ∀ z ∈ S ×ˢ U, ‖a z‖ ≤ α) (hb : ∀ d ∈ P, ‖b d‖ ≤ β) :
    T * ‖∑ z ∈ S ×ˢ U, a z * scene L K t' v' ((Q:ℝ)*R^2/M/T) P b (index z)‖ ≤
      α * β * budget H N Q R A K * (1 + |v|)^m := by
  let b' : ℕ → ℂ := fun d => b d / (β:ℂ)
  have hb' : ∀ d ∈ P, ‖b' d‖ ≤ 1 := by
    intro d hd
    unfold b'
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hβ]
    exact (div_le_one hβ).2 (hb d hd)
  have ht0 : t ≠ 0 := by rcases ht with h | h <;> omega
  let F := scene L K t' v' ((Q:ℝ)*R^2/M/T) P b'
  have hid (i : Ind) : scene L K t' v' ((Q:ℝ)*R^2/M/T) P b i = (β:ℂ)*F i := by
    simp only [F,BB.Rates.scene,b',mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [← mul_assoc,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hβ.ne')]
  have hsum : T^2 * (∑ z ∈ S ×ˢ U, ‖F (index z)‖^2) ≤
      (r3Tau (4*H^2):ℝ)^2 * ((1+|v|)^m * quota H N R A K) := by
    refine (mul_le_mul_of_nonneg_left (group_index one_pos one_pos ht0 hs
      (fun _ h₀ => h.ap.trans_le (mem_Icc.mp (hu h₀)).1) hn hc hi F) (sq_nonneg T)).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simpa only [moment,F,BB.Rates.scene,quota,mul_assoc] using hM h hL hl t' ht' T v v' hreg P b' hp hb'
  have hcard : ((S ×ˢ U).card:ℝ) ≤ ((Icc 1 (N/Q)).card:ℝ)*(Ico Q (2*Q)).card*
      (Ioc N (2*N)).card*(Icc R (2*R)).card*(Icc A (2*A)).card := by
    rw [card_product]
    exact_mod_cast Nat.mul_le_mul (r3_outer_count hs) (card_le_card hu)
  have hcs : (∑ z ∈ S ×ˢ U, ‖F (index z)‖)^2 ≤
      ((S ×ˢ U).card:ℝ) * ∑ z ∈ S ×ˢ U, ‖F (index z)‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (S ×ˢ U) (fun _ => (1:ℝ)) (fun z => ‖F (index z)‖)
  have hq : 0 ≤ quota H N R A K := by unfold quota; positivity
  have hcs' := mul_le_mul_of_nonneg_left hcs (sq_nonneg T)
  rw [mul_left_comm] at hcs'
  have hcs'' := hcs'.trans (mul_le_mul hcard hsum (by positivity) (by positivity))
  have hw : 1 ≤ (1+|v|)^m := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  rw [mul_assoc (α * β)]
  have hY := (Nat.cast_nonneg _).trans hcard
  have hall := weight_exp hY hq hw hcs''
  exact outer_sum_bound (S ×ˢ U) a (fun z => BB.Rates.scene L K t' v' ((Q:ℝ)*R^2/M/T) P b
    (index z)) (fun z => F (index z)) hT hα hβ ha
    (fun z => hid (index z)) hall

end MR.Rates
end
