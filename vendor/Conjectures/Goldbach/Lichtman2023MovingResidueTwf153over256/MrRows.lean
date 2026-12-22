import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrRowsBase
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrCenterOne

/-!
Adapted from Goldbach-Proofs, Apache-2.0, logtrusoul's
Dyadic2kLitHighModulusGhClosure Parts 011 and 012,
PortWangSieveS1BaseCountLowerPremise/MotionEstimates.lean,
RoughSemiprimeJointTenth/MovingResidue.lean and
PortWangSieveSbbSameBandPairLowerPremise/MoveFinal.lean.
The auxiliary modulus equals one. The right coefficient can vary with the row.
-/

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter FIGold
open Wang2.Pack (Weight save)
open JointTenth.Variance (Physical Scale)
open BB.Move (weight weight_nonneg weight_one)
open scoped Classical

namespace MR
namespace Row

variable {H M N Q R : ℕ} {x : Shell} {B α : Weight} {S : Finset ℕ} {w : Rows}

theorem divisor_energy (h : Rect H M N x B α) (hs : Scale H N Q 1 R)
    (hw : Family H Q R x S w) (hl : 2 ≤ Real.log H) (j : ℕ) :
    (∑ b ∈ S, ((b.divisors.card : ℝ)^j)^2) ≤
      (Q:ℝ) * (Real.log H)^r4EnergyPow j := by
  have hQ := hs.qsmall.trans ((Nat.le_mul_of_pos_left N
    (show 0 < M by have := h.phys.order; have := h.phys.short; omega)).trans h.phys.upper)
  have ht : S ⊆ Ioc 0 (2*Q) := by
    intro b hb
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (hw.band b hb)
    exact mem_Ioc.mpr ⟨hs.qpos.trans_le h₁,h₂.le⟩
  exact r4_L2 (j := j) hs.qpos hQ ht hl (fun b => (b.divisors.card:ℝ)^j)
    (fun b _ => pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ Real.log H)) _)
    (fun _ _ => by positivity)

def price := r4EnergyPow 2 + r4EnergyPow 7

theorem outer_energy (h : Rect H M N x B α) (hs : Scale H N Q 1 R)
    (hw : Family H Q R x S w) (hl : 2 ≤ Real.log H) :
    (∑ z ∈ S ×ˢ r4MS M, outer B z ^ 2) ≤ (M:ℝ)*Q*(Real.log H)^price := by
  have hm := h.phys.short.trans h.phys.order
  have hms : r4MS M ⊆ Ioc 0 (2*M) :=
    (filter_subset _ _).trans (Ioc_subset_Ioc_left (Nat.zero_le _))
  have hh := r4_L2 (j := 7) (by omega : 0 < M) (ranges h.phys).1 hms hl
    (fun m => |B m|) (fun m _ => h.phys.longWeight m) (fun _ _ => abs_nonneg _)
  have hq := divisor_energy h hs hw hl 2
  have hl₀ := Real.log_natCast_nonneg H
  refine le_trans ?_ ((mul_le_mul hq hh (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)).trans_eq ?_)
  · rw [sum_product, sum_mul_sum]
    exact le_of_eq (sum_congr rfl fun b _ => sum_congr rfl fun m _ => mul_pow _ _ _)
  · rw [price,pow_add]
    ring

theorem row_mass (h : Rect H M N x B α) :
    r5RowMass N α 1 0 ≤ (N:ℝ) * Real.log H := by
  simp only [r5RowMass,Nat.mod_one,ite_true]
  refine (sum_le_sum fun n _ => h.bound n).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*N-N=N by omega]

def LossAt (H p : ℕ) : Prop :=
  ∀ (R b m : ℕ) (ell : Right), R4Lambda 1 1 R H ell →
    0 < R → 2*R ≤ H → 0 < b → 0 < m → m ≤ H →
    r5Loss H R 1 b m ell ^ 2 ≤ ((Real.log H)^p)⁻¹

theorem eventually_loss (p : ℕ) : ∀ᶠ H : ℕ in atTop, LossAt H p := by
  filter_upwards [r5_loss_le 1 p,eventually_gt_atTop 0] with H ht hH R b m ell he hr hu hb hm hmH
  simpa using ht 1 R 1 b m ell he (center_one hH) hr hu hb hm hmH

theorem difference {p : ℕ} (h : Rect H M N x B α) (hs : Scale H N Q 1 R)
    (hw : Family H Q R x S w) (ht : LossAt H p) {b m : ℕ} (hb : b ∈ S) (hm : m ∈ r4MS M) :
    ‖entry H N R x α w (b,m) - adjusted H N R x α w (b,m)‖^2 ≤
      ((N:ℝ)*Real.log H)^2 * ((Real.log H)^p)⁻¹ *
        ((b.divisors.card:ℝ)/(Q:ℝ))^2 := by
  have hQ := (mem_Ico.mp (hw.band b hb)).1
  have hb₀ := hs.qpos.trans_le hQ
  have hmH := (mem_Ioc.mp (mem_filter.mp hm).1).2.trans (ranges h.phys).1
  have he := ht R b m (w b) (hw.lambda hb) hs.rpos hs.cap hb₀ (mem_filter.mp hm).2.pos hmH
  have hφ : (b.totient:ℝ)⁻¹ ≤ (b.divisors.card:ℝ)/(Q:ℝ) :=
    (reciprocal_totient_le_divisor_card_div hb₀).trans
      (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hs.qpos)
        (by exact_mod_cast hQ))
  have hx := move_row_cancel H x.J N R α (w b) (⟨1,0⟩,m,b,1)
  change entry H N R x α w (b,m) - adjusted H N R x α w (b,m) =
    r4Inner H N R α (w b) 1 0 m b 1 - r5Inner H N R α (w b) 1 0 m b 1 at hx
  rw [hx]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (r5_row_error H N R α (w b) 1 0 m b 1 (by simpa using hb₀)) 2).trans ?_
  rw [mul_one,div_eq_mul_inv,mul_pow,mul_pow]
  have hl₀ := Real.log_natCast_nonneg H
  exact mul_le_mul
    (mul_le_mul (pow_le_pow_left₀ (r5_row_mass_nonneg _ _ _ _) (row_mass h) 2)
      he (sq_nonneg _) (sq_nonneg _))
    (pow_le_pow_left₀ (by positivity) hφ 2) (sq_nonneg _) (by positivity)

theorem difference_energy {p : ℕ} (h : Rect H M N x B α) (hs : Scale H N Q 1 R)
    (hw : Family H Q R x S w) (hl : 2 ≤ Real.log H)
    (ht : LossAt H (p + r4EnergyPow 1 + 2)) :
    (∑ z ∈ S ×ˢ r4MS M, ‖entry H N R x α w z - adjusted H N R x α w z‖^2) ≤
      r4V0 H M N Q 1 p := by
  let C := ((N:ℝ)*Real.log H)^2 * ((Real.log H)^(p + r4EnergyPow 1 + 2))⁻¹
  have hL : 0 < Real.log H := by linarith
  have hC : 0 ≤ C := by unfold C; positivity
  have hQ : (0:ℝ) < Q := by exact_mod_cast hs.qpos
  have hcard : ((r4MS M).card : ℝ) ≤ M := by
    have he : (r4MS M).card ≤ M := by
      refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Ioc]
      omega
    exact_mod_cast he
  have hq := divisor_energy h hs hw hl 1
  simp only [pow_one] at hq
  calc
    _ ≤ ((r4MS M).card : ℝ) * C * (∑ b ∈ S, (b.divisors.card:ℝ)^2) / (Q:ℝ)^2 := by
      rw [sum_product,mul_sum,sum_div]
      refine sum_le_sum fun b hb => ?_
      refine (sum_le_sum fun m hm => difference h hs hw ht hb hm).trans_eq ?_
      rw [sum_const,nsmul_eq_mul,div_pow]
      unfold C
      ring
    _ ≤ (M:ℝ) * C * ((Q:ℝ)*(Real.log H)^r4EnergyPow 1) / (Q:ℝ)^2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right hcard hC) hq
          (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (sq_nonneg _)
    _ = _ := by
      rw [r4V0,Nat.cast_one,mul_one]
      unfold C
      rw [pow_add,pow_add]
      field_simp

theorem adjusted_energy (H M N R : ℕ) (x : Shell) (α : Weight) (S : Finset ℕ) (w : Rows) :
    (∑ z ∈ S ×ˢ r4MS M, ‖adjusted H N R x α w z‖^2) ≤
      smoothCost H M N R x α S w := by
  have hs : r4MS M ⊆ r5MS M := fun m hm => by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  rw [sum_product]
  refine sum_le_sum fun b _ => ?_
  simp only [BB.Move.moveSmoothBlock,range_one,sum_singleton]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun m _ _ => mul_nonneg (weight_nonneg M m) (sq_nonneg _)))
  exact le_of_eq (sum_congr rfl fun m hm => by rw [weight_one hm,one_mul]; rfl)

theorem variance {p : ℕ} (h : Rect H M N x B α) (hs : Scale H N Q 1 R)
    (hw : Family H Q R x S w) (hl : 2 ≤ Real.log H)
    (ht : LossAt H (p + r4EnergyPow 1 + 2))
    (hg : smoothCost H M N R x α S w ≤ r4V0 H M N Q 1 p) :
    (∑ z ∈ S ×ˢ r4MS M, ‖entry H N R x α w z‖^2) ≤ 4*r4V0 H M N Q 1 p := by
  have ha := (adjusted_energy H M N R x α S w).trans hg
  have hb := difference_energy h hs hw hl ht
  refine le_trans ?_ ((add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  let u := entry H N R x α w z
  let v := adjusted H N R x α w z
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add u v) 2).trans
    (by nlinarith only [sq_nonneg (‖u-v‖-‖v‖)])

def target (p : ℕ) := price + 2*p + 2

theorem cost {p : ℕ} (h : Rect H M N x B α) (hs : Scale H N Q 1 R)
    (hw : Family H Q R x S w) (hl : 2 ≤ Real.log H)
    (ht : LossAt H (target p + r4EnergyPow 1 + 2))
    (hg : smoothCost H M N R x α S w ≤ r4V0 H M N Q 1 (target p)) :
    cellCost H R S w (fun q => centered H x.J q (α * B)) ≤ save H p := by
  have hL : 0 < Real.log H := by linarith
  have hQ : (0:ℝ) < Q := by exact_mod_cast hs.qpos
  apply le_of_sq_le_sq _ (by unfold save; positivity)
  refine (cauchy h R S w).trans ?_
  refine (mul_le_mul (outer_energy h hs hw hl) (variance h hs hw hl ht hg)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  have ha := r4_absorb hQ (show (0:ℝ) < 1 by norm_num) (Nat.cast_nonneg M)
    (Nat.cast_nonneg N) (by exact_mod_cast h.phys.upper : (M:ℝ)*N ≤ H) hl price p
  rw [mul_one] at ha
  rw [mul_left_comm _ (4:ℝ),r4V0,Nat.cast_one,target]
  exact (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by unfold save; ring)

end Row

theorem cell_of_smooth {ε : ℝ} (h : SmoothBound ε) : CellBound ε := by
  intro p
  obtain ⟨u, hu⟩ := h (Row.target p)
  refine ⟨u, ?_⟩
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hu,hlog.eventually_ge_atTop 2,
    ht.eventually (Row.eventually_loss (Row.target p + r4EnergyPow 1 + 2))]
    with k hg hl he H x hx M N B α hr hb Q R A K hp S w hw hz
  exact Row.cost hr hp.scale hw hl he (hg x hx M N B α hr hb Q R A K hp S w hw hz)

end MR
end
