import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrStripScale

/-! The zero Fourier mode on the narrow window is small even for
an arbitrary choice of b-dependent weights. -/
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (Weight)
open scoped Classical FourierTransform
namespace MR.Strip

variable {H M N Q R A K b : ℕ} {ε T : ℝ} {x : Shell} {B α : Weight} {F : Windows}
    {S : Finset ℕ} {w : Rows}

def sharpK (J M b : ℕ) (F : Windows) : Kernel := fun u v =>
  if r5IsGood u v then
    ∑ m ∈ r5MS M, F u.1 ((m:ℝ)/M) * (r5S J b m u * star (r5S J b m v))
  else 0

def zeroK (M b : ℕ) (F : Windows) : Kernel := fun u v =>
  if r5IsGood u v then
    if u.1 % b = v.1 % b then 𝓕 (F u.1 : ℝ → ℂ) 0 * M / (b:ℂ) else 0
  else 0

theorem win_le (H M N R : ℕ) (x : Shell) (α : Weight) (S : Finset ℕ) (w : Rows)
    (F : Windows) :
    winPart H M N R x α S w F ≤
      (∑ b ∈ S, ‖r5Pairs H N R b 1 1 α (w b) (sharpK x.J M b F)‖) +
       ∑ b ∈ S, ‖r5Pairs H N R b 1 1 α (w b) (zeroK M b F)‖ := by
  unfold winPart part
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have h : winJJ x.J M b F =
      (fun u v => sharpK x.J M b F u v - zeroK M b F u v) := by
    funext u v
    by_cases hg : r5IsGood u v <;> simp only [winJJ,sharpK,zeroK,hg,ite_true,ite_false,sub_zero]
  dsimp only
  rw [h,← r5_pairs_sub]
  exact (Complex.re_le_norm _).trans (norm_sub_le _ _)

private theorem right_card (H R : ℕ) : ((r4Rs H R).card:ℝ) ≤ 2*R := by
  have h := card_le_card (r4_zero_r_sub H R)
  rw [Nat.card_Ioc,Nat.sub_zero] at h
  exact_mod_cast h

private theorem count_coords (H N R b : ℕ) :
    ((r4ZeroCoords H N R b 1 1).card:ℝ) ≤ N * (2*(R:ℝ)) := by
  have hs : r4ZeroCoords H N R b 1 1 ⊆ Ioc N (2*N) ×ˢ r4Rs H R := filter_subset _ _
  refine (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)).trans ?_
  rw [card_product,Nat.cast_mul,short_card]
  exact mul_le_mul_of_nonneg_left (right_card H R) (by positivity)

private theorem count_near (hp : Params ε H M N Q R A K)
    (hb : Q ≤ b) (n : ℕ) :
    (((r4ZeroCoords H N R b 1 1).filter (fun v => v.1 ≡ n [MOD b])).card:ℝ) ≤
      (2*N/(Q:ℝ)) * (2*R) := by
  have hs : (r4ZeroCoords H N R b 1 1).filter (fun v => v.1 ≡ n [MOD b]) ⊆
      ((Ioc N (2*N)).filter (fun j => j ≡ n [MOD b])) ×ˢ r4Rs H R := by
    intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    obtain ⟨hn,hr⟩ := mem_product.mp (mem_filter.mp hv).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hn,he⟩,hr⟩
  refine (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)).trans ?_
  rw [card_product,Nat.cast_mul]
  have hq := hp.scale.qsmall
  exact mul_le_mul (near_card (s:=Ioc N (2*N)) (by exact subset_rfl) hp.fit.qp
    (by omega) hb n) (right_card H R) (by positivity) (by positivity)

private theorem coeff (ht : Small H T) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w)
    (hb : b ∈ S) {u : ℕ × ℕ} (hu : u ∈ r4ZeroCoords H N R b 1 1) :
    ‖r4ZeroTerm (w b) (fun n => (α n:ℂ)) 1 u‖ ≤ Real.log H * T / R := by
  have hv := (mem_product.mp (mem_filter.mp hu).1).2
  obtain ⟨hr₀,hR,hr₂⟩ := r4_zero_r_range hv
  have hT := (hw.size b hb _ hv).trans
    (ht.tau _ hr₀ (hr₂.trans (hp.scale.cap.trans (Nat.le_self_pow (by decide) H))))
  have hL := Real.log_natCast_nonneg H
  have hRp : 0 < (R:ℝ) := by exact_mod_cast hp.fit.rp
  rw [r4ZeroTerm,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
  exact div_le_div₀ (mul_nonneg hL (zero_le_one.trans ht.one))
    (mul_le_mul (hr.bound _) hT (norm_nonneg _) hL) hRp (Nat.cast_le.mpr hR)

private theorem kernel_bound (hF : Narrow H M N x F)
    (hq : 0 < Q) (hb : Q ≤ b) {u : ℕ × ℕ} (hu : u ∈ r4ZeroCoords H N R b 1 1)
    (v : ℕ × ℕ) : ‖zeroK M b F u v‖ ≤ 100 * rho H * M / Q := by
  have hn := (mem_product.mp (mem_filter.mp hu).1).1
  have hρ := rho_nonneg H
  unfold zeroK
  split_ifs
  · rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hF _ hn).1 (by positivity))
      (by exact_mod_cast hq) (Nat.cast_le.mpr hb)
  all_goals rw [norm_zero]; positivity

private theorem zero_row (ht : Small H T) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w)
    (hb : b ∈ S) (hF : Narrow H M N x F) :
    ‖r5Pairs H N R b 1 1 α (w b) (zeroK M b F)‖ ≤
      (N * (2*(R:ℝ))) * (2*N/(Q:ℝ) * (2*R) *
        ((Real.log H * T / R)^2 * (100 * rho H * M / Q))) := by
  have hρ := rho_nonneg H
  have hbq := (mem_Ico.mp (hw.band b hb)).1
  have hL := Real.log_natCast_nonneg H
  have hT := zero_le_one.trans ht.one
  simp only [r5Pairs,Nat.mod_one,ite_true]
  refine (norm_sum_le _ _).trans (bounded (count_coords H N R b) (by positivity) ?_)
  intro u hu
  refine (norm_sum_le _ _).trans (supported (fun v => v.1 ≡ u.1 [MOD b])
    (count_near hp hbq u.1) (by positivity) ?_ ?_)
  · intro v _ hv
    have hne : ¬ u.1 % b = v.1 % b := fun h => hv (Eq.symm h)
    simp only [zeroK,hne,ite_false,ite_self,mul_zero,norm_zero]
  · intro v hv _
    rw [norm_mul,norm_mul,norm_star,sq]
    exact mul_le_mul (mul_le_mul (coeff ht hr hp hw hb hu)
      (coeff ht hr hp hw hb hv) (norm_nonneg _) (by positivity))
      (kernel_bound hF hp.fit.qp hbq hu v) (norm_nonneg _) (by positivity)

theorem zero_sum (ht : Small H T) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w)
    (hF : Narrow H M N x F) :
    (∑ b ∈ S, ‖r5Pairs H N R b 1 1 α (w b) (zeroK M b F)‖) ≤
      800 * price H M N Q T := by
  have hρ := rho_nonneg H
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hp.fit.qp
  have hR : 0 < (R:ℝ) := by exact_mod_cast hp.fit.rp
  have hT := zero_le_one.trans ht.one
  have hL := Real.log_natCast_nonneg H
  refine (bounded (band_card hw) ?_ (fun _ hb => zero_row ht hr hp hw hb hF)).trans ?_
  · positivity
  unfold price
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ht.one (by decide : 2 ≤ 5)) (by positivity))
      (by positivity)) (by positivity))
  field_simp
  ring

end MR.Strip
end
