import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrStripZero
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrBadFiber

/-!
For the sharp sum, hold n fixed, then count the m in the thin strip.
Each surviving modulus b divides the signed shift in absolute value,
and the other short coordinate occupies a single class modulo b.
-/
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (Weight)
open scoped Classical
namespace MR
namespace Strip
open Sharp

variable {H M N Q R A K b m n : ℕ} {ε T : ℝ} {x : Shell} {B α : Weight} {F : Windows}
    {S : Finset ℕ} {w : Rows} {f : ℕ → ℕ → ℂ}

private def entry (H : ℕ) (x : Shell) (f : ℕ → ℕ → ℂ) (b m n v : ℕ) : ℝ :=
  if f n m ≠ 0 ∧ b ∣ shift x (m*n) ∧ b ∣ shift x (m*v) ∧ v ≡ n [MOD b] then
    U H x m n * U H x m v else 0

private theorem U_le (ht : Small H T) (hx : Site ε H x) (hr : Rect H M N x B α)
    (hm : m ∈ r5MS M) (hn : n ∈ r5BadNs N α) :
    U H x m n ≤ Real.log H * T^2 := by
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (ht.tau _ (shift_pos hr m hn) (shift_le hx ht.large hr hm hn)) 2)
    (Real.log_natCast_nonneg H)

private theorem count_v (ht : Small H T) (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hb : Q ≤ b)
    (hm : m ∈ r5MS M) (hn : n ∈ r5BadNs N α) :
    ∑ v ∈ r5BadNs N α, entry H x f b m n v ≤ 2*N/(Q:ℝ) * (Real.log H * T^2)^2 := by
  have hs : r5BadNs N α ⊆ Ioc N (2*N) := filter_subset _ _
  have hq := hp.scale.qsmall
  refine supported (fun v => v ≡ n [MOD b]) (near_card hs hp.fit.qp (by omega) hb n)
    (sq_nonneg _) ?_ ?_
  · intro v _ h
    simp only [entry,h,and_false,ite_false]
  · intro v hv _
    have hl := Real.log_natCast_nonneg H
    unfold entry
    split
    · rw [pow_two (Real.log H * T^2)]
      exact mul_le_mul (U_le ht hx hr hm hn) (U_le ht hx hr hm hv)
        (U_nonneg ..) (by positivity)
    · exact sq_nonneg _

private theorem count_b (ht : Small H T) (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w)
    (hm : m ∈ r5MS M) (hn : n ∈ r5BadNs N α) :
    ∑ b ∈ S, ∑ v ∈ r5BadNs N α, entry H x f b m n v ≤
      T * (2*N/(Q:ℝ) * (Real.log H * T^2)^2) := by
  have hs : S.filter (fun b => b ∣ shift x (m*n)) ⊆ (shift x (m*n)).divisors :=
    fun b hb => Nat.mem_divisors.mpr ⟨(mem_filter.mp hb).2,(shift_pos hr m hn).ne'⟩
  have hc := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)).trans
    (ht.tau _ (shift_pos hr m hn) (shift_le hx ht.large hr hm hn))
  refine supported _ hc (by positivity) ?_ ?_
  · intro b _ h
    exact sum_eq_zero fun _ _ => by simp only [entry,h,false_and,and_false,ite_false]
  · intro b hb _
    exact count_v ht hx hr hp (mem_Ico.mp (hw.band b hb)).1 hm hn

private theorem count_m (ht : Small H T) (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w)
    (hf : ∀ n ∈ Ioc N (2*N), ∀ m ∈ r5MS M, f n m ≠ 0 →
      |(m:ℝ)*n - x.a| ≤ 100 * rho H * H) (hn : n ∈ r5BadNs N α) :
    ∑ m ∈ r5MS M, ∑ b ∈ S, ∑ v ∈ r5BadNs N α, entry H x f b m n v ≤
      3000000000 * rho H * M * (T * (2*N/(Q:ℝ) * (Real.log H * T^2)^2)) := by
  have hn' := (mem_filter.mp hn).1
  have hT := zero_le_one.trans ht.one
  have hc := thin_card hx hr hn' ((r5MS M).filter fun m => f n m ≠ 0)
    (fun m hm => hf n hn' m (mem_filter.mp hm).1 (mem_filter.mp hm).2)
  refine supported _ hc (by positivity) ?_ ?_
  · intro m _ h
    have hz := not_not.mp h
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
      simp only [entry,hz,ne_eq,not_true_eq_false,false_and,ite_false]
  · intro m hm _
    exact count_b ht hx hr hp hw hm hn

private theorem reorder (S I J : Finset ℕ) (g : ℕ → ℕ → ℕ → ℝ) :
    (∑ b ∈ S, ∑ m ∈ I, ∑ n ∈ J, g b m n) =
    ∑ n ∈ J, ∑ m ∈ I, ∑ b ∈ S, g b m n := by
  rw [sum_comm]
  simp_rw [sum_comm (s:=S) (t:=J)]
  exact sum_comm

private theorem sharp_sum (ht : Small H T) (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w)
    (hF : Narrow H M N x F) :
    (∑ b ∈ S, ‖r5Pairs H N R b 1 1 α (w b) (sharpK x.J M b F)‖) ≤
      6000000000 * price H M N Q T := by
  let f (n m : ℕ) := F n ((m:ℝ)/M)
  let I := r5BadNs N α
  let g (b m n : ℕ) := ∑ v ∈ I, entry H x f b m n v
  have h₁ (b : ℕ) (hb : b ∈ S) :
      ‖r5Pairs H N R b 1 1 α (w b) (sharpK x.J M b F)‖ ≤
      ∑ m ∈ r5MS M, ∑ n ∈ I, g b m n := by
    exact fiber hx hr hp hw hb f (fun n hn m hm => ((hF n hn).2 m hm).1) r5IsGood
  have h₂ (n : ℕ) (hn : n ∈ I) :=
    count_m ht hx hr hp hw (f:=f) (fun i hi m hm => ((hF i hi).2 m hm).2) hn
  have hc : (I.card:ℝ) ≤ N :=
    (Nat.cast_le.mpr (card_le_card (show I ⊆ Ioc N (2*N) from filter_subset _ _))).trans_eq
      (short_card N)
  have hρ := rho_nonneg H
  have hT := zero_le_one.trans ht.one
  refine (sum_le_sum h₁).trans ?_
  rw [reorder S (r5MS M) I g]
  refine (bounded hc ?_ h₂).trans_eq ?_
  · positivity
  unfold price
  ring

end Strip

theorem stripBound (ε : ℝ) : StripBound ε := by
  intro p
  have hdy := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  filter_upwards [hdy.eventually (Strip.small_eventually p)]
    with k h H x hx M N B α hr Q R A K hp S w hw F hF
  obtain ⟨T,ht,hpay⟩ := h
  refine (Strip.win_le H M N R x α S w F).trans ?_
  refine (add_le_add (Strip.sharp_sum ht hx hr hp hw hF)
    (Strip.zero_sum ht hr hp hw hF)).trans ?_
  rw [← add_mul,show (6000000000:ℝ) + 800 = 6000000800 by norm_num]
  exact hpay M N Q hp.fit.qp

end MR
end
