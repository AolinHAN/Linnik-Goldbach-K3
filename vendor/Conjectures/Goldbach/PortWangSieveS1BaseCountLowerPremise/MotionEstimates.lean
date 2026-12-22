import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part017
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part008
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/MoveRows.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Row sums in one reduced residue

Adapted from logtrusoul, Dyadic2kLitHighModulusGhClosure Parts 011-012
(Apache-2.0). The restricted rows retain both the shift and the dyadic size.
-/

noncomputable section
namespace FIGold
open Finset Filter Goldbach.Dyadic2k.HighModulus

def moveOuter (H L M N Q D : ℕ) :=
  ((r4Aux H N).sigma (fun e => range e)) ×ˢ r4MS M ×ˢ qBand L Q ×ˢ dBand H L D

theorem move_outer_sub (H L M N Q D : ℕ) : moveOuter H L M N Q D ⊆ r4Outer H M N Q D :=
  product_subset_product (Subset.refl _) (product_subset_product (Subset.refl _)
    (product_subset_product (filter_subset _ _) (filter_subset _ _)))

def moveInner (H L N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (e u m q d : ℕ) : ℂ :=
  ∑ n ∈ Ioc N (2*N), ∑ r ∈ r4Rs H R,
    if n % e = u then
      if n.Coprime e ∧ (q*d*r).Coprime e then
        (A n:ℂ) * ell d r * ablDispersionRowDiscrepancy L (m*n) (q*d*r)
      else 0
    else 0

def moveInner5 (H L N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (e u m q d : ℕ) : ℂ :=
  ∑ n ∈ Ioc N (2*N), ∑ r ∈ r4Rs H R,
    if n % e = u then
      if n.Coprime e ∧ (q*d*r).Coprime e then
        (A n:ℂ) * ell d r * r5Kernel L (q*d) m n r
      else 0
    else 0

def moveRight (H L N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (w : R4Row) :=
  moveInner H L N R A ell w.1.1 w.1.2 w.2.1 w.2.2.1 w.2.2.2

def moveRight5 (H L N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (w : R4Row) :=
  moveInner5 H L N R A ell w.1.1 w.1.2 w.2.1 w.2.2.1 w.2.2.2

def moveVariance (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) : ℝ :=
  ∑ w ∈ moveOuter H L M N Q D, ‖moveRight H L N R A ell w‖^2

def moveVariance5 (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) : ℝ :=
  ∑ w ∈ moveOuter H L M N Q D, ‖moveRight5 H L N R A ell w‖^2

def moveAverage (H L M N Q D R : ℕ) (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ) : ℂ :=
  ((r4Aux H N).card:ℂ)⁻¹ * ∑ w ∈ moveOuter H L M N Q D,
    r4Left B γ w * moveRight H L N R A ell w

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/MoveExpansion.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Variance expansion for a moving reduced residue

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 011,
012, 017 and 018 (Apache-2.0), revision
ff8607e35d06ec684a7780f05b7d294d93a72f90.

The two row kernels use the same congruence, so their difference is
independent of the target. The condition on the right coefficient supplies
coprimality for the third factor whenever the summand is nonzero.
-/

noncomputable section
namespace FIGold
open Finset Filter Goldbach.Dyadic2k.HighModulus

theorem move_row_cancel (H L N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (w : R4Row) :
    moveRight H L N R A ell w - moveRight5 H L N R A ell w =
      r4Right H N R A ell w - r5Right H N R A ell w := by
  unfold moveRight moveRight5 r4Right r5Right moveInner moveInner5 r4Inner r5Inner
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun n _ => sum_congr rfl fun r _ => ?_
  split_ifs <;> try rfl
  have hx (x y d : ℕ) : (if x ≡ y [MOD d] then (1:ℂ) else 0) =
      (if x % d = y % d then 1 else 0) := by
    split_ifs <;> first | rfl | contradiction
  simp only [← mul_sub, r5Kernel, ablDispersionRowDiscrepancy, hx, sub_sub_sub_cancel_left]

theorem move_split (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    moveVariance H L M N Q D R A ell ≤
      2*moveVariance5 H L M N Q D R A ell + 2*r5VarianceError H M N Q D R A ell := by
  unfold moveVariance moveVariance5 r5VarianceError
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (move_outer_sub H L M N Q D) (fun i _ _ => sq_nonneg _))
    (by norm_num)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [← move_row_cancel]
  let x := moveRight H L N R A ell w
  let y := moveRight5 H L N R A ell w
  have h : ‖x‖ ≤ ‖y‖ + ‖x-y‖ := by
    calc
      _ = ‖y+(x-y)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  exact (pow_le_pow_left₀ (norm_nonneg x) h 2).trans (by nlinarith [sq_nonneg (‖y‖-‖x-y‖)])

def moveZeroMain (H L N Q D R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) : ℝ :=
  moveSum H L N Q D fun q d e =>
    (r4ZeroPair (q*d) e (Ioc N (2*N)) (r4ZeroU H R ell a q d e)).re / ((q:ℝ)*d)

def moveZeroSum (H L N Q D R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) : ℝ :=
  moveSum H L N Q D fun q d e =>
    hbClassVar (q*d*e) (Ioc N (2*N)) (r4ZeroU H R ell a q d e) / ((q:ℝ)*d)

theorem move_zero_main_le_move (H L N Q D R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) :
    moveZeroMain H L N Q D R ell a ≤ moveZeroSum H L N Q D R ell a := by
  unfold moveZeroMain moveZeroSum moveSum
  refine sum_le_sum fun q hq => sum_le_sum fun d hd => sum_le_sum fun e he => ?_
  have hq₀ := (mem_filter.mp (mem_filter.mp hq).1).2.1.pos
  have hd₀ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hd).1).1).2.1.pos
  obtain ⟨he,hc⟩ := mem_filter.mp he
  exact div_le_div_of_nonneg_right
    (r4_zero_pair_le (Nat.mul_pos hq₀ hd₀) (r4_aux_pos he) hc _ _) (by positivity)

theorem move_zero_sum_le (H L N Q D R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) :
    moveZeroSum H L N Q D R ell a ≤ r4ZeroSum H N Q D R ell a := by
  unfold moveZeroSum moveSum r4ZeroSum
  have hn (q d : ℕ) : 0 ≤
      ∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e),
        hbClassVar (q*d*e) (Ioc N (2*N)) (r4ZeroU H R ell a q d e) / ((q:ℝ)*d) :=
    sum_nonneg fun _ _ => div_nonneg (r4_hb_variance_nonneg _ _ _) (by positivity)
  have hq : qBand L Q ⊆ r4Band Q := filter_subset _ _
  have hd : dBand H L D ⊆ r4Ds H D := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hq (fun _ _ _ => sum_nonneg fun _ _ => hn _ _))
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => hn _ _)

theorem move_zero_main_le (H L N Q D R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) :
    moveZeroMain H L N Q D R ell a ≤ r4ZeroSum H N Q D R ell a :=
  (move_zero_main_le_move H L N Q D R ell a).trans (move_zero_sum_le H L N Q D R ell a)

def moveSmoothBlock (H L M N R q d e : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  ∑ m ∈ r5MS M, r5Weight M m * ∑ u ∈ range e, ‖moveInner5 H L N R A ell e u m q d‖^2

def moveSmooth (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSum H L N Q D (fun q d e => moveSmoothBlock H L M N R q d e A ell)

theorem move_smooth (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    moveVariance5 H L M N Q D R A ell ≤ moveSmooth H L M N Q D R A ell := by
  simp only [moveVariance5,moveOuter,sum_product,sum_sigma,moveRight5,moveSmooth,moveSum,sum_filter]
  simp_rw [sum_comm (s := r4MS M) (t := qBand L Q),sum_comm (s := r4MS M) (t := dBand H L D),
    sum_comm (s := range _) (t := qBand L Q),sum_comm (s := range _) (t := dBand H L D)]
  rw [sum_comm (s := r4Aux H N)]
  refine sum_le_sum fun q _ => ?_
  rw [sum_comm (s := r4Aux H N)]
  refine sum_le_sum fun d _ => sum_le_sum fun e _ => ?_
  split
  · rw [sum_comm]
    have hs : r4MS M ⊆ r5MS M := fun m hm => by
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hm).1
      exact mem_Ioc.mpr ⟨by omega,by omega⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f := fun m => r5Weight M m *
      ∑ u ∈ range e, ‖moveInner5 H L N R A ell e u m q d‖^2)
      (fun m _ _ => mul_nonneg (r5_weight_nonneg M m) (sum_nonneg fun _ _ => sq_nonneg _)))
    exact le_of_eq (sum_congr rfl fun m hm => by rw [r5_weight_one hm,one_mul])
  · rename_i hn
    have h (r : ℕ) : ¬(q*d*r).Coprime e := fun hc => hn (Nat.coprime_mul_iff_left.mp hc).1
    simp [moveInner5,h]

def moveRemainder (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSmooth H L M N Q D R A ell -
    r5Integral * M * moveZeroMain H L N Q D R ell (fun n => (A n:ℂ))

theorem move_inner_coords (H L N R q d m e u : ℕ)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (hl : Nat.Coprime L (q*d)) (hright : RightUnits L ell) :
    moveInner5 H L N R A ell e u m q d =
      ∑ x ∈ r4ZeroCoords H N R q d e,
        if x.1 % e=u then r4ZeroTerm ell (fun n => (A n:ℂ)) d x *
          (r5S L (q*d) m x - r5P (q*d) m) else 0 := by
  unfold moveInner5 r4ZeroCoords
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun n _ => sum_congr rfl fun r hr => ?_
  by_cases h : ell d r = 0
  · simp [r4ZeroTerm, h]
  have hh : Nat.Coprime L (q*d*r) := Nat.coprime_mul_iff_right.mpr ⟨hl, hright d r h⟩
  simp only [r5_single (r4_zero_r_range hr).1 hh,r4ZeroTerm]
  split_ifs <;> first | rfl | tauto

theorem move_gram (H L M N R q d e : ℕ) (he : 0 < e)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (hl : Nat.Coprime L (q*d)) (hright : RightUnits L ell) :
    (moveSmoothBlock H L M N R q d e A ell:ℂ) =
    r5Pairs H N R q d e A ell (r5Gram L M (q*d)) := by
  unfold moveSmoothBlock
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,move_inner_coords H L N R q d _ e _ A ell hl hright]
  unfold r5Pairs r5Gram
  simp_rw [r5_range_square (r4ZeroCoords H N R q d e) e he (fun x => x.1)]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : x.1 % e=y.1 % e
  · simp only [h,ite_true,star_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  · simp [h]

theorem move_expand_block (H L M N R q d e : ℕ) (hq : Odd q) (hd : Odd d) (he : 0 < e)
    (hc : (q*d).Coprime e) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (hl : Nat.Coprime L (q*d)) (hright : RightUnits L ell) :
    let F := r5Pairs H N R q d e A ell
    moveSmoothBlock H L M N R q d e A ell - r5Integral * M *
      ((r4ZeroPair (q*d) e (Ioc N (2*N)) (r4ZeroU H R ell (fun n => (A n:ℂ)) q d e)).re /
        ((q:ℝ)*d)) =
    (F (r5GoodJJ L M (q*d))).re + (F (r5BadJJ L M (q*d))).re +
      2 * (F (fun x _ => r5Mixed L M (q*d) x)).re +
      (F (fun _ _ => (r5PPerr M (q*d):ℂ))).re := by
  let F := r5Pairs H N R q d e A ell
  let G := r5Mixed L M (q*d)
  have hEq : F (r5Gram L M (q*d)) - F (r5Mean M (q*d)) =
      F (r5GoodJJ L M (q*d)) + F (r5BadJJ L M (q*d)) +
      F (fun x _ => G x) + star (F (fun x _ => G x)) +
      F (fun _ _ => (r5PPerr M (q*d):ℂ)) := by
    dsimp only [F,G]
    rw [r5_pairs_sub,← r5_pairs_adj]
    simp only [r5_identity (Nat.mul_pos hq.pos hd.pos),r5_pairs_add]
  unfold F at hEq
  rw [← move_gram H L M N R q d e he A ell hl hright,← r5_mean H M N R q d e hc] at hEq
  have ha := congrArg Complex.re hEq
  rw [← Complex.ofReal_natCast M,← Complex.ofReal_natCast q,← Complex.ofReal_natCast d,
    ← Complex.ofReal_mul,← Complex.ofReal_mul] at ha
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.add_re,Complex.star_def,
    Complex.conj_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.div_ofReal_re] at ha
  dsimp only [G] at ha
  dsimp only [F,G]
  linarith only [ha]

theorem move_expansion (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (hright : RightUnits L ell) :
    moveRemainder H L M N Q D R A ell =
      goodCost H L M N Q D R A ell + badCost H L M N Q D R A ell +
      2 * mixedCost H L M N Q D R A ell + ppCost H L M N Q D R A ell := by
  simp only [moveRemainder,moveSmooth,goodCost,badCost,mixedCost,ppCost,
    moveZeroMain,moveSum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun q hq => sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
  exact move_expand_block H L M N R q d e (mem_filter.mp (mem_filter.mp hq).1).2.1
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hd).1).1).2.1 (r4_aux_pos (mem_filter.mp he).1)
    (mem_filter.mp he).2 A ell
    (Nat.coprime_mul_iff_right.mpr ⟨(mem_filter.mp hq).2, (mem_filter.mp hd).2⟩) hright

theorem move_bound_of_four (hj : MoveBound goodCost) (hb : MoveBound badCost)
    (hm : MoveBound mixedCost) (hp : MoveBound ppCost) : MoveBound moveRemainder := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hj J P (a+1),hb J P (a+1),hm J P (a+1),hp J P (a+1),
    hlog.eventually_ge_atTop 5] with k h₁ h₂ h₃ h₄ hl
  dsimp only
  intro L hL hH hLH M N B A hw hA Q D R hs hr ell he hright
  have hl' : 5 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  have ht' := r5_pay M N Q D a hl' (by linarith)
  rw [move_expansion _ _ _ _ _ _ _ _ _ hright]
  linarith only [h₁ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright,
    h₂ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright,
    h₃ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright,
    h₄ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright, ht']

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/MoveZero.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Short sequence variance with a moving coprimality condition

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 011–012,
in particular r4_short_sw and r4_short_bdh (Apache-2.0). The twist
estimate with auxiliary parameter up to H cubed absorbs the extra
factor L. Combining the two masks preserves the original energy bound.
-/

noncomputable section
namespace FIGold
open Finset Filter Goldbach.Dyadic2k.HighModulus

def shortBudget (J a : ℕ) : R4Condition := fun H N A =>
  ∀ L : ℕ, 0 < L → L ≤ H →
    R4BDHAt H N 8 (2 * J + 2) (r4ZeroBudget J a) (1 / 1000000)
      (fun n => (trim L A n : ℂ))

private theorem trim_mask (L : ℕ) (A : ℕ → ℝ) :
    (fun n => (trim L A n : ℂ)) = hbMasked L (fun n => (A n : ℂ)) := by
  funext n
  simp only [trim, hbMasked, Nat.coprime_comm (m := L)]
  split <;> simp

private theorem mask_pair (r L : ℕ) (a : ℕ → ℂ) :
    hbMasked r (hbMasked L a) = hbMasked (r * L) a := by
  funext n
  simp only [hbMasked, Nat.coprime_mul_iff_right]
  split_ifs <;> simp_all

private theorem short_mask {H N u J L : ℕ} {a : ℕ → ℂ}
    (ha : R4ShortAt H N u 3 J a) (hL : 0 < L) (hLH : L ≤ H) :
    R4ShortAt H N u 2 J (hbMasked L a) := by
  intro q _ χ hχ hq b A X hb hb'
  rw [hb_mask_twist]
  refine ha q χ hχ hq (b * L) A X (Nat.mul_pos hb hL) ?_
  rw [Nat.cast_mul, show 3 = 2 + 1 by decide, pow_succ]
  exact mul_le_mul hb' (Nat.cast_le.mpr hLH) (by positivity) (by positivity)

private theorem short_bdh (h : DirichletGRH) (K B A : ℕ) (hK : 0 < K)
    {η : ℝ} (hη : 0 < η) :
    R4Available (fun H N a => ∀ L : ℕ, 0 < L → L ≤ H →
      R4BDHAt H N K B A η (fun n => (trim L a n : ℂ))) := by
  let T := r4BdhCut B A
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [r4_short_sw.{0} h T 3 T, hlog.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop (3 * (K : ℝ)),
    hlog.eventually_ge_atTop (2 * ((K : ℝ)^2 + 4 * (1 + (2 * Real.pi)^2))),
    ht.eventually ((tendsto_rpow_atTop hη).eventually_ge_atTop (K : ℝ)),
    ht.eventually (abl_eventually_logPower_mul_le_rpow T (C := 1) (by norm_num) hη)]
    with H hsw hl hk hc hk' ht'
  intro d P p t j hg g hf L hL hLH
  have hn : 4 ≤ r3N H P p t := hg.box.short.size
  have hh := hg.ranges.2
  have hkind : ∀ i ∈ t, R4Kind (g i) := fun i _ => hf i
  have hw := short_mask (hsw (Fin d) P univ t p j hg g hkind) hL hLH
  rw [trim_mask]
  refine hw.bdh (by omega) (by omega) hK ?_ hl hk hc hk' (by simpa only [one_mul] using ht')
  intro r
  rw [mask_pair]
  exact hg.short_energy hl hkind (r * L)

theorem short_available (h : DirichletGRH) (J a : ℕ) : R4Available (shortBudget J a) :=
  short_bdh h 8 (2 * J + 2) (r4ZeroBudget J a) (by decide)
    (by norm_num : (0 : ℝ) < 1 / 1000000)

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/MoveReplace.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Replacing the rectangular sum by an average over auxiliary primes

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Part011
at ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
The detected residue and physical support use L. The allowed moduli
and auxiliary prime sizes are controlled by H.
-/

noncomputable section
namespace FIGold
open Finset Filter Goldbach.Dyadic2k.HighModulus

private def moveModuli (H L Q D R : ℕ) :=
  qBand L Q ×ˢ dBand H L D ×ˢ r4Rs H R

private theorem moveModuli_sub (H L Q D R : ℕ) :
    moveModuli H L Q D R ⊆ r4Moduli H Q D R :=
  product_subset_product (filter_subset _ _) (product_subset_product
    (filter_subset _ _) (Subset.refl _))

private theorem support_sum {L M N : ℕ} {B A : ℕ → ℝ}
    (hp : Inside L B A) (γ ell : ℕ → ℕ → ℂ)
    (T : ℕ × ℕ → Finset (ℕ × ℕ × ℕ)) :
    (∑ p ∈ r4MN M N, ∑ t ∈ T p, r4Entry L B A γ ell p t) =
      ∑ p ∈ r4Support L M N, ∑ t ∈ T p, r4Entry L B A γ ell p t := by
  symm
  refine sum_subset (filter_subset _ _) fun p hm hn => sum_eq_zero fun t _ => ?_
  by_cases ha : A p.2 = 0
  · simp [r4Entry,r4Weight,ha]
  have hb : B p.1 = 0 := by
    by_contra hne
    exact hn (mem_filter.mpr ⟨hm,hp _ _ ha hne⟩)
  simp [r4Entry,r4Weight,hb]

private theorem move_form_rows {H L M N : ℕ} {B A : ℕ → ℝ} (hp : Inside L B A)
    (Q D R : ℕ) (γ ell : ℕ → ℕ → ℂ) :
    moveForm H L Q D R γ ell (r4Rect L M N B A) =
      ∑ p ∈ r4Support L M N, ∑ t ∈ moveModuli H L Q D R, r4Entry L B A γ ell p t := by
  rw [← support_sum hp γ ell (fun _ => moveModuli H L Q D R), sum_comm]
  simp only [moveForm,r4Rect,moveModuli,r4MN,sum_product,Complex.ofReal_sum,
    Complex.ofReal_mul,mul_sum,r3_hbKernel_cast,r4Entry,r4Weight,ablTripleModulus,
    mul_assoc]

private theorem move_reorder (H L M N Q D R : ℕ) (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ) :
    moveAverage H L M N Q D R B A γ ell =
      ((r4Aux H N).card:ℂ)⁻¹ * ∑ e ∈ r4Aux H N, ∑ p ∈ r4MN M N,
        ∑ t ∈ (moveModuli H L Q D R).filter
          (fun t => p.2.Coprime e ∧ (ablTripleModulus t).Coprime e),
          r4Entry L B A γ ell p t := by
  symm
  unfold moveAverage moveOuter
  rw [sum_product,sum_sigma]
  congr 1
  refine sum_congr rfl fun e he => ?_
  have he₀ := r4_aux_pos he
  simp only [r4Left,moveRight,moveInner,r4MN,moveModuli,r4MS,sum_filter,sum_product,mul_sum]
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun m _ => ?_
  by_cases hom : Odd m
  case neg => simp [hom]
  simp only [ite_eq_left hom]
  rw [sum_comm (s := Ioc N (2*N))]
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm (s := Ioc N (2*N))]
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun r _ => ?_
  simp only [r4Entry,r4Weight,ablTripleModulus,mul_ite,mul_zero,sum_ite_eq,
    mem_range,Nat.mod_lt n he₀,ite_true,Complex.ofReal_mul]
  split <;> ring

private theorem move_average_eq {H L M N : ℕ} {B A : ℕ → ℝ} (hp : Inside L B A)
    (Q D R : ℕ) (γ ell : ℕ → ℕ → ℂ) :
    moveAverage H L M N Q D R B A γ ell =
      ((r4Aux H N).card:ℂ)⁻¹ * ∑ e ∈ r4Aux H N, ∑ p ∈ r4Support L M N,
        ∑ t ∈ (moveModuli H L Q D R).filter
          (fun t => p.2.Coprime e ∧ (ablTripleModulus t).Coprime e),
          r4Entry L B A γ ell p t := by
  rw [move_reorder]
  congr 1
  exact sum_congr rfl fun e _ => support_sum hp γ ell
    (fun p => (moveModuli H L Q D R).filter
      (fun t => p.2.Coprime e ∧ (ablTripleModulus t).Coprime e))

theorem move_replacement (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
    ∀ P M N Q D R : ℕ, ∀ (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → Inside L B A → R4Scale H (r4X H N) Q D R →
      R4Gamma J Q D H γ → R4Lambda J D R H ell →
      ‖moveAverage H L M N Q D R B A γ ell - moveForm H L Q D R γ ell (r4Rect L M N B A)‖ ≤
        ((H:ℝ)/(Real.log H)^a)/2 := by
  classical
  have h := r4_average (δ := 4/1000000) (B := 1) (C := 1) (ε := 1/2)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (J+J+J) 11 11 a
  filter_upwards [r4_moduli_mem,tendsto_natCast_atTop_atTop.eventually h,eventually_gt_atTop 0]
    with H hm ha hh L _ _ hL P M N Q D R B A γ ell hp hi hs hg he
  rw [move_form_rows hi,move_average_eq hi]
  have hl := Real.log_natCast_nonneg H
  by_cases hu : Real.log N / Real.log H < 4399/10000
  · simp [r4Aux,hu]
    positivity
  · have hT := hm _ Q D R hs
    have hsub := moveModuli_sub H L Q D R
    have hML : r4Support L M N ⊆ r4Support H M N := by
      intro p hp'
      obtain ⟨hmem, hlt⟩ := mem_filter.mp hp'
      exact mem_filter.mpr ⟨hmem, hlt.trans_le hL⟩
    have hrow (p : ℕ × ℕ) (hp' : p ∈ r4Support L M N) :
        p.1 * p.2 ∈ (Ioc 0 H).erase L :=
      mem_erase.mpr ⟨(mem_filter.mp hp').2.ne, (mem_erase.mp (r4_support_mem (hML hp'))).2⟩
    have he' := ha L H (r4E H) hh hL (by rw [one_mul]) (Nat.le_ceil _)
      (r4Support L M N) (fun _ => moveModuli H L Q D R)
      hrow (fun _ _ _ h => hT _ (hsub h)) (r4Weight B A γ ell)
      (fun _ h₁ t h₂ => r4_weight_bound hp hg he (hML h₁) (hsub h₂) (hT t (hsub h₂)))
    rw [r4Aux,ite_eq_right hu]
    rw [show (H:ℝ)/(Real.log H)^a/2 = (1/2:ℝ)*H/(Real.log H)^a by ring]
    exact he'

theorem move_cauchy (H L M N Q D R : ℕ) (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ) :
    ‖moveAverage H L M N Q D R B A γ ell‖^2 ≤
      r4OuterCost H M N Q D B γ * moveVariance H L M N Q D R A ell := by
  rw [moveAverage,norm_mul,norm_inv,Complex.norm_natCast,mul_pow,r4OuterCost,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq _ (fun w => ‖r4Left B γ w‖)
    (fun w => ‖moveRight H L N R A ell w‖)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (move_outer_sub H L M N Q D) (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _)

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/MoveRare.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Large common prime factors of a moving shift

The roughness threshold and its prime factor estimate are from logtrusoul's
Dyadic2kLitHighModulusGhClosure, Parts 006 and 008 (Apache-2.0,
ff8607e35d06ec684a7780f05b7d294d93a72f90).
-/

noncomputable section
namespace FIGold
open Finset Filter Goldbach.Dyadic2k.HighModulus

open scoped Classical in
def moveRare (H L N : ℕ) : Finset ℕ :=
  (Ioc 0 N).filter (fun t => ∃ p : ℕ, p.Prime ∧ p ∣ L ∧ ablRoughCutoff H < p ∧ p ∣ t)

/-- Count multiples of each large prime divisor of L. The estimate is
uniform in the length N of the interval. -/
theorem moveRare_card (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ L N : ℕ, 0 < L → L ≤ H →
      ((moveRare H L N).card : ℝ) ≤ (N : ℝ) / (Real.log H)^A := by
  classical
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (abl_eventually_roughPrime_omega_budget 1 A)] with H h L N hL hLH
  let z := ablRoughPrimeBound H
  let P := L.primeFactors.filter (z < ·)
  let V (p : ℕ) := (Ioc 0 N).filter (p ∣ ·)
  have hz : 0 < z := h.1
  have hbound : (L.primeFactors.card : ℝ) / z ≤ ((Real.log H)^A)⁻¹ :=
    h.2 L hL (by rw [pow_one]; exact_mod_cast hLH)
  have hsub : moveRare H L N ⊆ P.biUnion V := by
    intro t ht
    obtain ⟨ht', p, hp, hpL, hlarge, hpt⟩ := mem_filter.mp ht
    have hz' : z < p := (Nat.floor_lt (Real.exp_pos _).le).mpr hlarge
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hpL, hL.ne'⟩, hz'⟩, mem_filter.mpr ⟨ht', hpt⟩⟩
  have hcard : (moveRare H L N).card ≤ L.primeFactors.card * (N / z) := by
    calc
      _ ≤ ∑ p ∈ P, (V p).card := (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _p ∈ P, N / z := by
        refine sum_le_sum fun p hp => ?_
        unfold V
        rw [Nat.Ioc_filter_dvd_card_eq_div]
        exact Nat.div_le_div_left (mem_filter.mp hp).2.le hz
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_filter_le _ _)
  have hdiv : ((N / z : ℕ) : ℝ) ≤ (N : ℝ) / z := by
    rw [le_div_iff₀ (by exact_mod_cast hz)]
    exact_mod_cast Nat.div_mul_le_self N z
  calc
    _ ≤ (L.primeFactors.card : ℝ) * ((N / z : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ (L.primeFactors.card : ℝ) * ((N : ℝ) / z) :=
      mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
    _ = (N : ℝ) * ((L.primeFactors.card : ℝ) / z) := by ring
    _ ≤ _ := by
      rw [div_eq_mul_inv (N : ℝ)]
      exact mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/MoveTrim.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Removing short variables that share a prime with the target

The product of the two variables then has a large common prime with
the target. We use the second moment bound for a restricted product set
from logtrusoul's Dyadic2kLitHighModulusGhClosure, Part010, together with
the row expansion and coefficient bound from Part011 (Apache-2.0).
-/

noncomputable section
namespace FIGold
open Finset Filter Goldbach.Dyadic2k.HighModulus

private theorem trim_source {L n : ℕ} {A : ℕ → ℝ} (h : trim L A n ≠ 0) :
    A n ≠ 0 := by
  intro ha
  exact h (by simp [trim, ha])

theorem trim_units (L : ℕ) (A : ℕ → ℝ) : ShortUnits L (trim L A) := by
  intro n hn
  by_contra h
  exact hn (by simp [trim, h])

theorem trim_inside {L : ℕ} {B A : ℕ → ℝ} (h : Inside L B A) :
    Inside L B (trim L A) :=
  fun n m hn hm => h n m (trim_source hn) hm

theorem trim_physical {H P M N : ℕ} {B A : ℕ → ℝ}
    (h : R4Physical H P M N B A) (L : ℕ) : R4Physical H P M N B (trim L A) := by
  refine ⟨h.short, h.order, h.lower, h.upper, h.exponent, h.half, h.left,
    fun n hn => h.right n (trim_source hn),
    fun n m hn => h.inside n m (trim_source hn),
    fun n hn => h.rough n (trim_source hn), h.longWeight, ?_⟩
  intro n
  unfold trim
  split
  · exact h.shortWeight n
  · rw [abs_zero]
    positivity

private def trimModuli (H L Q D R : ℕ) :=
  qBand L Q ×ˢ dBand H L D ×ˢ r4Rs H R

private theorem trimModuli_sub (H L Q D R : ℕ) :
    trimModuli H L Q D R ⊆ r4Moduli H Q D R :=
  product_subset_product (filter_subset _ _)
    (product_subset_product (filter_subset _ _) (Subset.refl _))

private def trimPairs (L M N : ℕ) (A : ℕ → ℝ) :=
  (r4Support L M N).filter (fun p => ¬L.Coprime p.2 ∧ A p.2 ≠ 0)

private theorem trim_rows (H L M N Q D R : ℕ) (B A : ℕ → ℝ)
    (γ ell : ℕ → ℕ → ℂ) :
    moveForm H L Q D R γ ell (r4Rect L M N B A) =
      ∑ p ∈ r4MN M N, ∑ t ∈ trimModuli H L Q D R, r4Entry L B A γ ell p t := by
  rw [sum_comm]
  simp only [moveForm, r4Rect, trimModuli, r4MN, sum_product, Complex.ofReal_sum,
    Complex.ofReal_mul, mul_sum, r3_hbKernel_cast, r4Entry, r4Weight, ablTripleModulus,
    mul_assoc]

private theorem trim_diff (H L M N Q D R : ℕ) (B A : ℕ → ℝ) (hi : Inside L B A)
    (γ ell : ℕ → ℕ → ℂ) :
    moveForm H L Q D R γ ell (r4Rect L M N B A) -
      moveForm H L Q D R γ ell (r4Rect L M N B (trim L A)) =
      ∑ p ∈ trimPairs L M N A, ∑ t ∈ trimModuli H L Q D R, r4Entry L B A γ ell p t := by
  rw [trim_rows, trim_rows, ← sum_sub_distrib, trimPairs, r4Support, filter_filter, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hc : L.Coprime p.2
  · have ht : trim L A p.2 = A p.2 := ite_eq_left hc
    simp [r4Entry, r4Weight, ht, hc]
  by_cases ha : A p.2 = 0
  · simp [r4Entry, r4Weight, trim, ha]
  by_cases hb : B p.1 = 0
  · simp [r4Entry, r4Weight, hb]
  have hin := hi p.2 p.1 ha hb
  simp [r4Entry, r4Weight, trim, hc, ha, hin]

private theorem trim_pair_support {H L M N : ℕ} {A : ℕ → ℝ} (hLH : L ≤ H)
    {p : ℕ × ℕ} (hp : p ∈ trimPairs L M N A) : p ∈ r4Support H M N := by
  obtain ⟨hm, hl⟩ := mem_filter.mp (mem_filter.mp hp).1
  exact mem_filter.mpr ⟨hm, hl.trans_le hLH⟩

private theorem trim_pair_mem {H P L M N : ℕ} {B A : ℕ → ℝ} (h : R4Physical H P M N B A)
    (hLH : L ≤ H) {p : ℕ × ℕ} (hp : p ∈ trimPairs L M N A) :
    p.1 * p.2 ∈ (moveRare H L H).erase L := by
  classical
  have hm := (mem_erase.mp (r4_support_mem (trim_pair_support hLH hp))).2
  obtain ⟨hs, hnc, ha⟩ := mem_filter.mp hp
  obtain ⟨q, hq, hqL, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hl := (mem_filter.mp hs).2
  refine mem_erase.mpr ⟨hl.ne, mem_filter.mpr ⟨hm, q, hq, hqL, ?_, hqn.trans (dvd_mul_left _ _)⟩⟩
  exact lt_of_not_ge fun hle => h.rough p.2 ha q (Nat.mem_primesLE.mpr ⟨Nat.le_floor hle, hq⟩) hqn

private theorem trim_log_loss {X L Y Z : ℝ} {W a : ℕ} (hX : 0 ≤ X) (hL : 8 ≤ L)
    (hY : 0 ≤ Y) (hy : Y ≤ X / L ^ (1 + 11 * 2 + 2 * W + a * 2))
    (hz : Z ^ 2 ≤ 8 * (1 * L ^ 11) ^ 2 * Y * X * (1 + L) ^ W) :
    Z ≤ X / L ^ a := by
  have hL0 : 0 < L := by linarith
  have hLL : 1 + L ≤ L ^ 2 := by nlinarith
  have hs : Z ^ 2 ≤ (X / L ^ a) ^ 2 := by
    refine hz.trans ?_
    calc
      _ ≤ L * (1 * L ^ 11) ^ 2 * (X / L ^ (1 + 11 * 2 + 2 * W + a * 2)) * X * (L ^ 2) ^ W := by
        gcongr
      _ = _ := by
        rw [pow_add, pow_add L (1 + 11 * 2), pow_add L 1, pow_one,
          pow_mul L 11, pow_mul L 2, pow_mul L a]
        field_simp
  exact le_of_sq_le_sq hs (by positivity)

private def trimLoss (J : ℕ) : ℕ :=
  (2 ^ (4 * (11 + 1)) - 1) + (2 ^ (4 * (J + J + J + 3)) - 1) +
    2 * (2 * 2 ^ (J + J + J + 2))

theorem trim_error (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2 ^ k
      ∀ L : ℕ, Even L → H ≤ 2 * L → L ≤ H →
      ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → Inside L B A →
      ∀ Q D R : ℕ, R4Scale H (r4X H N) Q D R →
      ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D H γ → R4Lambda J D R H ell → RightUnits L ell →
      ‖moveForm H L Q D R γ ell (r4Rect L M N B A) -
        moveForm H L Q D R γ ell (r4Rect L M N B (trim L A))‖ ≤ (H : ℝ) / (Real.log H) ^ a := by
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ht)
  filter_upwards [ht.eventually r4_moduli_mem, hlog.eventually_ge_atTop 8,
    ht.eventually (moveRare_card (1 + 11 * 2 + 2 * trimLoss J + a * 2))]
    with k hmod hlog hrare
  classical
  intro H L _ hH hLH M N B A hp hi Q D R hs γ ell hγ he _
  have hH0 : 0 < H := by unfold H; positivity
  have hL0 : 0 < L := by change H ≤ 2 * L at hH; omega
  let I := (moveRare H L H).erase L
  have hI : I ⊆ (Ioc 0 H).erase L :=
    erase_subset_erase _ (filter_subset _ _)
  have hiCard : (I.card : ℝ) ≤ (H : ℝ) / (Real.log H) ^ (1 + 11 * 2 + 2 * trimLoss J + a * 2) :=
    (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans (hrare L H hL0 hLH)
  have hT (t) (ht : t ∈ trimModuli H L Q D R) : ablTripleModulus t ∈ Ioc 0 H :=
    hmod _ _ _ _ hs t (trimModuli_sub _ _ _ _ _ ht)
  have hbound := abl_dispersion_absolute_mass_sq_le_of_product_set hLH hH0 I hI
    (trimPairs L M N A) (fun _ => trimModuli H L Q D R)
    (fun _ hm => trim_pair_mem hp hLH hm) (fun _ _ => hT) (r4Weight B A γ ell)
    (by positivity : 0 ≤ 1 * (Real.log H) ^ 11)
    (fun _ hm t hn => r4_weight_bound hp hγ he (trim_pair_support hLH hm)
      (trimModuli_sub _ _ _ _ _ hn) (hT t hn))
  rw [trim_diff _ _ _ _ _ _ _ _ _ hi]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun p _ => norm_sum_le _ _)).trans ?_)
  exact trim_log_loss (W := trimLoss J) (Nat.cast_nonneg H) hlog (Nat.cast_nonneg I.card) hiCard hbound

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/MoveBad.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 018–019,
ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
-/
noncomputable section
namespace FIGold
namespace Bad
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical

/- The scale H and the residue L vary independently. The support conditions on
the two weights guarantee the cancellation of common factors with L. -/

def badSCost (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSum H L N Q D (fun q d e => ‖r5Pairs H N R q d e A ell (r5BadS L M (q*d))‖)

def badJoint (H L N R q d e m : ℕ) (A : ℕ → ℝ) :=
  (r5BadCoords H N R q d e A).filter (fun x => m*x.1 ≡ L [MOD q*d*x.2])

def badRs (H L N R q d e m : ℕ) (A : ℕ → ℝ) (n : ℕ) :=
  (r4Rs H R).filter fun r => (n,r) ∈ badJoint H L N R q d e m A

def badSRel (H L m l e : ℕ) (n v : ℕ) : Prop :=
  n.Coprime (l*e) ∧ v.Coprime (l*e) ∧ v ≡ n [MOD l*e] ∧
    (¬v.Coprime n ∨ ∃ p, p ∈ (ablShiftedDivisorArgument L (m*n)).primeFactors ∧
      p ∈ (ablShiftedDivisorArgument L (m*v)).primeFactors ∧
      ablRoughPrimeBound H < p ∧ v ≡ n [MOD l*e*p])

theorem bad_s_symm (H L m l e n v : ℕ) : badSRel H L m l e n v ↔ badSRel H L m l e v n := by
  simp only [badSRel,Nat.ModEq.comm (a := v) (b := n), Nat.coprime_comm (n := v) (m := n)]
  aesop

variable {H L k D N R q d e m n v r s M P J : ℕ} {A B : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}

theorem bad_shift_pos (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A)
    (m : ℕ) (hn : n ∈ r5BadNs N A) : 0 < ablShiftedDivisorArgument L (m*n) := by
  have h₁ := (mem_Ioc.mp (mem_filter.mp hn).1).1
  have h₂ := hp.short
  have hne : m*n ≠ L := by
    intro he
    have hdn : n ∣ L := ⟨m, he.symm.trans (Nat.mul_comm _ _)⟩
    have hcop := hA n (mem_filter.mp hn).2
    have hnd : n ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdn (dvd_refl n)
    have := Nat.eq_one_of_dvd_one hnd
    omega
  unfold ablShiftedDivisorArgument
  omega

theorem bad_joint_mem {x : ℕ × ℕ} (hx : x ∈ badJoint H L N R q d e m A) :
    x.1 ∈ r5BadNDiv L N (q*d) m A ∧ x.2 ∈ r4Rs H R ∧
    x.1.Coprime (q*d*e) ∧ x.2.Coprime e ∧ m*x.1 ≡ L [MOD q*d*x.2] := by
  obtain ⟨hx,hm⟩ := mem_filter.mp hx
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  obtain ⟨hx,he,hr,hc⟩ := mem_filter.mp hx
  obtain ⟨hn,hx⟩ := mem_product.mp hx
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hn,ha⟩,(dvd_mul_right _ _).trans (r5_shift_dvd hm)⟩,
    hx,Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_mul_iff_right.mp hc).1,he⟩,
    (Nat.coprime_mul_iff_left.mp hr).2,hm⟩

theorem bad_joint_reindex (H L N R q d e m : ℕ) (A : ℕ → ℝ) (F : ℕ × ℕ → ℂ) :
    (∑ x ∈ badJoint H L N R q d e m A, F x) =
    ∑ n ∈ r5BadNDiv L N (q*d) m A, ∑ r ∈ badRs H L N R q d e m A n, F (n,r) := by
  let U := r5BadNDiv L N (q*d) m A ×ˢ r4Rs H R
  let V := badJoint H L N R q d e m A
  have hu : V ⊆ U := fun x hx => mem_product.mpr
    ⟨(bad_joint_mem hx).1,(bad_joint_mem hx).2.1⟩
  have he : V = U.filter (fun x => x ∈ V) := by
    ext x
    exact ⟨fun h => mem_filter.mpr ⟨hu h,h⟩,fun h => (mem_filter.mp h).2⟩
  change (∑ x ∈ V, F x) = _
  rw [he,sum_filter]
  simp only [U,V,badRs,sum_filter,sum_product]

theorem bad_r_mass (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A)
    (hℓ : R4Lambda J D R (2^k) ell) (hd : d ∈ r4Ds (2^k) D)
    (hn : n ∈ r5BadNDiv L N (q*d) m A) (e : ℕ) :
    (∑ r ∈ badRs (2^k) L N R q d e m A n, ‖(A n:ℂ)*ell d r‖) ≤ r5BadU L J m A n := by
  let t := ablShiftedDivisorArgument L (m*n)
  have ht : t ≠ 0 := (bad_shift_pos hp hA m (mem_filter.mp hn).1).ne'
  have hd' : d ∣ t := (dvd_mul_left _ _).trans (mem_filter.mp hn).2
  have hh {u : ℕ} (hu : u ∣ t) : (u.divisors.card:ℝ)^J ≤ (t.divisors.card:ℝ)^J :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd ht hu)) _
  have hs : badRs (2^k) L N R q d e m A n ⊆ t.divisors := by
    intro r hr
    have hj := (bad_joint_mem (mem_filter.mp hr).2).2.2.2.2
    exact Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans (r5_shift_dvd hj),ht⟩
  refine le_trans (b := ∑ _ ∈ badRs (2^k) L N R q d e m A n, |A n| *
      ((t.divisors.card:ℝ)^J * (t.divisors.card:ℝ)^J)) ?_ ?_
  · refine sum_le_sum fun r hr => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hℓ d hd r (mem_filter.mp hr).1).trans
      (mul_le_mul (hh hd') (hh (Nat.dvd_of_mem_divisors (hs hr))) (by positivity)
        (by positivity))) (abs_nonneg _)
  · rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)).trans_eq ?_
    change _ = |A n| * (t.divisors.card:ℝ)^(2*J+1)
    rw [pow_succ _ (2*J),Nat.mul_comm 2 J,pow_mul]
    ring

variable {Q a l : ℕ}

theorem bad_s_rel (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hqd : L.Coprime (q*d)) (hrL : L.Coprime r)
    (hc : (q*d).Coprime e)
    (hr : r ∈ badRs (2^k) L N R q d e m A n) (hs : s ∈ badRs (2^k) L N R q d e m A v)
    (he : n % e = v % e) (hb : ¬r5IsGood (n,r) (v,s)) :
    badSRel (2^k) L m (q*d) e n v := by
  obtain ⟨hn,hr',hnc,hre,h₁⟩ := bad_joint_mem (mem_filter.mp hr).2
  obtain ⟨hv,hs',hvc,_,h₃⟩ := bad_joint_mem (mem_filter.mp hs).2
  have hm : v ≡ n [MOD q*d*e] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨r5_bad_cancel hqd (h₁.of_dvd (dvd_mul_right _ _))
      (h₃.of_dvd (dvd_mul_right _ _)),he.symm⟩
  refine ⟨hnc,hvc,hm,?_⟩
  by_cases hh : v.Coprime n
  case neg => exact Or.inl hh
  have hbad : r.gcd s ≠ 1 := fun h => hb ⟨hh.symm,h⟩
  obtain ⟨p,hp₁,hpd⟩ := Nat.exists_prime_and_dvd hbad
  have hpr := hpd.trans (Nat.gcd_dvd_left r s)
  have hps := hpd.trans (Nat.gcd_dvd_right r s)
  have hpr' : q*d*p ∣ q*d*r := Nat.mul_dvd_mul_left _ hpr
  have hps' : q*d*p ∣ q*d*s := Nat.mul_dvd_mul_left _ hps
  have hcp : L.Coprime (q*d*p) := hqd.mul_right (Nat.Coprime.of_dvd_right hpr hrL)
  have hmp := r5_bad_cancel hcp (h₁.of_dvd hpr') (h₃.of_dvd hps')
  have ht := bad_shift_pos hp hA m (mem_filter.mp hn).1
  have hu := bad_shift_pos hp hA m (mem_filter.mp hv).1
  exact Or.inr ⟨p,Nat.mem_primeFactors.mpr
    ⟨hp₁,(dvd_mul_left _ _).trans (r5_shift_dvd (h₁.of_dvd hpr')),ht.ne'⟩,
    Nat.mem_primeFactors.mpr
    ⟨hp₁,(dvd_mul_left _ _).trans (r5_shift_dvd (h₃.of_dvd hps')),hu.ne'⟩,
    r5_large_prime hr' hp₁ hpr,
    abl_modEq_join_base_factors (Nat.Coprime.of_dvd_left hpr hre).symm hm hmp⟩

theorem bad_s_fiber (h : R5BadScale (2^k) N Q D R a)
    (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hLH : L ≤ 2^k)
    (hle : r5Y (2^k) N Q D ≤ l*e) (hm : m ∈ r5MS M)
    (n : ℕ) (hn : n ∈ r5BadNDiv L N l m A) :
    (((r5BadNDiv L N l m A).filter (badSRel (2^k) L m l e n)).card:ℝ) ≤
      4*N/(r5Y (2^k) N Q D:ℝ)*((Real.log ((2^k:ℕ):ℝ))^a)⁻¹ := by
  let H := (2:ℕ)^k
  let z := ablRoughPrimeBound H
  let t := ablShiftedDivisorArgument L (m*n)
  let V := (r5BadNDiv L N l m A).filter (badSRel H L m l e n)
  let U := (r5BadNear N l e n).filter (fun v => ¬v.Coprime n)
  let T (p : ℕ) := (Ioc N (2*N)).filter fun v => z < p ∧ v ≡ n [MOD l*e*p]
  have hlog := Real.log_natCast_nonneg H
  by_cases hnc : n.Coprime (l*e)
  case neg =>
    have hz : V = ∅ := eq_empty_of_forall_notMem fun v hv => hnc (mem_filter.mp hv).2.1
    change (V.card:ℝ) ≤ 4*N/(r5Y H N Q D:ℝ)*((Real.log H)^a)⁻¹
    rw [hz,card_empty,Nat.cast_zero]
    positivity
  have hsub : V ⊆ U ∪ t.primeFactors.biUnion T := by
    intro v hv
    obtain ⟨hv,_,_,hnear,hb⟩ := mem_filter.mp hv
    have hi := (mem_filter.mp (mem_filter.mp hv).1).1
    rcases hb with hb|⟨p,ht,_,hz,heq⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hnear⟩,hb⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,ht,mem_filter.mpr ⟨hi,hz,heq⟩⟩)
  have hT : (t.primeFactors.biUnion T).card ≤ t.primeFactors.card *
      (N / (l*e*(z+1)) + 1) := by
    refine card_biUnion_le.trans ?_
    refine le_trans (b := ∑ _ ∈ t.primeFactors, (N / (l*e*(z+1)) + 1)) ?_ (by simp)
    refine sum_le_sum fun p _ => ?_
    by_cases hz : z < p
    · have hf := abl_card_modEq_fiber_interval_le (c := l*e*p) (T p)
        ((filter_subset _ _).trans (r5_bad_interval N))
        (fun _ hu _ hv => Nat.ModEq.trans (mem_filter.mp hu).2.2
          (Nat.ModEq.symm (mem_filter.mp hv).2.2))
      have hp₀ := h.hY.trans_le hle
      exact hf.trans (Nat.succ_le_succ (Nat.div_le_div_left (Nat.mul_le_mul_left _ hz)
        (Nat.mul_pos hp₀ (Nat.succ_pos z))))
    · simp [T,hz]
  have ht₀ : 0 < t := bad_shift_pos hp hA m (mem_filter.mp hn).1
  have ht₁ : t ≤ 6*H := by
    obtain ⟨_,hu⟩ := (mem_Ioc.mp (r5_bad_product hp hm (mem_filter.mp hn).1))
    have hH : 0 < (2:ℕ)^k := by positivity
    unfold t ablShiftedDivisorArgument H
    omega
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hT _))
  refine (Nat.cast_le (α := ℝ) |>.mpr hcard).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add (h.bad_n hp hle (mem_filter.mp (mem_filter.mp hn).1).2 hnc)
    (h.bad_budget ht₀ ht₁ hle)).trans_eq (by ring)

def badSlice (H L N R q d e m : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) : ℂ :=
  ∑ x ∈ badJoint H L N R q d e m A, ∑ y ∈ badJoint H L N R q d e m A,
    r5BadPiece e d A ell x y

theorem bad_term_sharp (H L N R q d e m : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (x : ℕ × ℕ) (hx : x ∈ r5BadCoords H N R q d e A) :
    r4ZeroTerm ell (fun n => (A n:ℂ)) d x * r5S L (q*d) m x =
      if m*x.1 ≡ L [MOD q*d*x.2] then (A x.1:ℂ)*ell d x.2 else 0 := by
  have hr := (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
  have hc : (x.2:ℂ) ≠ 0 := by exact_mod_cast (r4_zero_r_range hr).1.ne'
  unfold r4ZeroTerm r5S
  by_cases h : m*x.1 ≡ L [MOD q*d*x.2]
  · rw [ite_eq_left h]
    unfold Nat.ModEq at h
    rw [ite_eq_left h,div_mul_cancel₀ _ hc]
  · rw [ite_eq_right h]
    unfold Nat.ModEq at h
    rw [ite_eq_right h,mul_zero]

theorem bad_s_expand (H L M N R q d e : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    r5Pairs H N R q d e A ell (r5BadS L M (q*d)) =
    ∑ m ∈ r5MS M, (r5Weight M m:ℂ) * badSlice H L N R q d e m A ell := by
  rw [r5_bad_coords]
  simp only [badSlice,badJoint,sum_filter,mul_sum]
  rw [sum_comm (s := r5MS M)]
  refine sum_congr rfl fun x hx => ?_
  simp only [mul_ite,mul_zero,mul_sum,ite_sum_zero]
  rw [sum_comm (s := r5MS M)]
  refine sum_congr rfl fun y hy => ?_
  by_cases hc : x.1 % e=y.1 % e ∧ ¬r5IsGood x y
  case neg =>
    by_cases he : x.1 % e=y.1 % e
    · have hg : r5IsGood x y := by tauto
      simp [r5BadPiece,r5BadS,hg]
    · simp [r5BadPiece,he]
  simp only [r5BadPiece,r5BadS,ite_eq_left hc.1,ite_eq_right hc.2,ite_eq_left hc,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  let W := r4ZeroTerm ell (fun n => (A n:ℂ)) d
  let S := r5S L (q*d) m
  trans (r5Weight M m:ℂ) * ((W x * S x) * star (W y * S y))
  · simp only [W,S,star_mul]; ring
  · unfold W S
    rw [bad_term_sharp _ _ _ _ _ _ _ _ _ _ _ hx,bad_term_sharp _ _ _ _ _ _ _ _ _ _ _ hy]
    split_ifs <;> simp_all [hc.1,hc.2]

theorem bad_slice_reindex (H L N R q d e m : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    badSlice H L N R q d e m A ell =
      ∑ n ∈ r5BadNDiv L N (q*d) m A, ∑ v ∈ r5BadNDiv L N (q*d) m A,
      ∑ r ∈ badRs H L N R q d e m A n, ∑ s ∈ badRs H L N R q d e m A v,
        r5BadPiece e d A ell (n,r) (v,s) := by
  simp only [badSlice,bad_joint_reindex]
  exact sum_congr rfl fun _ _ => sum_comm


theorem bad_piece_mass (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hell : RightUnits L ell) (hqd : L.Coprime (q*d))
    (hℓ : R4Lambda J D R (2^k) ell) (hd : d ∈ r4Ds (2^k) D)
    (hc : (q*d).Coprime e)
    (hn : n ∈ r5BadNDiv L N (q*d) m A) (hv : v ∈ r5BadNDiv L N (q*d) m A) :
    ‖∑ r ∈ badRs (2^k) L N R q d e m A n, ∑ s ∈ badRs (2^k) L N R q d e m A v,
      r5BadPiece e d A ell (n,r) (v,s)‖ ≤
    if badSRel (2^k) L m (q*d) e n v then
      r5BadU L J m A n * r5BadU L J m A v else 0 := by
  split
  · refine le_trans ?_ (mul_le_mul (bad_r_mass hp hA hℓ hd hn e)
      (bad_r_mass hp hA hℓ hd hv e) (sum_nonneg fun _ _ => norm_nonneg _)
      (by unfold r5BadU; positivity))
    rw [sum_mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_))
    unfold r5BadPiece
    split
    · simp only [norm_mul,norm_star,le_refl]
    · rw [norm_zero]
      positivity
  · rename_i hb
    rw [sum_eq_zero]
    · exact le_of_eq norm_zero
    intro r hr
    refine sum_eq_zero fun s hs => ?_
    by_cases hz : ell d r = 0
    · simp [r5BadPiece,hz]
    exact ite_eq_right (fun h => hb (bad_s_rel hp hA hqd (hell d r hz) hc hr hs h.1 h.2))

theorem bad_s_mass (h : R5BadScale (2^k) N Q D R a)
    (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hell : RightUnits L ell) (hLH : L ≤ 2^k)
    (hqd : L.Coprime (q*d))
    (hℓ : R4Lambda J D R (2^k) ell) (hq : q ∈ r4Band Q) (hd : d ∈ r4Ds (2^k) D)
    (he : e ∈ r4Aux (2^k) N) (hc : (q*d).Coprime e) (hm : m ∈ r5MS M) :
    ‖badSlice (2^k) L N R q d e m A ell‖ ≤
    (4*N/(r5Y (2^k) N Q D:ℝ)*((Real.log ((2^k:ℕ):ℝ))^a)⁻¹) *
      ∑ n ∈ r5BadNDiv L N (q*d) m A, r5BadU L J m A n ^ 2 := by
  have hsym := r5_symmetric_mass (r5BadNDiv L N (q*d) m A)
    (badSRel (2^k) L m (q*d) e) (bad_s_symm _ _ _ _ _) (r5BadU L J m A)
    (fun _ => 4*N/(r5Y (2^k) N Q D:ℝ)*((Real.log ((2^k:ℕ):ℝ))^a)⁻¹)
    (bad_s_fiber h hp hA hLH (r5_bad_base_aux hq hd he) hm)
  rw [← mul_sum] at hsym
  rw [bad_slice_reindex]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun n hn => ?_) hsym)
  rw [sum_filter]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ hv => bad_piece_mass hp hA hell hqd hℓ hd hc hn hv)

theorem bad_s_point (h : R5BadScale (2^k) N Q D R a)
    (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hell : RightUnits L ell) (hLH : L ≤ 2^k)
    (hqd : L.Coprime (q*d))
    (hℓ : R4Lambda J D R (2^k) ell) (hq : q ∈ r4Band Q) (hd : d ∈ r4Ds (2^k) D)
    (he : e ∈ r4Aux (2^k) N) (hc : (q*d).Coprime e) :
    ‖r5Pairs (2^k) N R q d e A ell (r5BadS L M (q*d))‖ ≤
    (4*N/(r5Y (2^k) N Q D:ℝ)*((Real.log ((2^k:ℕ):ℝ))^a)⁻¹) *
      ∑ m ∈ r5MS M, ∑ n ∈ r5BadNDiv L N (q*d) m A, r5BadU L J m A n ^ 2 := by
  rw [bad_s_expand,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (r5_weight_nonneg _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (r5DispersionTest_mem_unit _).2).trans
    (bad_s_mass h hp hA hell hLH hqd hℓ hq hd he hc hm)

theorem bad_qd_point (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A)
    (Q D J m : ℕ) (hn : n ∈ r5BadNs N A) :
    (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds (2^k) D,
      if q*d ∣ ablShiftedDivisorArgument L (m*n) then r5BadU L J m A n ^ 2 else 0) ≤
      (Real.log ((2^k:ℕ):ℝ))^8 * (((ablShiftedDivisorArgument L (m*n)).divisors.card:ℝ)^(4*J+4) *
        (n.divisors.card:ℝ)^8) := by
  have ht := bad_shift_pos hp hA m hn
  rw [← sum_product',← sum_filter,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (r5_bad_qd_card _ _ _ ht) (sq_nonneg _)).trans ?_
  unfold r5BadU
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (hp.shortWeight n) (by positivity)) 2) (sq_nonneg _)).trans_eq ?_
  ring

theorem bad_qd_sum (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A)
    (Q D J : ℕ) :
    (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds (2^k) D, ∑ m ∈ r5MS M,
      ∑ n ∈ r5BadNDiv L N (q*d) m A, r5BadU L J m A n ^ 2) ≤
    (Real.log ((2^k:ℕ):ℝ))^8 *
      ∑ p ∈ r5MS M ×ˢ r5BadNs N A,
        ((ablShiftedDivisorArgument L (p.1*p.2)).divisors.card:ℝ)^(4*J+4) *
          (p.2.divisors.card:ℝ)^8 := by
  simp only [r5BadNDiv,sum_filter,sum_product,mul_sum]
  simp_rw [sum_comm (s := r4Ds (2^k) D) (t := r5MS M)]
  rw [sum_comm (s := r4Band Q) (t := r5MS M)]
  refine sum_le_sum fun m _ => ?_
  simp_rw [sum_comm (s := r4Ds (2^k) D) (t := r5BadNs N A)]
  rw [sum_comm (s := r4Band Q) (t := r5BadNs N A)]
  exact sum_le_sum fun n hn => bad_qd_point hp hA Q D J m hn

theorem bad_shift_moment (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hLH : L ≤ 2^k)
    (J : ℕ) (hl : 6 ≤ Real.log ((2^k:ℕ):ℝ)) :
    (∑ p ∈ r5MS M ×ˢ r5BadNs N A,
        ((ablShiftedDivisorArgument L (p.1*p.2)).divisors.card:ℝ)^(4*J+4) *
          (p.2.divisors.card:ℝ)^8) ≤
      12*((2^k:ℕ):ℝ)*(Real.log ((2^k:ℕ):ℝ))^r5BadSPow J := by
  let H := (2:ℕ)^k
  let K := r5BadSPow J
  let Λ := Real.log H
  have hH : 0 < H := by unfold H; positivity
  have hS : ∀ p ∈ r5MS M ×ˢ r5BadNs N A, p.1*p.2 ∈ (Ioc 0 (6*H)).erase L := by
    intro p hp'
    obtain ⟨hm,hn⟩ := mem_product.mp hp'
    have ht : 0 < ablShiftedDivisorArgument L (p.1*p.2) := bad_shift_pos hp hA p.1 hn
    have hnz : p.1*p.2 ≠ L := by intro he; simp [ablShiftedDivisorArgument,he] at ht
    exact mem_erase.mpr ⟨hnz,r5_bad_product hp hm hn⟩
  have hs := abl_sq_sum_shifted_divisor_factorPairs_le (J := 4*J+4) (K := 8)
    (show L ≤ 6*H by unfold H; omega) (by positivity) _ hS
  have hL : 6 ≤ Λ := hl
  have hl₀ : 0 < Λ := by linarith
  have hl₂ : 1+Real.log ((6*H:ℕ):ℝ) ≤ Λ^2 := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    change 1+(Real.log 6 + Λ) ≤ Λ^2
    nlinarith only [hL,Real.log_le_sub_one_of_pos (show (0:ℝ) < 6 by norm_num)]
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (pow_nonneg hl₀.le _))
  refine hs.trans ?_
  have hl₃ := Real.log_natCast_nonneg (6*H)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl₂ K)
    (by positivity)).trans ?_
  change 2*((6*H:ℕ):ℝ)^2 * (Λ^2)^K ≤ (12*(H:ℝ)*Λ^K)^2
  rw [Nat.cast_mul,Nat.cast_ofNat,← pow_mul Λ, Nat.mul_comm 2 K,pow_mul]
  nlinarith only [mul_nonneg (sq_nonneg (H:ℝ)) (sq_nonneg (Λ^K))]

private theorem bad_pay {M N Q D E H L : ℝ} (_hM : 0 ≤ M) (hN : 0 ≤ N)
    (hQ : 0 < Q) (hD : 0 < D) (hE : 0 < E) (hL : 0 < L) (K P a : ℕ)
    (h : H ≤ 4*M*N*L^P) :
    (2*E*(4*N/(Q*D*E)*(L^a)⁻¹)) * (L^8*(12*H*L^K)) ≤
      384 * (M*N^2/(Q*D)) * L^(P+8+K) * (L^a)⁻¹ := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 12))
      (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  rw [pow_add L (P+8) K,pow_add L P 8]
  field_simp
  ring


theorem bad_s_sum (h : R5BadScale (2^k) N Q D R a)
    (hp : R4Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hell : RightUnits L ell) (hLH : L ≤ 2^k)
    (hℓ : R4Lambda J D R (2^k) ell) (hl : 6 ≤ Real.log ((2^k:ℕ):ℝ)) :
    badSCost (2^k) L M N Q D R A ell ≤
    384 * ((M:ℝ)*N^2/((Q:ℝ)*D)) * (Real.log ((2^k:ℕ):ℝ))^(P+8+r5BadSPow J) *
      ((Real.log ((2^k:ℕ):ℝ))^a)⁻¹ := by
  let H := (2:ℕ)^k
  let Λ := Real.log H
  let E := r4ZeroE H N
  let C := 4*N/(r5Y H N Q D:ℝ)*(Λ^a)⁻¹
  let G (q d : ℕ) := ∑ m ∈ r5MS M, ∑ n ∈ r5BadNDiv L N (q*d) m A, r5BadU L J m A n ^ 2
  have hl₀ : 0 < Λ := by change 6 ≤ Λ at hl; linarith
  have he₀ : 0 < E := r4_zero_e_pos (by unfold H; positivity) N
  have hq₀ := h.hQ
  have hd₀ := h.hD
  have hC : 0 ≤ C := by unfold C; positivity
  refine le_trans (b := 2*(E:ℝ)*C*(∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D, G q d)) ?_ ?_
  · rw [badSCost,moveSum,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Band Q))
      (fun q _ _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)))
    refine sum_le_sum fun q hq => ?_
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Ds H D))
      (fun d _ _ => mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)))
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hq,hqL⟩ := mem_filter.mp hq
    obtain ⟨hd,hdL⟩ := mem_filter.mp hd
    refine (sum_le_sum fun e he =>
      bad_s_point h hp hA hell hLH (hqL.mul_right hdL) hℓ hq hd (mem_filter.mp he).1 (mem_filter.mp he).2).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_assoc (2*(E:ℝ))]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_filter_le _ _).trans (r5_bad_aux_card H N))
      (mul_nonneg hC (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  · have hsum := (bad_qd_sum hp hA Q D J).trans
      (mul_le_mul_of_nonneg_left (bad_shift_moment hp hA hLH J hl) (by positivity))
    refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*(E:ℝ)*C)).trans ?_
    unfold C r5Y
    rw [Nat.cast_mul,Nat.cast_mul]
    exact bad_pay (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) (by positivity)
      (by positivity) hl₀ (r5BadSPow J) P a hp.lower

theorem bad_s_bound : MoveBound badSCost := by
  intro J P a
  let b := P+8+r5BadSPow J
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (r5_bad_scale (b+(a+1))),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop 384]
      with k hu hl H L _ _ hLH M N B A hp hA Q D R hs _ ell hℓ hell
  have h := hu P M N Q D R B A hp hs
  have hQ := h.hQ
  have hD := h.hD
  have hL : 0 < Real.log H := zero_lt_two.trans_le h.hL
  have hL' : 384 ≤ Real.log H := hl
  refine (bad_s_sum h hp hA hell hLH hℓ ((by norm_num : (6:ℝ) ≤ 384).trans hL')).trans
    (le_trans (le_of_eq ?_) (r5_pay (H := H) M N Q D a hL' hL))
  change 384*((M:ℝ)*N^2/((Q:ℝ)*D))*(Real.log H)^b*((Real.log H)^(b+(a+1)))⁻¹ =
    384*((M:ℝ)*N^2/((Q:ℝ)*D*(Real.log H)^(a+1)))
  rw [pow_add (Real.log H) b (a+1)]
  field_simp

private theorem enlarged_sum {H L N Q D : ℕ} (f : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ q d e, 0 ≤ f q d e) :
    moveSum H L N Q D f ≤ r5Sum H N Q D f := by
  unfold moveSum r5Sum
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (Nat.Coprime L) (r4Band Q))
    (fun q _ _ => sum_nonneg fun d _ => sum_nonneg fun e _ => hf q d e))
  refine sum_le_sum fun q _ => ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset (Nat.Coprime L) (r4Ds H D))
    (fun d _ _ => sum_nonneg fun e _ => hf q d e)

theorem bad_cost_split (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    badCost H L M N Q D R A ell ≤ badSCost H L M N Q D R A ell + r5BadZCost H M N Q D R A ell := by
  refine le_trans ?_ (add_le_add le_rfl
    (enlarged_sum (H := H) (L := L) (N := N) (Q := Q) (D := D)
      (fun q d e => ‖r5Pairs H N R q d e A ell (r5BadZ M (q*d))‖)
      (fun _ _ _ => norm_nonneg _)))
  simp only [badCost, badSCost, moveSum, ← sum_add_distrib]
  refine sum_le_sum fun q _ => sum_le_sum fun d _ => sum_le_sum fun e _ => ?_
  have h : r5BadJJ L M (q*d) = fun x y => r5BadS L M (q*d) x y - r5BadZ M (q*d) x y := by
    funext x y
    unfold r5BadJJ r5BadS r5BadZ r5JJ
    split <;> simp
  rw [h,← r5_pairs_sub]
  exact (Complex.re_le_norm _).trans (norm_sub_le _ _)

end Bad

open Finset Filter Goldbach.Dyadic2k.HighModulus

theorem bad_bound : MoveBound badCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [Bad.bad_s_bound J P (a+1),r5_bad_z_bound J P (a+1),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop 2]
      with k hs hz hl H L hE hL hLH M N B A hp hA Q D R h hR ell he hell
  have hl' : 2 ≤ Real.log H := hl
  refine (Bad.bad_cost_split _ _ _ _ _ _ _ _ _).trans
    ((add_le_add (hs L hE hL hLH M N B A hp hA Q D R h hR ell he hell)
      (hz M N B A hp Q D R h ell he)).trans ?_)
  rw [← two_mul]
  exact r5_pay M N Q D a hl' (by linarith)

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/MoveMixed.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
The mask retains q coprime to L, e and the second row index.
On this support, ShortUnits supplies the reduction of L modulo the first index.
Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 018–019,
ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
-/
noncomputable section
namespace FIGold
open Goldbach.Dyadic2k.HighModulus Finset Filter

/-- Coprimality to the even L already forces the oddness in the dyadic band. -/
private theorem move_mix_band {L Q : ℕ} (hev : Even L) (h : (qBand L Q).Nonempty) :
    qBand L Q = (Ico Q (2*Q)).filter (fun q => q.Coprime L) := by
  have h' : (r4Band Q).Nonempty := h.mono (filter_subset _ _)
  rw [qBand,r5_band_eq h']
  ext q
  rw [mem_filter,mem_filter,mem_filter]
  refine ⟨fun hq => ⟨hq.1.1,hq.2.symm⟩,?_⟩
  intro hq
  have ho : Odd q := Nat.coprime_two_right.mp
    (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp hev) hq.2)
  exact ⟨⟨hq.1,ho⟩,hq.2.symm⟩

private def moveMixMask (L M d e : ℕ) (A : ℕ → ℝ) (q : ℕ) (x y : ℕ × ℕ) :=
  if A x.1 = 0 then 0 else r5MaskMix L M x.1 d x.2 (L*e*y.1) q

private theorem move_ite_sum (p : Prop) [Decidable p] (V : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℂ) :
    (if p then ∑ x ∈ V, f x else 0) = ∑ x ∈ V, if p then f x else 0 := by
  split <;> simp_all

private theorem move_mix_enlarge (H L M N R q d e : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    (if q.Coprime L then
      r5Pairs H N R q d e A ell (fun x _ => r5Mixed L M (q*d) x) else 0) =
    r5Pairs H N R 1 d e A ell (moveMixMask L M d e A q) := by
  let V := r4ZeroCoords H N R 1 d e
  have hV : r4ZeroCoords H N R q d e =
      V.filter (fun x => q.Coprime e ∧ q.Coprime x.1) := by
    ext x
    simp only [V,r4ZeroCoords,mem_filter,one_mul,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,
      Nat.coprime_comm (n := x.1) (m := q)]
    tauto
  unfold r5Pairs
  rw [hV]
  simp only [sum_filter]
  simp only [move_ite_sum]
  refine sum_congr rfl fun x hxV => ?_
  refine sum_congr rfl fun y _ => ?_
  have hh : q.Coprime (L*e*y.1) ∧ (q*d*x.2).Coprime x.1 ↔
      (q.Coprime L ∧ q.Coprime e ∧ q.Coprime x.1 ∧ q.Coprime y.1) ∧ (d*x.2).Coprime x.1 := by
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
    tauto
  have hx : (d*x.2).Coprime x.1 := by
    have ht := (mem_filter.mp (show x ∈ V from hxV)).2.2.2
    rw [one_mul] at ht
    exact ht.symm
  unfold moveMixMask r5MaskMix
  by_cases ha : A x.1 = 0
  · simp [ha,r4ZeroTerm]
  · rw [ite_eq_right ha]
    by_cases h : q.Coprime (L*e*y.1) ∧ (q*d*x.2).Coprime x.1
    · obtain ⟨ho,he,hn,hb⟩ := (hh.mp h).1
      rw [ite_eq_left ho,ite_eq_left ⟨he,hn⟩,ite_eq_left ⟨he,hb⟩,ite_eq_left h]
    · rw [ite_eq_right h,mul_zero,ite_self]
      split
      · rename_i ho
        split
        · rename_i hn
          exact ite_eq_right (fun hb => h (hh.mpr ⟨⟨ho,hn.1,hn.2,hb.2⟩,hx⟩))
        · rfl
      · rfl

private def moveMixFull (L M Q d e : ℕ) (A : ℕ → ℝ) (x y : ℕ × ℕ) :=
  ∑ q ∈ Ico Q (2*Q), moveMixMask L M d e A q x y

private theorem move_mix_pairs (H L M N Q R d e : ℕ) (hev : Even L)
    (h : (qBand L Q).Nonempty) (A : ℕ → ℝ)
    (ell : ℕ → ℕ → ℂ) :
    (∑ q ∈ qBand L Q, r5Pairs H N R q d e A ell (fun x _ => r5Mixed L M (q*d) x)) =
    r5Pairs H N R 1 d e A ell (moveMixFull L M Q d e A) := by
  rw [move_mix_band hev h,sum_filter]
  simp_rw [move_mix_enlarge]
  unfold r5Pairs moveMixFull
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  split <;> simp [mul_sum]

private theorem move_mix_sum (H L M N Q D R : ℕ) (hev : Even L)
    (h : (qBand L Q).Nonempty) (A : ℕ → ℝ)
    (ell : ℕ → ℕ → ℂ) :
    mixedCost H L M N Q D R A ell =
    ∑ d ∈ dBand H L D, ∑ e ∈ r4Aux H N,
      (r5Pairs H N R 1 d e A ell (moveMixFull L M Q d e A)).re := by
  unfold mixedCost moveSum
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← move_mix_pairs H L M N Q R d e hev h A ell,Complex.re_sum]
  refine sum_congr rfl fun q _ => ?_
  split
  · rfl
  · rename_i hn
    rw [r5_pairs_aux_zero hn,Complex.zero_re]

/-- The Fourier seminorm is monotone as the shift increases from L to H. -/
private theorem move_profile_le {H L M n : ℕ} (hH : L ≤ H) :
    r5C r5Fourier ((L:ℝ)/((M:ℝ)*n)) ≤ r5C r5Fourier ((H:ℝ)/((M:ℝ)*n)) := by
  unfold r5C
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (apply_nonneg _ _))
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hH) (by positivity)

private theorem move_mix_mask_bound {H L P M N Q D R d e : ℕ} {A B : ℕ → ℝ}
    {x y : ℕ × ℕ} {U : ℝ}
    (hp : R4Physical H P M N B A) (h : R5MixScale H M N Q D R U)
    (hL : 0 < L) (hH : L ≤ H) (hLn : L.Coprime x.1) (hLd : L.Coprime d)
    (hd : d ∈ r4Ds H D) (he : e ∈ r4Aux H N)
    (hx : x ∈ r4ZeroCoords H N R 1 d e) (hy : y ∈ r4ZeroCoords H N R 1 d e) :
    ‖∑ q ∈ Ico Q (2*Q), r5MaskMix L M x.1 d x.2 (L*e*y.1) q‖ ≤
      (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*U) := by
  have hm := hp.short.trans hp.order
  have hm₀ : 0 < M := by omega
  have hmH := (Nat.le_mul_of_pos_right M h.bd.hN).trans hp.upper
  obtain ⟨hn,hr⟩ := mem_product.mp (mem_filter.mp hx).1
  have hn₀ := h.bd.hN.trans (mem_Ioc.mp hn).1
  have hd₀ := (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  have he₀ := r4_aux_pos he
  have heH := ((r4_zero_aux_mem he).2.trans h.aux).trans
    ((show N ≤ 2*N by omega).trans h.bd.hNH)
  have hyv := (mem_product.mp (mem_filter.mp hy).1).1
  have hvH := (mem_Ioc.mp hyv).2.trans h.bd.hNH
  have hv₀ := h.bd.hN.trans (mem_Ioc.mp hyv).1
  have ha₀ : 0 < L*e*y.1 := by positivity
  have haH : L*e*y.1 ≤ H^3 := (Nat.mul_le_mul (Nat.mul_le_mul hH heH) hvH).trans_eq (by ring)
  have hU : 0 < U := lt_of_lt_of_le (by norm_num : (0:ℝ) < 8) h.big
  have hq := h.qhigh.trans (mem_Ioc.mp hn).1.le
  have hmask : ∀ q : ℕ, q.Coprime (L*e*y.1) → L.Coprime (q*d) := by
    intro q hq
    have hqL := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hq).1).1
    exact Nat.coprime_mul_iff_right.mpr ⟨hqL.symm, hLd⟩
  refine (r5_mix_partial_bound (H := L) hm₀ hn₀ h.bd.hQ (r4_zero_r_range hr).1 hd₀
    hLn hmask ha₀ hq 8000
    (fun _ hq => h.x_bound hm₀ hd hr hq) (pow_pos hU 10)
    (show U^10 * U^610 ≤ U^620 by rw [← pow_add])).trans ?_
  refine (add_le_add (r5_mix_tail_num H M N Q D R x.2 U h hm₀ hmH hr)
    (le_trans ?_ (r5_mix_freq_num H M N Q D R x.1 d (L*e*y.1) U h hm₀ hmH hn hd ha₀ haH))).trans_eq (add_halves _)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) (by positivity)
  have hw := r5_weil_nn x.1 t
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (move_profile_le hH) (by norm_num))
      (sq_nonneg _)) (by unfold r5Prefix; positivity)

private def MoveMixInput : Prop :=
  ∀ P : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
    ∀ L : ℕ, 0 < L → L ≤ H →
    ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → ShortUnits L A →
    ∀ Q D R : ℕ, R4Scale H (r4X H N) Q D R →
    ∀ d ∈ dBand H L D, ∀ e ∈ r4Aux H N, ∀ x ∈ r4ZeroCoords H N R 1 d e,
    ∀ y ∈ r4ZeroCoords H N R 1 d e,
      ‖moveMixFull L M Q d e A x y‖ ≤ (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*(H:ℝ)^(1/10000:ℝ))

private theorem move_mix_input : MoveMixInput := by
  intro P
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (r5_mix_scale P)]
    with k hh H L hL hH M N B A hp hA Q D R hq d hd e he x hx y hy
  by_cases ha : A x.1 = 0
  · simp only [moveMixFull,moveMixMask,ite_eq_left ha,sum_const_zero,norm_zero]
    positivity
  · simp only [moveMixFull,moveMixMask,ite_eq_right ha]
    exact move_mix_mask_bound hp (hh M N Q D R B A hp hq) hL hH (hA _ ha)
      (mem_filter.mp hd).2 (mem_filter.mp hd).1 he hx hy

private theorem move_mix_total {H L P J M N Q D R : ℕ} {A B : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (hev : Even L) (hp : R4Physical H P M N B A) (hℓ : R4Lambda J D R H ell)
    (h : R5BadScale H N Q D R 0) (hEN : 2*r4ZeroE H N ≤ N)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ d ∈ dBand H L D, ∀ e ∈ r4Aux H N,
      ∀ x ∈ r4ZeroCoords H N R 1 d e, ∀ y ∈ r4ZeroCoords H N R 1 d e,
      ‖moveMixFull L M Q d e A x y‖ ≤ C) :
    mixedCost H L M N Q D R A ell ≤ C*D*N^2*(Real.log H)^r5MixPow J := by
  have hL := Real.log_natCast_nonneg H
  rcases (qBand L Q).eq_empty_or_nonempty with hq|hq
  · simp only [mixedCost,moveSum,hq,sum_empty]
    positivity
  rw [move_mix_sum _ _ _ _ _ _ _ hev hq]
  let G (e : ℕ) := ∑ u ∈ range e, r5RowMass N A e u ^ 2
  let c := (Real.log H)^(2+2*r4ZeroLoss J)
  have hc : 0 ≤ c := by unfold c; positivity
  have hg (e : ℕ) : 0 ≤ G e := sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans (b := C * (c * ∑ d ∈ r4Ds H D, (d.divisors.card:ℝ)^(2*J)) *
      (∑ e ∈ r4Aux H N, G e)) ?_ ?_
  · rw [mul_sum (a := c),mul_sum (a := C),sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Ds H D))
      (fun d _ _ => mul_nonneg (by positivity) (sum_nonneg fun e _ => hg e)))
    refine sum_le_sum fun d hd => ?_
    have hdr := (mem_filter.mp hd).1
    rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    exact (Complex.re_le_norm _).trans
      ((r5_pairs_le (r4_aux_pos he) H N R 1 d A ell _ hC (hf d hd e he)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (r5_lambda_l1_sq hℓ h.hR h.hRH hdr h.hL) hC) (hg e)))
  · have hH : 0 < H := by have := h.hH; omega
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.d_moment J) hc) hC)
      (r5_aux_row_energy hp hH h.hL hEN) (sum_nonneg fun _ _ => hg _)
      (by positivity)).trans_eq ?_
    unfold c r5MixPow
    rw [pow_add (Real.log H) ((2+2*r4ZeroLoss J)+r4EnergyPow J) 530,
      pow_add (Real.log H) (2+2*r4ZeroLoss J) (r4EnergyPow J)]
    ring

theorem mixed_bound : MoveBound mixedCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [move_mix_input P,ht.eventually (r5_bad_scale 0),ht.eventually r5_energy_ranges,
    hn.eventually (abl_eventually_logPower_mul_le_rpow (r5MixPow J+a)
      (C := 1) (η := 1/10000) (by norm_num) (by norm_num))]
      with k hf hb hr hl H L hev hlo hhi M N B A hp hA Q D R hs _ ell hℓ _
  have h₀ : R5BadScale H N Q D R 0 := hb P M N Q D R B A hp hs
  have hEN := (hr P M N Q D R B A hp hs).1
  have hQ := hs.qpos
  have hD := hs.dpos
  have hL : 0 < Real.log H := zero_lt_two.trans_le h₀.hL
  change 1 * (Real.log H)^(r5MixPow J+a) ≤ (H:ℝ)^(1/10000:ℝ) at hl
  rw [one_mul,pow_add] at hl
  have hL₀ : 0 < L := by have := h₀.hH; omega
  refine (move_mix_total hev hp hℓ h₀ hEN (by positivity)
    (hf L hL₀ hhi M N B A hp hA Q D R hs)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (mul_le_mul_of_nonneg_left hl (by positivity))) (Nat.cast_nonneg _))
      (sq_nonneg _)) (by positivity)).trans_eq ?_
  unfold r4V0
  field_simp

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/MovePP.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
The nonnegative auxiliary majorant lets us discard the coprimality filters.
Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 018–019,
ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
-/
noncomputable section
namespace FIGold
open Goldbach.Dyadic2k.HighModulus Finset Filter

private theorem pp_total {J H L P M N Q D R : ℕ} {B A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (hp : R4Physical H P M N B A) (hs : R4Scale H (r4X H N) Q D R)
    (hℓ : R4Lambda J D R H ell) (hH : 0 < H) (hl : 2 ≤ Real.log H)
    (hrH : 2*R ≤ H) (hEN : 2*r4ZeroE H N ≤ N) (hqd : 4*(Q*D) ≤ H) :
    ppCost H L M N Q D R A ell ≤ (N:ℝ)^2/((Q:ℝ)*D)*(Real.log H)^r5PPPow J := by
  let f (q d : ℕ) := ((q*d).divisors.card:ℝ)^(2*J+3) / ((Q:ℝ)*D)^2
  let g (e : ℕ) := ∑ u ∈ range e, r5RowMass N A e u ^ 2
  let c := (Real.log H)^(2+2*r4ZeroLoss J)
  have hM : 0 < M := by have := hp.short; have := hp.order; omega
  have hY := Nat.mul_pos hs.qpos hs.dpos
  have h₀ := Real.log_natCast_nonneg H
  have hc : 0 ≤ c := by unfold c; positivity
  have hf (q d : ℕ) : 0 ≤ f q d := by unfold f; positivity
  have hg (e : ℕ) : 0 ≤ g e := sum_nonneg (fun _ _ => sq_nonneg _)
  refine le_trans (b := (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D, f q d) *
    (c * ∑ e ∈ r4Aux H N, g e)) ?_ ?_
  · rw [ppCost,moveSum,sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Band Q))
      (fun q _ _ => mul_nonneg (sum_nonneg fun d _ => hf q d)
        (mul_nonneg hc (sum_nonneg fun e _ => hg e))))
    refine sum_le_sum fun q hq => ?_
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Ds H D))
      (fun d _ _ => mul_nonneg (hf q d) (mul_nonneg hc (sum_nonneg fun e _ => hg e))))
    refine sum_le_sum fun d hd => ?_
    rw [mul_sum (a := c),mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun e => f q d * (c * g e))
      (filter_subset (fun e => (q*d).Coprime e) (r4Aux H N))
      (fun e _ _ => mul_nonneg (hf q d) (mul_nonneg hc (hg e))))
    exact sum_le_sum fun e he => r5_pp_point hℓ hs.rpos hrH hl hM hY
      (mem_filter.mp hq).1 (mem_filter.mp hd).1 (mem_filter.mp he).1
  · refine (mul_le_mul (r5_pp_mod J hs.qpos hs.dpos hqd hl)
      (mul_le_mul_of_nonneg_left (r5_aux_row_energy hp hH hl hEN) hc)
      (mul_nonneg hc (sum_nonneg fun _ _ => hg _)) (by positivity)).trans_eq ?_
    unfold c r5PPPow
    rw [pow_add (Real.log H) ((1+r4EnergyPow (J+2))+(2+2*r4ZeroLoss J)) 530,
      pow_add (Real.log H) (1+r4EnergyPow (J+2)) (2+2*r4ZeroLoss J)]
    ring

theorem pp_bound : MoveBound ppCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually r5_energy_ranges,ht.eventually r4_zero_scales,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 2,ht.eventually_gt_atTop 0,
    hn.eventually (abl_eventually_logPower_mul_le_rpow (r5PPPow J+a)
      (C := 1) (η := 1/1000000) (by norm_num) (by norm_num))] with k h₁ h₂ h₃ h₄ h₅
  intro H
  change 0 < H at h₄
  change 2 ≤ Real.log H at h₃
  change 1 * (Real.log H)^(r5PPPow J+a) ≤ (H:ℝ)^(1/1000000:ℝ) at h₅
  intro L _ _ _ M N B A hp _ Q D R hs _ ell hℓ _
  obtain ⟨hEN,hqd⟩ := h₁ P M N Q D R B A hp hs
  obtain ⟨hu,hrH⟩ := h₂ N Q D R (by have := hp.short; omega) hp.exponent hs
  refine (pp_total (L := L) hp hs hℓ h₄ h₃ hrH hEN hqd).trans ?_
  have hy : 1 ≤ ((Q*D*r4ZeroE H N:ℕ):ℝ) :=
    by exact_mod_cast Nat.mul_pos (Nat.mul_pos hs.qpos hs.dpos) (r4_zero_e_pos h₄ N)
  have hq := hs.qpos
  have hd := hs.dpos
  have hL : 0 < Real.log H := by linarith
  rw [one_mul,pow_add (Real.log H)] at h₅
  have hm : (Real.log H)^r5PPPow J * (Real.log H)^a ≤ (M:ℝ) :=
    h₅.trans ((le_mul_of_one_le_left (by positivity) hy).trans
      (hu.trans (by exact_mod_cast hp.order)))
  change _ ≤ (M:ℝ)*N^2/((Q:ℝ)*D*(Real.log H)^a)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (b := ((Real.log H)^r5PPPow J * (Real.log H)^a) * N^2) ?_
    (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  exact le_of_eq (by field_simp)

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/MoveFinish.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# From the nonzero frequencies to moving residue rectangles

We first discard the terms in the short sequence that are not coprime
to the target. The resulting residue mask can be included in the
character estimate. In the stationary term we may sum over all outer
factors again by positivity of the variance.

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure Parts 011-012
(Apache-2.0).
-/

noncomputable section
namespace FIGold
open Finset Filter Goldbach.Dyadic2k.HighModulus

theorem variance_bound (h : MoveBound moveRemainder) (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
      ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → shortBudget J (a+1) H N A →
      ∀ Q D R : ℕ, R4Scale H (r4X H N) Q D R →
      (R:ℝ) ≤ (H:ℝ)^(53/100-r4X H N) →
      ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell → RightUnits L ell →
      moveVariance H L M N Q D R (trim L A) ell ≤ r4V0 H M N Q D a := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [h J P (a+1), ht.eventually (r5_replacement J (a+1)),
    ht.eventually r4_zero_sum,hlog.eventually_ge_atTop (4+2*r5Integral)] with k hb he hz hl
  dsimp only
  intro L hL hlo hup M N B A hp ha Q D R hs hr ell hℓ hu'
  let H : ℕ := 2^k
  have hI := r5_integral_nonneg
  have hf := trim_physical hp L
  have hpos : 0 < L := by
    have : 0 < (2 : ℕ)^k := by positivity
    omega
  have hu := hb L hL hlo hup M N B (trim L A) hf (trim_units L A) Q D R hs hr ell hℓ hu'
  unfold moveRemainder at hu
  have hm := move_smooth H L M N Q D R (trim L A) ell
  have hv := he _ _ _ _ _ _ _ _ _ hf hs hℓ
  have h₀ := (move_zero_main_le H L N Q D R ell (fun n => (trim L A n : ℂ))).trans
    (hz J (a+1) P M N Q D R B A hp hs ell hℓ _ (ha L hpos hup))
  have h₁ : r5Integral * M * moveZeroMain H L N Q D R ell (fun n => (trim L A n:ℂ)) ≤
      r5Integral * r4V0 H M N Q D (a+1) := by
    exact (mul_le_mul_of_nonneg_left h₀ (show 0 ≤ r5Integral * M by positivity)).trans_eq
      (by unfold r4V0; ring)
  have hl' : 4+2*r5Integral ≤ Real.log H := hl
  have ht' := r5_pay M N Q D a hl' (by linarith)
  refine (move_split _ _ _ _ _ _ _ _ _).trans ?_
  unfold H at *
  linarith only [hu,hm,hv,h₁,ht']

theorem move_of_remainder (h : MoveBound moveRemainder) : MoveW := by
  intro hgrh J P a
  let b := r4CostPow J+2*(a+1)+2
  refine ⟨shortBudget J (b+1),short_available hgrh J (b+1),?_⟩
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [variance_bound h J P b,ht.eventually (r4_outer_bound J),
    ht.eventually (move_replacement J (a+1)),trim_error J P (a+1),
    hlog.eventually_ge_atTop 2] with k hv hc he htrim hl
  intro L hL hlo hup
  dsimp only [MoveWAt]
  intro M N B A hp hi ha Q D R hs hr γ ell hg hℓ hu
  have hf := trim_physical hp L
  have hl' : 2 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  have hl₀ : 0 < Real.log ((2^k:ℕ):ℝ) := by linarith
  have hq := hs.qpos
  have hd := hs.dpos
  have h₁ : ‖moveAverage (2^k) L M N Q D R B (trim L A) γ ell‖ ≤
      (((2^k:ℕ):ℝ) / (Real.log ((2^k:ℕ):ℝ))^(a+1))/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (move_cauchy _ _ _ _ _ _ _ _ _ _ _).trans ?_
    refine (mul_le_mul (hc P M N Q D R B A γ hp hs hg)
      (hv L hL hlo hup M N B A hp ha Q D R hs hr ell hℓ hu)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
    exact r4_absorb (by positivity) (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast hp.upper) hl' _ _
  have h₂ := he L hL hlo hup P M N Q D R B (trim L A) γ ell hf (trim_inside hi) hs hg hℓ
  have h₃ := norm_sub_le (moveAverage (2^k) L M N Q D R B (trim L A) γ ell)
    (moveAverage (2^k) L M N Q D R B (trim L A) γ ell -
      moveForm (2^k) L Q D R γ ell (r4Rect L M N B (trim L A)))
  rw [sub_sub_cancel] at h₃
  have h₄ := h₃.trans ((add_le_add h₁ h₂).trans_eq (add_halves _))
  have h₅ := htrim L hL hlo hup M N B A hp hi Q D R hs γ ell hg hℓ hu
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₅ h₄).trans ?_)
  rw [← two_mul, pow_succ (Real.log _) a]
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  convert mul_le_mul_of_nonneg_right hl'
    (show 0 ≤ ((2^k:ℕ):ℝ) * (Real.log ((2^k:ℕ):ℝ))^a by positivity) using 1 <;> ring

theorem move_of_good (hj : MoveBound goodCost) : MoveW :=
  move_of_remainder (move_bound_of_four hj bad_bound mixed_bound pp_bound)

end FIGold

end
end
