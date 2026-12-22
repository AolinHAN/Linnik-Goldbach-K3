import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MoveMixed
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MoveSigned

/- MoveBad -/
section

/-!
Unfavorable coordinate pairs and the zero-frequency estimate.

Adapted from Goldbach-Proofs, Apache-2.0, revision
64cc7901a8629e7d3865e45143b165b6924d9e6c. Source modules:
Dyadic2kLitHighModulusGhClosure.Part018,
PortWangSieveS1BaseCountLowerPremise.MotionEstimates,
RoughSemiprimeJointTenth.MovingResidue and WeakChenLi2026S2SieveLower.MovingResidue.
Original dispersion estimates by logtrusoul. Here the right
transition has length 1/1000 and all costs refer to this same test.
-/

open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus
open JointTenth.Variance (Physical Scale Mixed Budget work)
open scoped Classical

noncomputable section
namespace BB.Move

open FIGold.Bad MeasureTheory
open JointTenth.Variance (jt_bad_scale jt_bad_s_mass jt_bad_qd_sum jt_bad_shift_moment)

def badZ (M l : ℕ) (x y : ℕ × ℕ) : ℂ :=
  if r5IsGood x y then 0 else if x.1 % l=y.1 % l then (mass:ℂ)*M/(l:ℂ) else 0

def badS (H M l : ℕ) (x y : ℕ × ℕ) : ℂ :=
  if r5IsGood x y then 0 else
    ∑ m ∈ r5MS M, (weight M m:ℂ) * (r5S H l m x * star (r5S H l m y))

def badSCost (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSum H L N Q D (fun q d e => ‖r5Pairs H N R q d e A ell (badS L M (q*d))‖)

theorem bad_s_expand (H L M N R q d e : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    r5Pairs H N R q d e A ell (badS L M (q*d)) =
    ∑ m ∈ r5MS M, (weight M m:ℂ) * badSlice H L N R q d e m A ell := by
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
      simp [r5BadPiece,badS,hg]
    · simp [r5BadPiece,he]
  simp only [r5BadPiece,badS,ite_eq_left hc.1,ite_eq_right hc.2,ite_eq_left hc,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  let W := r4ZeroTerm ell (fun n => (A n:ℂ)) d
  let S := r5S L (q*d) m
  trans (weight M m:ℂ) * ((W x * S x) * star (W y * S y))
  · simp only [W,S,star_mul]; ring
  · unfold W S
    rw [bad_term_sharp _ _ _ _ _ _ _ _ _ _ _ hx,bad_term_sharp _ _ _ _ _ _ _ _ _ _ _ hy]
    split_ifs <;> simp_all [hc.1,hc.2]

variable {H L k D N R q d e M P J Q a : ℕ} {A B : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}

theorem jt_bad_s_point (h : R5BadScale (2^k) N Q D R a)
    (hp : Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hell : RightUnits L ell) (hLH : L ≤ 2^k)
    (hqd : L.Coprime (q*d))
    (hℓ : R4Lambda J D R (2^k) ell) (hq : q ∈ r4Band Q) (hd : d ∈ r4Ds (2^k) D)
    (he : e ∈ r4Aux (2^k) N) (hc : (q*d).Coprime e) :
    ‖r5Pairs (2^k) N R q d e A ell (badS L M (q*d))‖ ≤
    (4*N/(r5Y (2^k) N Q D:ℝ)*((Real.log ((2^k:ℕ):ℝ))^a)⁻¹) *
      ∑ m ∈ r5MS M, ∑ n ∈ r5BadNDiv L N (q*d) m A, r5BadU L J m A n ^ 2 := by
  rw [bad_s_expand,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (GReal_mem_unit _).2).trans
    (jt_bad_s_mass h hp hA hell hLH hqd hℓ hq hd he hc hm)

private theorem jt_bad_pay {M N Q D E H L : ℝ} (_hM : 0 ≤ M) (hN : 0 ≤ N)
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

theorem jt_bad_s_sum (h : R5BadScale (2^k) N Q D R a)
    (hp : Physical (2^k) P M N B A)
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
      jt_bad_s_point h hp hA hell hLH (hqL.mul_right hdL) hℓ hq hd (mem_filter.mp he).1 (mem_filter.mp he).2).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_assoc (2*(E:ℝ))]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_filter_le _ _).trans (r5_bad_aux_card H N))
      (mul_nonneg hC (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  · have hsum := (jt_bad_qd_sum hp hA Q D J).trans
      (mul_le_mul_of_nonneg_left (jt_bad_shift_moment hp hA hLH J hl) (by positivity))
    refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*(E:ℝ)*C)).trans ?_
    unfold C r5Y
    rw [Nat.cast_mul,Nat.cast_mul]
    exact jt_bad_pay (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) (by positivity)
      (by positivity) hl₀ (r5BadSPow J) P a hp.lower


/-- The new shoulder is pointwise smaller. This allows us to reuse the
old zero-mode estimate even when the inner products have complex signs. -/
theorem mass_le : mass ≤ r5Integral := by
  have hg : HasCompactSupport GReal :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc GReal_support
  have hr : HasCompactSupport r5DispersionTest :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc r5DispersionTest_support
  refine integral_mono (GReal_contDiff.continuous.integrable_of_hasCompactSupport hg)
    (r5DispersionTest_contDiff.continuous.integrable_of_hasCompactSupport hr) fun x => ?_
  unfold GReal r5DispersionTest
  refine mul_le_mul_of_nonneg_left ?_ (Real.smoothTransition.nonneg _)
  rcases le_total x 2 with hx | hx
  · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 5-2*x)]
    exact Real.smoothTransition.le_one _
  exact Real.smoothTransition.monotone (by linarith)

theorem bad_zero_le (H M N R q d e : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    ‖r5Pairs H N R q d e A ell (badZ M (q*d))‖ ≤
    ‖r5Pairs H N R q d e A ell (r5BadZ M (q*d))‖ := by
  let l := q*d
  let Z (z : ℝ) (x y : ℕ × ℕ) : ℂ :=
    if r5IsGood x y then 0 else if x.1 % l=y.1 % l then (z:ℂ)*M/(l:ℂ) else 0
  have fac (z : ℝ) : r5Pairs H N R q d e A ell (Z z) =
      (z:ℂ) * r5Pairs H N R q d e A ell (Z 1) := by
    simp only [r5Pairs,Z,mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    split_ifs <;> push_cast <;> ring
  change ‖r5Pairs H N R q d e A ell (Z mass)‖ ≤ ‖r5Pairs H N R q d e A ell (Z r5Integral)‖
  rw [fac,fac r5Integral,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg mass_nonneg,abs_of_nonneg r5_integral_nonneg]
  exact mul_le_mul_of_nonneg_right mass_le (norm_nonneg _)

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
  have h : badJJ L M (q*d) = fun x y => badS L M (q*d) x y - badZ M (q*d) x y := by
    funext x y
    unfold badJJ badS badZ jj
    split <;> simp
  rw [h,← r5_pairs_sub]
  exact (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans
    (add_le_add le_rfl (bad_zero_le _ _ _ _ _ _ _ _ _)))

variable {K : Contract}

theorem adjusted_bad_s : AdaptedBound K badSCost := by
  intro J P a
  let b := P+8+r5BadSPow J
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (jt_bad_scale (b+(a+1))),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop 384]
      with k hu hl H L _ _ hLH M N B A hp hA hfit Q D R hs _ ell hℓ hell _
  have h := hu P M N Q D R B A hp hs
  have hQ := h.hQ
  have hD := h.hD
  have hL : 0 < Real.log H := zero_lt_two.trans_le h.hL
  have hL' : 384 ≤ Real.log H := hl
  refine (jt_bad_s_sum h hp hA hell hLH hℓ ((by norm_num : (6:ℝ) ≤ 384).trans hL')).trans
    (le_trans (le_of_eq ?_) (r5_pay (H := H) M N Q D a hL' hL))
  change 384*((M:ℝ)*N^2/((Q:ℝ)*D))*(Real.log H)^b*((Real.log H)^(b+(a+1)))⁻¹ =
    384*((M:ℝ)*N^2/((Q:ℝ)*D*(Real.log H)^(a+1)))
  rw [pow_add (Real.log H) b (a+1)]
  field_simp

theorem adjusted_bad : AdaptedBound K badCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [adjusted_bad_s (K:=K) J P (a+1),jt_z_bound J P (a+1),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop 2]
      with k hs hz hl H L hE hL hLH M N B A hp hA hfit Q D R h hR ell he hell hshape
  have hl' : 2 ≤ Real.log H := hl
  refine (bad_cost_split _ _ _ _ _ _ _ _ _).trans
    ((add_le_add (hs L hE hL hLH M N B A hp hA hfit Q D R h hR ell he hell hshape)
      (hz M N B A hp Q D R h ell he)).trans ?_)
  rw [← two_mul]
  exact r5_pay M N Q D a hl' (by linarith)

end BB.Move
end

end

/- MoveExpansion -/
section

/-!
The four terms of the Gram expansion.

Adapted from Goldbach-Proofs, Apache-2.0, revision
64cc7901a8629e7d3865e45143b165b6924d9e6c. Source modules:
Dyadic2kLitHighModulusGhClosure.Part012 and Part017,
PortWangSieveS1BaseCountLowerPremise.MotionEstimates.
Original dispersion estimates by logtrusoul. Here the right
transition has length 1/1000 and all costs refer to this same test.
-/

open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus
open JointTenth.Variance (Physical Scale Mixed Budget work)
open scoped Classical

noncomputable section
namespace BB.Move

theorem mean_pair (H M N R q d e : ℕ) (hc : (q*d).Coprime e)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    (mass:ℂ) * M *
      (r4ZeroPair (q*d) e (Ioc N (2*N)) (r4ZeroU H R ell (fun n => (A n:ℂ)) q d e) /
        ((q:ℂ)*d)) =
      r5Pairs H N R q d e A ell (meanTerm M (q*d)) := by
  rw [r4_zero_expand_pair H N R q d e hc]
  simp only [r5Pairs,meanTerm,r4ZeroKernel,sum_div,mul_sum,Nat.cast_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

theorem pp_identity {M l : ℕ} (hl : 0 < l) :
    (ppErr M l:ℂ) =
    (∑ m ∈ r5MS M, (weight M m:ℂ) * (r5P l m * star (r5P l m))) -
    (mass:ℂ)*M/(l:ℂ)*(l.totient:ℂ)⁻¹ := by
  have ht : (l.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hl).ne'
  have hl' : (l:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [ppErr,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_sub,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,sub_div,sum_div]
  congr 1
  · refine sum_congr rfl fun m _ => ?_
    unfold r5P
    split <;> simp; ring
  · field_simp

theorem identity {H M l : ℕ} (hl : 0 < l) (x y : ℕ × ℕ) :
    gram H M l x y - meanTerm M l x y =
    goodJJ H M l x y + badJJ H M l x y + mixedTerm H M l x +
      star (mixedTerm H M l y) + (ppErr M l:ℂ) := by
  have h : goodJJ H M l x y + badJJ H M l x y = jj H M l x y := by
    unfold goodJJ badJJ; split <;> simp
  rw [h,pp_identity hl]
  unfold gram meanTerm jj mixedTerm
  simp only [Complex.star_def,Complex.conj_ofReal,map_natCast,map_inv₀,map_mul,map_div₀,
    map_sub,map_sum,starRingEnd_self_apply,mul_sub,sub_mul,sum_sub_distrib,
    show ∀ m, starRingEnd ℂ (r5S H l m y) * r5P l m = r5P l m * starRingEnd ℂ (r5S H l m y) from fun _ => mul_comm _ _]
  split <;> ring

def moveSmoothBlock (H L M N R q d e : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  ∑ m ∈ r5MS M, weight M m * ∑ u ∈ range e, ‖moveInner5 H L N R A ell e u m q d‖^2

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
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f := fun m => weight M m *
      ∑ u ∈ range e, ‖moveInner5 H L N R A ell e u m q d‖^2)
      (fun m _ _ => mul_nonneg (weight_nonneg M m) (sum_nonneg fun _ _ => sq_nonneg _)))
    exact le_of_eq (sum_congr rfl fun m hm => by rw [weight_one hm,one_mul])
  · rename_i hn
    have h (r : ℕ) : ¬(q*d*r).Coprime e := fun hc => hn (Nat.coprime_mul_iff_left.mp hc).1
    simp [moveInner5,h]

def moveRemainder (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSmooth H L M N Q D R A ell -
    mass * M * moveZeroMain H L N Q D R ell (fun n => (A n:ℂ))

theorem move_gram (H L M N R q d e : ℕ) (he : 0 < e)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (hl : Nat.Coprime L (q*d)) (hright : RightUnits L ell) :
    (moveSmoothBlock H L M N R q d e A ell:ℂ) =
    r5Pairs H N R q d e A ell (gram L M (q*d)) := by
  unfold moveSmoothBlock
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,move_inner_coords H L N R q d _ e _ A ell hl hright]
  unfold r5Pairs gram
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
    moveSmoothBlock H L M N R q d e A ell - mass * M *
      ((r4ZeroPair (q*d) e (Ioc N (2*N)) (r4ZeroU H R ell (fun n => (A n:ℂ)) q d e)).re /
        ((q:ℝ)*d)) =
    (F (goodJJ L M (q*d))).re + (F (badJJ L M (q*d))).re +
      2 * (F (fun x _ => mixedTerm L M (q*d) x)).re +
      (F (fun _ _ => (ppErr M (q*d):ℂ))).re := by
  let F := r5Pairs H N R q d e A ell
  let G := mixedTerm L M (q*d)
  have hEq : F (gram L M (q*d)) - F (meanTerm M (q*d)) =
      F (goodJJ L M (q*d)) + F (badJJ L M (q*d)) +
      F (fun x _ => G x) + star (F (fun x _ => G x)) +
      F (fun _ _ => (ppErr M (q*d):ℂ)) := by
    dsimp only [F,G]
    rw [r5_pairs_sub,← r5_pairs_adj]
    simp only [identity (Nat.mul_pos hq.pos hd.pos),r5_pairs_add]
  unfold F at hEq
  rw [← move_gram H L M N R q d e he A ell hl hright,← mean_pair H M N R q d e hc] at hEq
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

end BB.Move
end

end

/- MoveFinal -/
section

/-!
The moving-residue estimate conditional on the separated good term.

Adapted from Goldbach-Proofs, Apache-2.0, revision
64cc7901a8629e7d3865e45143b165b6924d9e6c. Source modules:
PortWangSieveS1BaseCountLowerPremise.MotionEstimates,
RoughSemiprimeJointTenth.MovingResidue and WeakChenLi2026S2SieveLower.MovingResidue.
Original dispersion estimates by logtrusoul. Here the right
transition has length 1/1000 and all costs refer to this same test.
-/

open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus
open JointTenth.Variance (Physical Scale Mixed Budget work)
open scoped Classical

noncomputable section
namespace BB.Move

open JointTenth.Variance (jt_replacement jt_outer_bound)
open private FIGold.move_form_rows FIGold.move_average_eq
  from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates

theorem good {K : Contract} (hpay : GoodPay K) : AdaptedBound K goodCost := by
  intro J P a
  filter_upwards [hpay J a] with k hg H L _ hl hu M N B A hp hA hfit Q D R hs _ ell hℓ ht h
  obtain rfl : D = 1 := hs.one
  exact hg L M N Q R A ell hl hu ht hℓ hp.shortWeight hA hfit h

theorem adjusted_sum {K : Contract} (hj : AdaptedBound K goodCost) (hb : AdaptedBound K badCost)
    (hm : AdaptedBound K mixedCost) (hp : AdaptedBound K ppCost) : AdaptedBound K moveRemainder := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hj J P (a+1),hb J P (a+1),hm J P (a+1),hp J P (a+1),
    hlog.eventually_ge_atTop 5] with k h₁ h₂ h₃ h₄ hl
  dsimp only
  intro L hL hH hLH M N B A hw hA hfit Q D R hs hr ell he hright hshape
  have hl' : 5 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  have ht' := r5_pay M N Q D a hl' (by linarith)
  rw [move_expansion _ _ _ _ _ _ _ _ _ hright]
  linarith only [h₁ L hL hH hLH M N B A hw hA hfit Q D R hs hr ell he hright hshape,
    h₂ L hL hH hLH M N B A hw hA hfit Q D R hs hr ell he hright hshape,
    h₃ L hL hH hLH M N B A hw hA hfit Q D R hs hr ell he hright hshape,
    h₄ L hL hH hLH M N B A hw hA hfit Q D R hs hr ell he hright hshape, ht']

theorem variance {K : Contract} (hpay : GoodPay K) (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
      ∀ (M N : ℕ) (B A : ℕ → ℝ), Physical H P M N B A → ShortUnits L A → (∀ n, A n ≠ 0 → 2002*M*n ≤ 1000*L) →
      Budget J (a+1) H N A → ∀ Q D R : ℕ, Scale H N Q D R →
      Mixed H M Q D R → ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell → RightUnits L ell →
      K H J M N Q R ell →
      moveVariance H L M N Q D R A ell ≤ r4V0 H M N Q D a := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  have h := adjusted_sum (good hpay) adjusted_bad adjusted_mix adjusted_pp
  filter_upwards [h J P (a+1), ht.eventually (jt_replacement J (a+1)),
    hlog.eventually_ge_atTop (4+2*mass)] with k hb he hl
  dsimp only
  intro L hL hlo hup M N B A hp ht' hfit ha Q D R hs hr ell hℓ hu' hshape
  let H : ℕ := 2^k
  have hI := mass_nonneg
  have hu := hb L hL hlo hup M N B A hp ht' hfit Q D R hs hr ell hℓ hu' hshape
  unfold moveRemainder at hu
  have hm := move_smooth H L M N Q D R A ell
  have hv := he _ _ _ _ _ _ _ _ _ hp hs hℓ
  have hl' : 4+2*mass ≤ Real.log H := hl
  have hl₀ : 2 ≤ Real.log H := by linarith
  have h₀ := (move_zero_main_le H L N Q D R ell (fun n => (A n : ℂ))).trans
    (r4_zero_sum_finite hl₀ hs.qpos hs.dpos hℓ hs.rpos hs.cap hs.width ha)
  have h₁ : mass * M * moveZeroMain H L N Q D R ell (fun n => (A n:ℂ)) ≤
      mass * r4V0 H M N Q D (a+1) := by
    exact (mul_le_mul_of_nonneg_left h₀ (show 0 ≤ mass * M by positivity)).trans_eq
      (by unfold r4V0; ring)
  have ht'' := r5_pay M N Q D a hl' (by linarith)
  refine (move_split _ _ _ _ _ _ _ _ _).trans ?_
  unfold H at *
  linarith only [hu,hm,hv,h₁,ht'']

theorem distributed {K : Contract} (hpay : GoodPay K) (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
      ∀ (M N : ℕ) (B A : ℕ → ℝ), Physical H P M N B A → Inside L B A →
      ShortUnits L A → (∀ n, A n ≠ 0 → 2002*M*n ≤ 1000*L) → Budget J (work J a+1) H N A →
      ∀ Q D R : ℕ, Scale H N Q D R → Mixed H M Q D R →
      ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D H γ → R4Lambda J D R H ell → RightUnits L ell →
      K H J M N Q R ell →
      ‖moveForm H L Q D R γ ell (r4Rect L M N B A)‖ ≤ (H:ℝ)/(Real.log H)^a := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [variance hpay J P (work J a),ht.eventually (jt_outer_bound J),
    hlog.eventually_ge_atTop 2] with k hv hc hl
  intro H L hL hlo hup M N B A hp hi hu hfit ha Q D R hs hr γ ell hg hℓ hut hshape
  have hl' : 2 ≤ Real.log H := hl
  have hl₀ : 0 < Real.log H := by linarith
  have hq := hs.qpos
  have hd := hs.dpos
  have ht : moveAverage H L M N Q D R B A γ ell =
      moveForm H L Q D R γ ell (r4Rect L M N B A) := by
    rw [FIGold.move_form_rows hi,FIGold.move_average_eq hi]
    simp [r4Aux,hs.smallE]
  rw [← ht]
  refine le_trans ?_ (half_le_self (by positivity : 0 ≤ (H:ℝ)/(Real.log H)^a))
  apply le_of_sq_le_sq _ (by positivity)
  refine (move_cauchy _ _ _ _ _ _ _ _ _ _ _).trans ?_
  refine (mul_le_mul (hc P M N Q D R B A γ hp hs hg)
    (hv L hL hlo hup M N B A hp hu hfit ha Q D R hs hr ell hℓ hut hshape)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  exact r4_absorb (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hp.upper) hl' _ _

end BB.Move
end

end
