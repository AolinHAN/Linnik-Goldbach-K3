import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Coordinates
import Conjectures.Goldbach.RoughSemiprimeJointTenth.MovingResidue

/- MoveDefs -/
section

/-!
A short right shoulder for the moving-residue variance.

Adapted from Goldbach-Proofs, Apache-2.0, revision
64cc7901a8629e7d3865e45143b165b6924d9e6c. Source modules:
Dyadic2kLitHighModulusGhClosure.Part012,
PortWangSieveS1BaseCountLowerPremise.ArithmeticSums.
Original dispersion estimates by logtrusoul. Here the right
transition has length 1/1000 and all costs refer to this same test.
-/

open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus
open JointTenth.Variance (Physical Scale Mixed Budget work)
open scoped Classical

noncomputable section
namespace BB.Move

open scoped ContDiff SchwartzMap FourierTransform
open MeasureTheory

section
open Set
def GReal (x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x - 1) * Real.smoothTransition (2001 - 1000 * x)

theorem GReal_mem_unit (x : ℝ) : GReal x ∈ Set.Icc 0 1 := by
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩

theorem GReal_eq_one {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) : GReal x = 1 := by
  rw [GReal, Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hx.2]), one_mul]

theorem GReal_support : Function.support GReal ⊆ Icc (1 / 2 : ℝ) (2001 / 1000) := by
  intro x hx
  constructor
  · by_contra! h
    exact hx (by rw [GReal, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * x - 1 ≤ 0), zero_mul])
  · by_contra! h
    exact hx (by rw [GReal, Real.smoothTransition.zero_of_nonpos (by linarith : 2001 - 1000 * x ≤ 0), mul_zero])

theorem GReal_contDiff : ContDiff ℝ ∞ GReal :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))

def G : 𝓢(ℝ, ℂ) :=
  (show HasCompactSupport (fun x => (GReal x : ℂ)) from
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun _ hx => GReal_support (fun h => hx (by simp [h])))).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp GReal_contDiff)

theorem G_apply (x : ℝ) :
    G x = (GReal x : ℂ) := rfl

end

def weight (M m : ℕ) := GReal ((m:ℝ)/M)

theorem weight_nonneg (M m : ℕ) : 0 ≤ weight M m := (GReal_mem_unit _).1

theorem weight_one {M m : ℕ} (hm : m ∈ r4MS M) : weight M m = 1 := by
  obtain ⟨hu,hv⟩ := mem_Ioc.mp (mem_filter.mp hm).1
  have hp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  exact GReal_eq_one ⟨(one_le_div hp).mpr (by exact_mod_cast hu.le),
    (div_le_iff₀ hp).mpr (by exact_mod_cast hv)⟩

theorem G_support : Function.support G ⊆ Set.Icc (1/2:ℝ) (2001/1000) :=
  fun _ hx => GReal_support (fun h => hx (by simp [G_apply, h]))

theorem sample_support {M : ℕ} (hM : 0 < M) (m : ℤ)
    (h : G ((m:ℝ)/M) ≠ 0) : ∃ b ∈ r5MS M, m = b := by
  have hm : GReal ((m:ℝ)/M) ≠ 0 := fun he => h (by rw [G_apply,
    he,Complex.ofReal_zero])
  obtain ⟨hl,hu⟩ := GReal_support hm
  have hp : (0:ℝ) < M := by positivity
  have ha : (0:ℝ) < m := by linarith [(le_div_iff₀ hp).mp hl]
  have hb : (m:ℝ) ≤ 3*M := by linarith [(div_le_iff₀ hp).mp hu]
  have h₁ : (0:ℤ) < m := by exact_mod_cast ha
  have h₂ : m ≤ 3*(M:ℤ) := by exact_mod_cast hb
  exact ⟨m.toNat,mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩

def mass : ℝ := ∫ x : ℝ, GReal x

theorem mass_nonneg : 0 ≤ mass :=
  integral_nonneg (fun x => (GReal_mem_unit x).1)

theorem fourier_zero :
    𝓕 (G : ℝ → ℂ) 0 = (mass:ℂ) := by
  rw [Real.fourier_eq]
  simp [G_apply,mass,integral_complex_ofReal]

def gram (H M l : ℕ) (x y : ℕ × ℕ) : ℂ :=
  ∑ m ∈ r5MS M, (weight M m:ℂ) *
    ((r5S H l m x - r5P l m) * star (r5S H l m y - r5P l m))

def meanTerm (M l : ℕ) (x y : ℕ × ℕ) : ℂ :=
  ((mass:ℂ)*M/(l:ℂ)) *
    ((if x.1 % l=y.1 % l then (1:ℂ) else 0) - (l.totient:ℂ)⁻¹)

def ppErr (M l : ℕ) : ℝ :=
  ((∑ m ∈ r5MS M, if m.Coprime l then weight M m else 0) -
    (M:ℝ)*mass*l.totient/l)/(l.totient:ℝ)^2

def jj (H M l : ℕ) (x y : ℕ × ℕ) : ℂ :=
  (∑ m ∈ r5MS M, (weight M m:ℂ) * (r5S H l m x * star (r5S H l m y))) -
    (if x.1 % l=y.1 % l then (mass:ℂ)*M/(l:ℂ) else 0)

def goodJJ (H M l : ℕ) (x y : ℕ × ℕ) : ℂ := if r5IsGood x y then jj H M l x y else 0

def badJJ (H M l : ℕ) (x y : ℕ × ℕ) : ℂ := if r5IsGood x y then 0 else jj H M l x y

def mixedTerm (H M l : ℕ) (x : ℕ × ℕ) : ℂ :=
  (mass:ℂ)*M/(l:ℂ)*(l.totient:ℂ)⁻¹ -
    ∑ m ∈ r5MS M, (weight M m:ℂ) * (r5S H l m x * star (r5P l m))

def goodCost (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSum H L N Q D (fun q d e => (r5Pairs H N R q d e A ell (goodJJ L M (q*d))).re)

def ppCost (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSum H L N Q D (fun q d e =>
    (r5Pairs H N R q d e A ell (fun _ _ => (ppErr M (q*d):ℂ))).re)

def badCost (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSum H L N Q D (fun q d e =>
    (r5Pairs H N R q d e A ell (badJJ L M (q*d))).re)

def mixedCost (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSum H L N Q D (fun q d e =>
    (r5Pairs H N R q d e A ell (fun x _ => mixedTerm L M (q*d) x)).re)

abbrev Contract := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℂ) → Prop

def GoodPay (K : Contract) : Prop :=
  ∀ J a : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2:ℕ)^k
      ∀ (L M N Q R : ℕ) (α : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
      H ≤ 2*L → L ≤ H → RightUnits L ell → R4Lambda J 1 R H ell →
      (∀ n : ℕ, |α n| ≤ (Real.log H*(n.divisors.card:ℝ))^4) →
      ShortUnits L α → (∀ n, α n ≠ 0 → 2002*M*n ≤ 1000*L) →
      K H J M N Q R ell →
      goodCost H L M N Q 1 R α ell ≤ r4V0 H M N Q 1 a

end BB.Move
end

end

/- MoveSigned -/
section

/-!
Coordinate expansion of the good term for the fixed short test.

Adapted from Goldbach-Proofs, Apache-2.0, revision
64cc7901a8629e7d3865e45143b165b6924d9e6c. Source modules:
Dyadic2kLitHighModulusGhClosure.Part015,
PortWangSieveS1BaseCountLowerPremise.LongFactors and Coordinates.
Original dispersion estimates by logtrusoul. Here the right
transition has length 1/1000 and all costs refer to this same test.
-/

open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus
open JointTenth.Variance (Physical Scale Mixed Budget work)
open scoped Classical

noncomputable section
namespace BB.Move

def jTerm (H M d : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (z : R5JPoint) :=
  r4ZeroTerm ell (fun n => (A n:ℂ)) d z.2.1 *
    star (r4ZeroTerm ell (fun n => (A n:ℂ)) d z.2.2) * jj H M (z.1*d) z.2.1 z.2.2

theorem pairs_jj (H L M N R d e : ℕ) (J : Finset ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    (∑ q ∈ J, r5Pairs H N R q d e A ell (goodJJ L M (q*d))) =
      ∑ z ∈ r5JPoints H N R d e J, jTerm L M d A ell z := by
  simp only [r5JPoints, sum_filter, sum_product]
  refine sum_congr rfl fun q _ => ?_
  rw [r5Pairs]
  have h (F : ℕ × ℕ → ℂ) : (∑ x ∈ r4ZeroCoords H N R q d e, F x) =
      ∑ x ∈ Ioc N (2*N) ×ˢ r4Rs H R, if x ∈ r4ZeroCoords H N R q d e then F x else 0 := by
    rw [← sum_filter]
    congr 1
    ext x
    simp [r4ZeroCoords]
  simp_rw [h]
  simp only [sum_product, goodJJ, jTerm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun r _ => ?_
  split
  · rename_i hx
    refine sum_congr rfl fun b _ => sum_congr rfl fun w _ => ?_
    split_ifs <;> first | rfl | tauto | simp only [mul_zero]
  · rename_i hx
    simp [hx]

variable {H M d e : ℕ}

theorem jj_unfold (he : 0 < e) (u : R5Pair) (r : ℕ × ℕ)
    (h₁ : 0 < r.1) (h₂ : 0 < u.w*r.2) :
    jj H M (u.q*d) (u.n,r.1) (u.b,u.w*r.2) =
      (r.1:ℂ)*(↑(u.w*r.2:ℕ):ℂ) * (r5Sharp H d e he (r5MS M) G
        M (u.outer d e) r -
        if u.n ≡ u.b [MOD u.q*d] then r5Zero d G M (u.outer d e) r else 0)
    := by
  rw [jj, mul_sub]
  congr 1
  · rw [r5Sharp,mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [r5_S_eq H e u.q d m he,r5_S_eq H e u.q d m he,star_mul,star_natCast]
    simp only [R5Pair.outer,G_apply,weight]
    ring
  · simp only [Nat.ModEq,r5Zero,R5Pair.outer,fourier_zero]
    split_ifs <;> try simp only [mul_zero]
    have h1 : (r.1:ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
    have h2 : ((u.w*r.2:ℕ):ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [div_mul_eq_div_div,div_mul_eq_div_div]
    field_simp

def jResidual (H M d e : ℕ) (he : 0 < e) (S : Finset R3Outer)
    (P : Finset (ℕ × ℕ)) (a : R5Pair → ℂ) (c : ℕ × ℕ → ℂ) :=
  r5Paired S P a c (r5Sharp H d e he (r5MS M) G M) -
    r5Paired S P a c (r5Zero d G M)

theorem residual_split (he : 0 < e) (S : Finset R5Pair)
    (P : Finset (ℕ × ℕ)) (a : R5Pair → ℂ) (c : ℕ × ℕ → ℂ) :
    (∑ u ∈ r5Good d S, a u * ∑ r ∈ r5Mask (u.outer d e) P, c r *
       (r5Sharp H d e he (r5MS M) G M (u.outer d e) r -
        r5Zero d G M (u.outer d e) r)) =
      jResidual H M d e he (r5Branch d e S 1) P a c +
      jResidual H M d e he (r5Branch d e S (-1)) P a c := by
  let f (_ : ℤ) (p : R3Outer) := a p.original * ∑ r ∈ r5Mask p P, c r *
       (r5Sharp H d e he (r5MS M) G M p r -
        r5Zero d G M p r)
  refine (r5_branch_split d e S f).trans ?_
  simp only [jResidual,r5Paired,f,mul_sub,sum_sub_distrib]

open WangS1.Phase WangS1.Phase.Block

variable {x : Block} {u : R5Pair} {r : ℕ × ℕ}

def base (x : Block) (z : R5JPoint) : ℂ :=
  r4ZeroTerm x.ell (fun n => (x.A n:ℂ)) x.d z.2.1 *
    star ((x.A z.2.2.1:ℂ) / (z.2.2.2:ℂ)) * jj x.L x.M (z.1*x.d) z.2.1 z.2.2

def value (x : Block) (z : Listed) :=
  base x z.1 * star (x.a z.2.1:ℂ) * star (x.b z.2.2:ℂ)

def item (x : Block) (z : Point) := value x (encode z)

theorem base_expand {z : R5JPoint} (hz : z ∈ x.raw) :
    jTerm x.L x.M x.d x.A x.ell z =
      ∑ wt ∈ x.ws ×ˢ x.ts,
        if x.ell x.d z.2.1.2 ≠ 0 ∧ wt.1*wt.2=z.2.2.2 then value x (z,wt) else 0 := by
  have hr := (mem_product.mp (mem_product.mp (mem_filter.mp hz).1).2).2
  have hs := (mem_product.mp hr).2
  by_cases h : x.ell x.d z.2.1.2 = 0
  · simp [jTerm,r4ZeroTerm,h]
  have hc : jTerm x.L x.M x.d x.A x.ell z = base x z * star (x.ell x.d z.2.2.2) := by
    simp only [jTerm,base,r4ZeroTerm,star_div₀,star_mul]
    ring
  rw [hc,split hs,star_sum,mul_sum,sum_filter]
  refine sum_congr rfl fun wt _ => ?_
  simp only [h,ne_eq,not_false_eq_true,true_and,value,star_mul]
  ring_nf

theorem reindex (x : Block) :
    (∑ q ∈ x.js, r5Pairs x.H x.N x.R q x.d x.e x.A x.ell (goodJJ x.L x.M (q*x.d))) =
    ∑ z ∈ x.dom, item x z *
      (if x.R ≤ z.1.w*z.2.2 ∧ z.1.w*z.2.2 < 2*x.R then 1 else 0) := by
  rw [pairs_jj]
  calc
    _ = ∑ z ∈ x.listed, value x z := by
      rw [listed, sum_filter, sum_product]
      exact sum_congr rfl fun _ hz => base_expand hz
    _ = ∑ z ∈ x.cut, item x z := by
      apply sum_bij' (fun z _ => decode z) (fun z _ => encode z)
      · exact fun z hz => (enc_cut _).mp (by rwa [encode_decode hz])
      · exact fun z hz => (enc_cut _).mpr hz
      · exact fun z hz => encode_decode hz
      · exact fun z _ => decode_encode z
      · intro z hz
        rw [item,encode_decode hz]
    _ = _ := by simp [cut,sum_filter,mul_ite]

def residual (x : Block) (g b : ℕ → ℂ) (t : ℤ) :=
  jResidual x.L x.M x.d x.e x.he (x.branch t) x.right (x.outer g) (x.inner b)

theorem item_eq (hu : u ∈ x.left) (hr : r ∈ x.right) (g b : ℕ → ℂ) :
    item x (u,r) * g u.w * b r.2 =
    x.outer g u * x.inner b r *
      (r5Sharp x.L x.d x.e x.he (r5MS x.M) G x.M (u.outer x.d x.e) r -
        if u.n ≡ u.b [MOD u.q*x.d] then
          r5Zero x.d G x.M (u.outer x.d x.e) r else 0) := by
  have hw := (left_iff.mp hu).1.2.2.2
  obtain ⟨hr₁,hr₂⟩ := (right_iff.mp hr).1
  have h₁ := (mem_filter.mp (mem_filter.mp hr₁).1).2.1.pos
  have h₂ := Nat.mul_pos (mem_filter.mp hw).2.2.1.pos (mem_filter.mp hr₂).2.2.1.pos
  have h1 : (r.1:ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  have h2 : ((u.w*r.2:ℕ):ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
  simp only [item,value,encode,base,r5Forget,r4ZeroTerm,jj_unfold x.he _ _ h₁ h₂,
    star_div₀,star_natCast,Block.outer,Block.inner]
  field_simp

theorem signed (x : Block) (g b : ℕ → ℂ) :
    (∑ z ∈ x.dom, item x z * g z.1.w * b z.2.2) =
    residual x g b 1 + residual x g b (-1) := by
  rw [sum_dom,residual,residual,branch,branch,← residual_split, r5Good,sum_filter]
  refine sum_congr rfl fun u hu => ?_
  by_cases hm : u.n ≡ u.b [MOD u.q*x.d]
  · rw [ite_eq_left hm,mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [item_eq hu (mem_filter.mp hr).1, ite_eq_left hm, mul_assoc (x.outer g u)]
  · rw [ite_eq_right hm]
    refine sum_eq_zero fun r hr => ?_
    have hr := (mem_filter.mp hr).1
    have hq := (mem_filter.mp (left_iff.mp hu).1.1).2
    have hd : x.L.Coprime (u.q*x.d) := by rw [x.hd,mul_one]; exact hq
    have h₁ := x.units _ _ (right_iff.mp hr).2.2.2.2
    have h₂ := (mem_filter.mp (right_iff.mp hr).1.2).2.2.2.1
    have hz : r5Sharp x.L x.d x.e x.he (r5MS x.M) G x.M
        (u.outer x.d x.e) r = 0 := by
      by_contra h
      exact hm (r5_sharp_guard x.he _ _ _ u r hd h₁ h₂ h).1
    simp only [item_eq hu hr,ite_eq_right hm,hz,sub_zero,mul_zero]

end BB.Move
end

end
