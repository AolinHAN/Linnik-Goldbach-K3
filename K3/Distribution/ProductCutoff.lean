import K3.Distribution.ModulusBlocks
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part006

/-! # Separating the cutoff on qrs in Appendix A

The length of the expansion is immaterial. Its coefficients have total
absolute value O(log N), uniformly over the three sets of integers. -/

noncomputable section
open Finset Goldbach.Dyadic2k.HighModulus
open scoped Classical
namespace K3.Pair.Factors

variable {N : ℕ} {X Y Z : Bag} {f : Test} {C : ℝ}

/-- Only the last two factors need to be real in the dispersion estimate. -/
def RealTest (X Y Z : Bag) (f : Test) (C : ℝ) : Prop :=
  ∀ (a : Test) (b c : ℕ → ℝ), Uniform X a → (∀ y ∈ Y, |b y| ≤ 1) →
    (∀ z ∈ Z, |c z| ≤ 1) → ‖trilinear X Y Z a (fun y => b y) (fun z => c z) f‖ ≤ C

theorem RealTest.complex (h : RealTest X Y Z f C) (a b c : Test)
    (ha : Uniform X a) (hb : Uniform Y b) (hc : Uniform Z c) :
    ‖trilinear X Y Z a b c f‖ ≤ 4*C := by
  let t := trilinear X Y Z a
  let re (g : Test) := fun n => (g n).re
  let im (g : Test) := fun n => (g n).im
  let lift (g : ℕ → ℝ) : Test := fun n => g n
  have bd (v : ℕ → ℝ) (hv : ∀ y ∈ Y, |v y| ≤ 1) : ‖t (lift v) c f‖ ≤ C+C := by
    have e : t (lift v) c f =
        t (lift v) (lift (re c)) f + t (lift v) (lift (im c)) f * Complex.I := by
      simp only [t,trilinear,sum_mul,← sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      simp only [lift,re,im]
      linear_combination -(a x * ↑(v y) * f (x*y*z)) * Complex.re_add_im (c z)
    rw [e]
    refine (norm_add_le ..).trans (add_le_add (h a v (re c) ha hv
      (fun z hz => (Complex.abs_re_le_norm _).trans (hc z hz))) ?_)
    rw [norm_mul,Complex.norm_I,mul_one]
    exact h a v (im c) ha hv (fun z hz => (Complex.abs_im_le_norm _).trans (hc z hz))
  have e : t b c f = t (lift (re b)) c f + t (lift (im b)) c f * Complex.I := by
    simp only [t,trilinear,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    simp only [lift,re,im]
    linear_combination -(a x * c z * f (x*y*z)) * Complex.re_add_im (b y)
  change ‖t b c f‖ ≤ _
  rw [e,show 4*C = C+C+(C+C) by ring]
  refine (norm_add_le ..).trans (add_le_add (bd (re b)
    (fun y hy => (Complex.abs_re_le_norm _).trans (hb y hy))) ?_)
  rw [norm_mul,Complex.norm_I,mul_one]
  exact bd (im b) (fun y hy => (Complex.abs_im_le_norm _).trans (hb y hy))

private theorem modulus_log {T : ℕ} (h : T ≤ N) (hn : 0 < N) (hl : 1 ≤ logn N) :
    4+2*Real.log (productCutoffModulus T 3 N) ≤ 100*logn N := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have ht : (↑(productCutoffModulus T 3 N):ℝ) ≤ 34*(N+1:ℝ)^2 := by
    exact_mod_cast productCutoffModulus_le (k:=3) h
  have hpos : (0:ℝ) < productCutoffModulus T 3 N := by unfold productCutoffModulus; positivity
  have h' := Real.log_le_log hpos (ht.trans
    (show 34*(N+1:ℝ)^2 ≤ 34*(2*(N:ℝ))^2 by gcongr; linarith))
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
      Real.log_mul (by norm_num) (by positivity)] at h'
  norm_num only [Nat.cast_ofNat] at h'
  unfold logn at *
  linarith only [hl,h',Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<34),
    Real.log_two_lt_d9]

theorem RealTest.sharp (h : RealTest X Y Z f C) (hn : 1 < N) (hl : 1 ≤ logn N)
    (hc : 0 ≤ C) (hx : X ⊆ Icc 1 N) (hy : Y ⊆ Icc 1 N) (hz : Z ⊆ Icc 1 N)
    (a b c : Test) (ha : Uniform X a) (hb : Uniform Y b) (hd : Uniform Z c) :
    ‖trilinear X Y Z a b c (high N f)‖ ≤ 400*logn N*C := by
  let T := ⌈switchLevel N⌉₊ - 1
  have hn' : 0 < N := by omega
  have hlt : 1 < ⌈switchLevel N⌉₊ := Nat.lt_ceil.mpr (by
    rw [Nat.cast_one]
    exact Real.one_lt_rpow (by exact_mod_cast hn) (by norm_num))
  have hT : 1 ≤ T := by unfold T; omega
  have hU : T ≤ N := (Nat.sub_le _ _).trans
    (Nat.ceil_le.mpr ((power_mono hn' (by norm_num : (0.4995:ℝ) ≤ 1)).trans_eq (power_one N)))
  let M := productCutoffModulus T 3 N
  have hM : 0 < M := by unfold M productCutoffModulus; positivity
  let : NeZero M := ⟨hM.ne'⟩
  have hi : productCutoffIndex T (Fintype.card (Fin 3)) + 1 < M := by
    simpa only [Fintype.card_fin] using productCutoffIndex_lt_modulus (k:=3) hT hU
  obtain ⟨w,hw,hex⟩ := productCutoff_fourier (ι:=Fin 3) hT hi
  let e (j : ZMod M) (x : ℕ) := Dyadic2k.RI.boxPhase j (productCutoffCoordinate T 3 x)
  have he (j : ZMod M) (x : ℕ) : ‖e j x‖ ≤ 1 := by
    simp [e, Dyadic2k.RI.boxPhase, ZMod.stdAddChar_apply]
  have low (x) (ix : x ∈ X) (y) (iy : y ∈ Y) (z) (iz : z ∈ Z) :
      (if x*y*z ≤ T then (1:ℂ) else 0) = ∑ j, w j * (e j x * e j y * e j z) := by
    let u : Fin 3 → ℕ := ![x,y,z]
    have hu (i) : 0 < u i := by
      fin_cases i
      · exact (mem_Icc.mp (hx ix)).1
      · exact (mem_Icc.mp (hy iy)).1
      · exact (mem_Icc.mp (hz iz)).1
    have hu' (i) : u i ≤ N := by
      fin_cases i
      · exact (mem_Icc.mp (hx ix)).2
      · exact (mem_Icc.mp (hy iy)).2
      · exact (mem_Icc.mp (hz iz)).2
    simpa [e,u,Fin.prod_univ_three,mul_assoc] using hex u hu (sum_productCutoffCoordinate_lt_modulus T N u hu')
  have twist (U : Bag) (u : Test) (hu : Uniform U u) (j : ZMod M) : Uniform U (u * e j) := by
    intro x ix
    rw [Pi.mul_apply,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (he j x)).trans (hu x ix)
  have eq : trilinear X Y Z a b c (high N f) = trilinear X Y Z a b c f -
      ∑ j, w j * trilinear X Y Z (a * e j) (b * e j) (c * e j) f := by
    simp only [trilinear,mul_sum,Pi.mul_apply]
    rw [sum_comm (s:=univ) (t:=X), ← sum_sub_distrib]
    refine sum_congr rfl fun x ix => ?_
    rw [sum_comm (s:=univ) (t:=Y), ← sum_sub_distrib]
    refine sum_congr rfl fun y iy => ?_
    rw [sum_comm (s:=univ) (t:=Z), ← sum_sub_distrib]
    refine sum_congr rfl fun z iz => ?_
    have hit : switchLevel N ≤ (↑(x*y*z:ℕ):ℝ) ↔ ¬ x*y*z ≤ T := by
      rw [← Nat.ceil_le]; unfold T; omega
    have u := congrArg (fun t : ℂ => a x * b y * c z * t * f (x*y*z)) (low x ix y iy z iz)
    simp only [mul_sum,sum_mul] at u
    unfold high
    simp only [hit]
    rw [show (∑ j, w j * (a x * e j x * (b y * e j y) * (c z * e j z) * f (x*y*z))) =
      a x*b y*c z * (if x*y*z ≤ T then (1:ℂ) else 0) * f (x*y*z) from
      (sum_congr rfl (fun _ _ => by ring)).trans u.symm]
    split_ifs <;> simp_all only [not_true_eq_false,not_false_eq_true,mul_zero,zero_mul,mul_one,sub_self,sub_zero]
  rw [eq]
  have hsum : ‖∑ j, w j * trilinear X Y Z (a * e j) (b * e j) (c * e j) f‖ ≤
      (3+2*Real.log M)*(4*C) := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity)))
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (h.complex _ _ _ (twist X a ha j) (twist Y b hb j) (twist Z c hd j)) (norm_nonneg _)
  refine (norm_sub_le ..).trans ((add_le_add (h.complex a b c ha hb hd) hsum).trans ?_)
  have hlog := mul_le_mul_of_nonneg_right (modulus_log hU hn' hl) hc
  unfold M
  linarith only [hlog]

end K3.Pair.Factors
end
