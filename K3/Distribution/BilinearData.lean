import K3.Distribution.ModulusDistribution
import K3.Distribution.PrimeWindows
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMediumRect

/-! # The short interval and the single block in (A.5)–(A.6)

For this estimate h and Q vary independently of the ambient prime
interval. Only the signed shift, its representative and the class
modulus are used. The auxiliary modulus weight is zero. -/

noncomputable section
open Finset Filter Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight save keep keep_ne)
open scoped Classical
namespace K3.Pair.Factors

variable {H h Q M U J R S Y c : ℕ} {f : ℕ → ℝ} {B : Weight}

def blockSite (H h Q : ℕ) : MR.Shell :=
  ⟨-(h:ℤ),negativeShift H h,H/4,H/2,1,0,Q,0⟩

@[simp] theorem block_shift (H h Q : ℕ) : (blockSite H h Q).L = h := by
  simp [MR.Shell.L,blockSite]

theorem block_site [z : R6Large H] (hH : 8 ≤ H) (hh : 0 < h)
    (hs : (h:ℝ) ≤ power H (1+0.30*r6η)) (Q : ℕ) : MR.Site r6η H (blockSite H h Q) := by
  have hp : 0 < H := by omega
  have hg : 2*h ≤ H^2 := by
    have t : R6Up H h (1+0.30*r6η) := ⟨by positivity,hs⟩
    have u := (r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times t
    have us := (u.raise (b:=2) (by norm_num [r6ι,r6η])).le
    rw [Real.rpow_two] at us
    exact_mod_cast us
  refine ⟨r6_ηpos,by norm_num [r6η],hH,le_rfl,le_rfl,?_,?_,?_,?_,(negativeShift_spec H h).1,
    negativeShift_mod H h,?_,le_rfl,Real.one_le_rpow z.large.le (by norm_num),?_,?_⟩
  · change H/4 < H/2
    omega
  · exact neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr hh.ne')
  · rw [block_shift]
    exact hs
  · rwa [MR.Shell.W,block_shift]
  · rw [block_shift]
    exact negativeShift_unit H h
  · exact z.large.le
  · simp [MR.Supported,blockSite]

/-- A_n before selecting the residue c. -/
def shortInterval (H h U Y : ℕ) (f : ℕ → ℝ) :=
  BB.Blocks.cut U Y (BB.Blocks.rough H (2*h) f)

theorem short_spec [R6Large H] (hl : 1 ≤ logn H) (sizes : Lengths H M U J R S)
    (hY : Y ≤ 2*U) (hf : R4Kind f) (h : ℕ) :
    BB.Blocks.Short H (2*h) U (shortInterval H h U Y f) (r4RoughCoefficient H f) := by
  have lo := (r6_mono (H:=H) sizes.left).trans_eq (r6_log_eq sizes.n)
  have hi := (r6_up (H:=H) sizes.n).raise (b:=0.4045) (by linarith only [sizes.right])
  obtain ⟨h₁,h₂,h₃⟩ := BB.Blocks.middle_range lo hi.le
  refine ⟨h₁,h₂,h₃,⟨Y,hY,?_⟩,fun n hn p hp => BB.Blocks.raw_avoids (keep_ne hn).2 hp,
    (BB.Blocks.rough_tame hl hf (2*h)).kept _⟩
  intro n
  simp only [shortInterval,BB.Blocks.cut_apply,BB.Blocks.rough,Wang2.Pack.clean_apply,hbMasked,
    BB.Blocks.raw_apply,r4RoughCoefficient,Nat.coprime_comm (m:=n)]
  split_ifs <;> simp

theorem Lengths.ordered [R6Large H] (h : Lengths H M U J R S) : U ≤ M := by
  have hb := (r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 64) le_rfl).power 4
  have ht := (r6_up (H:=H) h.n).raise h.right
  have hr := (((hb.times ht).times ht).raise (b:=1) (by norm_num [r6ι])).le
  rw [Real.rpow_one] at hr
  have hu : 64^4*U*U ≤ H := by exact_mod_cast hr
  have hv : 10000000*U*U ≤ H := le_trans
    (Nat.mul_le_mul_right U (Nat.mul_le_mul_right U (by decide))) hu
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_of_mul_le_mul_right (hv.trans h.lower) h.n) (by decide)

theorem block_rect [R6Large H] (hl : 10000 ≤ logn H) (sizes : Lengths H M U J R S)
    {A : Weight} (ha : BB.Blocks.Short H (2*h) U A (r4RoughCoefficient H f))
    (hb : ∀ m, B m ≠ 0 → m ∈ Ioc M (2*M))
    (hb' : ∀ m, |B m| ≤ (logn H*(m.divisors.card:ℝ))^7)
    (hi : ∀ n m, shortClass Q c A n ≠ 0 → B m ≠ 0 → m*n < H) :
    MR.Rect H M U (blockSite H h Q) B (shortClass Q c A) := by
  have hp : 1 ≤ logn H := by linarith
  have hs (n) : |shortClass Q c A n| ≤ logn H :=
    (keep_abs _ _ _).trans (ha.weights n)
  refine ⟨⟨ha.min,sizes.ordered,?_,sizes.upper,?_,hb,?_,hi,?_,hb',?_⟩,
    sizes.lower,sizes.left,sizes.right,?_,hs⟩
  · have ht : 10000000 ≤ 4*(logn H)^2 := by nlinarith
    apply (Nat.cast_le (α:=ℝ) |>.mpr sizes.lower).trans
    push_cast
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht
      (Nat.cast_nonneg M)) (Nat.cast_nonneg U)).trans_eq (by unfold logn; ring)
  · exact ((r6_up sizes.n).raise (by linarith only [sizes.right])).le
  · exact fun n hn => (ha.support n (keep_ne hn).2).1
  · exact fun n hn => ha.rough n (keep_ne hn).2
  · intro n
    by_cases hn : n = 0
    · subst n
      simp
    have ht : 1 ≤ (n.divisors.card:ℝ) := by
      exact_mod_cast card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn⟩
    have hz := le_mul_of_one_le_right (zero_le_one.trans hp) ht
    exact (hs n).trans (hz.trans (le_self_pow₀ (hp.trans hz) (by decide)))
  · rw [MR.Shell.W,block_shift]
    exact fun n hn => (ha.support n (keep_ne hn).2).2

end K3.Pair.Factors
end
