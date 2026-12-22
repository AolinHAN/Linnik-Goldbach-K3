import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part011
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part006

section

/-!
Three factors for the moving residue estimate in the lower sieve.
The small-prime factor is put on the left. This makes the smooth part of
the right factor trivial. The exponents depend on the shorter variable
in the Heath-Brown rectangle, not on the even residue.
-/

noncomputable section

namespace WangS1
open Finset Filter Goldbach.Dyadic2k.HighModulus

def level : ℝ := 10927 / 20000
def slack : ℝ := 1 / 5000
def span (ν : ℝ) := level - hbSplit ν
def freq (ν : ℝ) := level + span ν + ν - 1

structure Plan (ν : ℝ) where
  u : ℝ
  w : ℝ
  t : ℝ
  u₀ : 0 ≤ u
  w₀ : 0 ≤ w
  t₀ : 0 ≤ t
  split : w + t = span ν
  cap : u ≤ 9 / 100
  inside : u ≤ span ν
  costs : (u + w ≤ 1 - 2*ν - slack ∧
      2*freq ν + span ν - ν/2 + (ν - hbSplit ν) + slack ≤ u/2 + w) ∨
    (492/1000 ≤ ν ∧ w = 0 ∧ u = 0)

def HasPart (H : ℕ) (a b : ℝ) (r : ℕ) : Prop :=
  ∃ j ∈ r.divisors, (j : ℝ) ≤ (H : ℝ)^a ∧ ((r/j : ℕ) : ℝ) ≤ (H : ℝ)^b

def PrimeSupport (H : ℕ) (r : ℕ) :=
  0 < r ∧ roughMask (r3Primes H : Set ℕ) r = 1

def Shape (H J : ℕ) (ν : ℝ) (β : ℕ → ℝ) : Prop :=
  ∃ (p : Plan ν) (W T : ℕ → ℝ),
    (∀ n, |W n| ≤ (n.divisors.card : ℝ)^J ∧ |T n| ≤ (n.divisors.card : ℝ)^J) ∧
    (∀ n, W n ≠ 0 → PrimeSupport H n ∧ (n : ℝ) ≤ (H : ℝ)^p.w) ∧
    (∀ n, T n ≠ 0 → PrimeSupport H n ∧ (n : ℝ) ≤ (H : ℝ)^p.t) ∧
    (∀ a b, W a ≠ 0 → T b ≠ 0 → HasPart H p.u (span ν - p.u) (a*b)) ∧
    β = divisorConvolution W T

def APFactor (J k : ℕ) (ν : ℝ) (α β : ℕ → ℝ) : Prop :=
  let H : ℕ := 2 ^ k
  (∀ n : ℕ, |α n| ≤ (n.divisors.card : ℝ) ^ J ∧ |β n| ≤ (n.divisors.card : ℝ) ^ J) ∧
  (∀ n : ℕ, (⌊(H : ℝ) ^ hbSplit ν⌋₊ < n → α n = 0) ∧
    (⌊(H : ℝ) ^ span ν⌋₊ < n → β n = 0))

def InBox (A : ℕ) (W : ℕ → ℝ) : Prop :=
  ∀ n, W n ≠ 0 → A ≤ n ∧ n < 2*A

def DyadicShape (H J : ℕ) (ν : ℝ) (β : ℕ → ℝ) (A B : ℕ) : Prop :=
  ∃ (p : Plan ν) (W T : ℕ → ℝ),
    (∀ n, |W n| ≤ (n.divisors.card : ℝ)^J ∧ |T n| ≤ (n.divisors.card : ℝ)^J) ∧
    (∀ n, W n ≠ 0 → PrimeSupport H n ∧ (n : ℝ) ≤ (H : ℝ)^p.w) ∧
    (∀ n, T n ≠ 0 → PrimeSupport H n ∧ (n : ℝ) ≤ (H : ℝ)^p.t) ∧
    (∀ a b, W a ≠ 0 → T b ≠ 0 → HasPart H p.u (span ν - p.u) (a*b)) ∧
    InBox A W ∧ InBox B T ∧ β = divisorConvolution W T

def BoxShape (H J : ℕ) (ν : ℝ) (β : ℕ → ℝ) (R : ℕ) : Prop :=
  ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ A*B ≤ 2*R ∧ R ≤ 4*A*B ∧ DyadicShape H J ν β A B

def RightShape (H J D R : ℕ) (ν : ℝ) (ell : ℕ → ℕ → ℂ) : Prop :=
  ∃ β : ℕ → ℝ, BoxShape H J ν β R ∧
    ∀ d ∈ r4Ds H D, ∀ r ∈ r4Rs H R, ell d r = if d = 1 then (β r : ℂ) else 0

def Bins (H J : ℕ) (ν : ℝ) (β : ℕ → ℝ) : Prop :=
  ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ DyadicShape H J ν β A B

/-- The two outer weights have already absorbed the masks cutting out
the lower boundary of the interval of moduli. -/
def APWindow (J k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ ν : ℝ, 333/1000 ≤ ν → ν ≤ 1/2 →
    ∀ (G : ℕ → ℝ) (C : ℝ), 0 ≤ C →
    (∀ α β : ℕ → ℝ, APFactor J k ν α β → Bins (2^k) J ν β →
      ‖hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k)) G α
          (r3SmallBeta (2^k) β) 1 1‖ ≤ C) →
    |weightedError (highModuliAbove (49999/100000) k) c G| ≤
      (1 + (k : ℝ))^J * C

theorem level_lt : level < 14/25 := by norm_num [level]

theorem split_le {ν : ℝ} (h : ν ≤ 1/2) : hbSplit ν ≤ level := by
  unfold hbSplit level
  split <;> linarith

theorem span_nonneg {ν : ℝ} (h : ν ≤ 1/2) : 0 ≤ span ν :=
  sub_nonneg.mpr (split_le h)

theorem ordinary_factor {k J : ℕ} {ν : ℝ} {α β : ℕ → ℝ}
    (h : APFactor J k ν α β) : FactorPair J k (hbSplit ν) α β := by
  refine ⟨h.1, fun n => ⟨(h.2 n).1, fun hn => (h.2 n).2 ?_⟩⟩
  have hH : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast one_le_pow₀ (by decide : (1 : ℕ) ≤ 2)
  exact (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH
    (sub_le_sub_right level_lt.le _))).trans_lt hn

end WangS1

end
end

section

/-! The smooth coordinate vanishes outside the unit slice. -/
noncomputable section
namespace WangS1
open Finset Goldbach.Dyadic2k.HighModulus

theorem PrimeSupport.mul {H x y : ℕ} (hx : PrimeSupport H x) (hy : PrimeSupport H y) :
    PrimeSupport H (x*y) := by
  refine ⟨Nat.mul_pos hx.1 hy.1, ?_⟩
  have a := hx.2
  have b := hy.2
  rw [roughMask_apply] at a b ⊢
  split at a <;> [skip; norm_num at a]
  split at b <;> [skip; norm_num at b]
  rename_i ha hb
  refine ite_eq_left ⟨(Nat.mul_pos hx.1 hy.1).ne',fun p hp hd => ?_⟩
  rcases hp.dvd_mul.mp hd with h | h
  · exact ha.2 p hp h
  · exact hb.2 p hp h

theorem PrimeSupport.factor {H r : ℕ} (h : PrimeSupport H r) :
    r3S H r = 1 ∧ r3T H r = r := by
  have hs : smoothMask (r3Primes H : Set ℕ) 1 = 1 := by
    rw [smoothMask_apply]
    exact ite_eq_left ⟨one_ne_zero,fun _ hp hd => (hp.not_dvd_one hd).elim⟩
  simpa only [one_mul] using r3_factor_unique hs h.2

theorem DyadicShape.support {H J A B : ℕ} {ν : ℝ} {β : ℕ → ℝ}
    (h : DyadicShape H J ν β A B) {r : ℕ} (hr : β r ≠ 0) :
    PrimeSupport H r ∧ A*B ≤ r ∧ r < 4*A*B := by
  obtain ⟨_,W,T,_,hw,ht,_,ia,ib,rfl⟩ := h
  obtain ⟨m,hm,hn⟩ := exists_ne_zero_of_sum_ne_zero hr
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)
  have h₁ := left_ne_zero_of_mul hn
  have h₂ := right_ne_zero_of_mul hn
  have hx := (hw m h₁).1
  have hy := (ht _ h₂).1
  have ha := ia m h₁
  have hb := ib _ h₂
  have hu := Nat.mul_lt_mul_of_lt_of_lt ha.2 hb.2
  have ht' : 2*A*(2*B) = 4*A*B := by ring
  rw [he,ht'] at hu
  exact ⟨he ▸ hx.mul hy, (Nat.mul_le_mul ha.1 hb.1).trans_eq he, hu⟩

def unitTrim (L : ℕ) (W : ℕ → ℝ) (n : ℕ) : ℝ := if L.Coprime n then W n else 0

theorem unitTrim_convolution (L : ℕ) (W T : ℕ → ℝ) :
    unitTrim L (divisorConvolution W T) =
      divisorConvolution (unitTrim L W) (unitTrim L T) := by
  funext n
  simp only [unitTrim, divisorConvolution]
  have he (d : ℕ) (hd : d ∈ n.divisors) : L.Coprime n ↔ L.Coprime d ∧ L.Coprime (n/d) := by
    conv_lhs => rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    exact Nat.coprime_mul_iff_right
  by_cases h : L.Coprime n
  · rw [ite_eq_left h]
    refine sum_congr rfl fun d hd => ?_
    rw [ite_eq_left ((he d hd).mp h).1,ite_eq_left ((he d hd).mp h).2]
  · rw [ite_eq_right h]
    symm
    refine sum_eq_zero fun d hd => ?_
    by_cases hc : L.Coprime d
    · rw [ite_eq_right (show ¬ L.Coprime (n/d) from fun h' => h ((he d hd).mpr ⟨hc,h'⟩)),mul_zero]
    · rw [ite_eq_right hc,zero_mul]

theorem DyadicShape.unit_trim {H J A B : ℕ} {ν : ℝ} {β : ℕ → ℝ}
    (h : DyadicShape H J ν β A B) (L : ℕ) : DyadicShape H J ν (unitTrim L β) A B := by
  obtain ⟨p,W,T,hwt,hw,ht,hp,ia,ib,rfl⟩ := h
  have nz {g : ℕ → ℝ} {n : ℕ} (h : unitTrim L g n ≠ 0) : g n ≠ 0 := by
    intro he
    exact h (by simp [unitTrim,he])
  refine ⟨p, unitTrim L W, unitTrim L T, ?_, fun n hn => hw n (nz hn),
    fun n hn => ht n (nz hn), fun a b ha hb => hp a b (nz ha) (nz hb),
    fun n hn => ia n (nz hn), fun n hn => ib n (nz hn), unitTrim_convolution L W T⟩
  intro n
  by_cases hc : L.Coprime n
  · simpa only [unitTrim,ite_eq_left hc] using hwt n
  · simp only [unitTrim,ite_eq_right hc,abs_zero]
    exact ⟨by positivity,by positivity⟩

theorem BoxShape.right {H J D R : ℕ} {ν : ℝ} {β : ℕ → ℝ}
    (h : BoxShape H J ν β R) (L : ℕ) :
    RightShape H J D R ν (fun d r => if L.Coprime r then r4Λ β 1 d r else 0) := by
  obtain ⟨A,B,ha,hb,hlo,hhi,h⟩ := h
  refine ⟨unitTrim L β,⟨A,B,ha,hb,hlo,hhi,h.unit_trim L⟩,?_⟩
  intro d hd r hr
  by_cases ho : d = 1
  · subst d
    simp only [r4Λ,unitTrim,one_mul,Pi.one_apply,mul_one,ite_true]
    split <;> simp
  have hend : β (d*r) = 0 := by
    by_contra hn
    have he := (r3_factor_unique (mem_filter.mp hd).2.2 (mem_filter.mp hr).2).1
    exact ho (he.symm.trans (h.support hn).1.factor.1)
  simp [r4Λ,hend,ho]

theorem box_of_nonzero {k J Q D R : ℕ} {ν : ℝ} {α β G : ℕ → ℝ}
    (h : Bins (2^k) J ν β) (hn : r4Sum k (Q,D,R) G α β 1 1 ≠ 0) :
    BoxShape (2^k) J ν β R ∧ (R : ℝ) ≤ ((2^k : ℕ) : ℝ) ^ span ν := by
  have bnd {r : ℕ} (hr : β r ≠ 0) : (r : ℝ) ≤ ((2^k : ℕ) : ℝ) ^ span ν := by
    obtain ⟨_,_,_,_,p,W,T,_,hw,ht,_,_,_,rfl⟩ := h
    obtain ⟨d,hd,hnz⟩ := exists_ne_zero_of_sum_ne_zero hr
    have hh := mul_le_mul (hw _ (left_ne_zero_of_mul hnz)).2
      (ht _ (right_ne_zero_of_mul hnz)).2 (by positivity) (by positivity)
    rw [← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),
      ← Real.rpow_add (by positivity),p.split] at hh
    exact hh
  unfold r4Sum hbTest at hn
  obtain ⟨p,hsl,hw⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨_,htag⟩ := mem_filter.mp hsl
  have hy : β p.2 ≠ 0 := by intro he; simp [r3SmallBeta,he] at hw
  obtain ⟨A,B,ha,hb,h⟩ := h
  obtain ⟨hrough,h₁,h₂⟩ := h.support hy
  simp only [r4Tag,Prod.mk.injEq,hrough.factor.2] at htag
  have ⟨_,h₃,h₄⟩ := r4_dyad_range hrough.1
  rw [htag.2.2] at h₃ h₄
  exact ⟨⟨A,B,ha,hb,h₁.trans h₄.le,h₃.trans h₂.le,h⟩,
    (Nat.cast_le.mpr h₃).trans (bnd hy)⟩

end WangS1

end
end

section

/-! A two-sided product condition on the right in the moving residue test.
We use the finite Fourier majorant in the dyadic closure. -/

noncomputable section
namespace WangS1
open Finset Goldbach.Dyadic2k.HighModulus

theorem remove_band {ι : Type*}
    (S : Finset ι) (v r : ι → ℕ) (w : ι → ℂ) {R U : ℕ} {H C : ℝ}
    (hR : 1 ≤ R) (hRU : 2 * R ≤ U)
    (hH : 1 < H) (hlog : 1 ≤ Real.log H) (hUH : (U : ℝ) ≤ H)
    (hs : ∀ i ∈ S, 0 < v i ∧ v i ≤ U ∧ 0 < r i ∧ r i ≤ U)
    (hC : 0 ≤ C)
    (hB : ∀ (g b : ℕ → ℂ), (∀ m, ‖g m‖ ≤ 1) → (∀ m, ‖b m‖ ≤ 1) →
      ‖∑ i ∈ S, w i * g (v i) * b (r i)‖ ≤ C) :
    ‖∑ i ∈ S, w i * (if R ≤ v i * r i ∧ v i * r i < 2*R then 1 else 0)‖ ≤
      (120 * Real.log H) * C := by
  have outer (T : ℕ) (ht : T ≤ U) :
      ‖∑ i ∈ S, w i * (if T < v i * r i then 1 else 0)‖ ≤ 60 * Real.log H * C := by
    by_cases h : 1 ≤ T
    · exact (norm_abl_quarter_modulusCutoff_le S v r w h ht hs hC hB).trans
        (mul_le_mul_of_nonneg_right (abl_quarter_modulusCutoff_log hH hlog ht hUH) hC)
    have ht0 : T = 0 := by omega
    have he : (∑ i ∈ S, w i * (if T < v i * r i then 1 else 0)) = ∑ i ∈ S, w i := by
      refine sum_congr rfl fun i hi => ?_
      have hp := Nat.mul_pos (hs i hi).1 (hs i hi).2.2.1
      rw [ht0, if_pos hp, mul_one]
    rw [he]
    have h₁ : ‖∑ i ∈ S, w i‖ ≤ C := by
      simpa using hB 1 1 (by simp) (by simp)
    exact h₁.trans (le_mul_of_one_le_left hC (by linarith))
  have heq : (∑ i ∈ S, w i * (if R ≤ v i * r i ∧ v i * r i < 2*R then 1 else 0)) =
      (∑ i ∈ S, w i * (if R-1 < v i * r i then 1 else 0)) -
      (∑ i ∈ S, w i * (if 2*R-1 < v i * r i then 1 else 0)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> first | omega | ring
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (outer (R-1) (by omega)) (outer (2*R-1) (by omega))).trans_eq (by ring)

end WangS1

end
end

section

/-! Real and complex trilinear tests for three independent factors. -/
noncomputable section
namespace WangS1
open Finset Goldbach.Dyadic2k.HighModulus

def RawSplit (J k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ ν : ℝ, 333/1000 ≤ ν → ν ≤ 1/2 →
    ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
      (∑ i, |b i|) ≤ (1 + (k : ℝ))^J ∧
      (∀ i, APFactor J k ν (α i) (β i) ∧ Shape (2^k) J ν (β i)) ∧
      ∀ r ∈ highModuli k, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

namespace Trilinear

private theorem complex_test {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    (x : ι → ℕ) {C : ℝ}
    (h : ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 1) → ‖∑ i ∈ S, z i * (f (x i) : ℂ)‖ ≤ C)
    (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) : ‖∑ i ∈ S, z i * g (x i)‖ ≤ 2*C := by
  have a := h (fun n => (g n).re) fun n => (Complex.abs_re_le_norm _).trans (hg n)
  have b := h (fun n => (g n).im) fun n => (Complex.abs_im_le_norm _).trans (hg n)
  have eq : (∑ i ∈ S, z i * g (x i)) =
      (∑ i ∈ S, z i * ((g (x i)).re : ℂ)) +
      (∑ i ∈ S, z i * ((g (x i)).im : ℂ)) * Complex.I := by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc,← mul_add,Complex.re_add_im]
  rw [eq,two_mul]
  exact (norm_add_le _ _).trans (add_le_add a (by rw [norm_mul,Complex.norm_I,mul_one]; exact b))

theorem of_real {ι : Type*} (S : Finset ι) (z : ι → ℝ) (x y t : ι → ℕ) {C : ℝ}
    (h : ∀ f g b : ℕ → ℝ, (∀ n, |f n| ≤ 1) → (∀ n, |g n| ≤ 1) → (∀ n, |b n| ≤ 1) →
      |∑ i ∈ S, z i * f (x i) * g (y i) * b (t i)| ≤ C) :
    ProductTestBound univ S (![x,y,t] : Fin 3 → ι → ℕ) (fun i => (z i : ℂ)) (8*C) := by
  intro φ hφ
  have h₀ := hφ 0 (mem_univ _)
  have h₁ := hφ 1 (mem_univ _)
  have h₂ := hφ 2 (mem_univ _)
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,mul_one,← mul_assoc]
  rw [show 8*C=2*(2*(2*C)) by ring]
  apply complex_test S _ t _ (φ 2) h₂
  intro b hb
  have e : (∑ i ∈ S, (z i : ℂ)*φ 0 (x i)*φ 1 (y i)*(b (t i) : ℂ)) =
      ∑ i ∈ S, ((z i : ℂ)*(b (t i) : ℂ)*φ 0 (x i))*φ 1 (y i) := by
    exact sum_congr rfl (by intros; ring)
  rw [e]
  apply complex_test S _ y _ (φ 1) h₁
  intro g hg
  have e' : (∑ i ∈ S, (z i : ℂ)*(b (t i) : ℂ)*φ 0 (x i)*(g (y i) : ℂ)) =
      ∑ i ∈ S, ((z i : ℂ)*(b (t i) : ℂ)*(g (y i) : ℂ))*φ 0 (x i) := by
    exact sum_congr rfl (by intros; ring)
  rw [e']
  apply complex_test S _ x _ (φ 0) h₀
  intro f hf
  have hcast : (∑ i ∈ S, (z i : ℂ)*(b (t i) : ℂ)*(g (y i) : ℂ)*(f (x i) : ℂ)) =
      ((∑ i ∈ S, z i * f (x i) * g (y i) * b (t i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun _ _ => ?_
    simp only [Complex.ofReal_mul]
    ring
  rw [hcast,Complex.norm_real,Real.norm_eq_abs]
  exact h f g b hf hg hb

def cost (T U : ℕ) : ℝ := (4 + 2 * Real.log (productCutoffModulus T 3 U)) * 8

theorem upper {ι : Type*} (S : Finset ι) (z : ι → ℝ) (x y t : ι → ℕ)
    {C : ℝ} {T U : ℕ} (ht : 1 ≤ T) (htu : T ≤ U)
    (hs : ∀ i ∈ S, 0 < x i ∧ x i ≤ U ∧ 0 < y i ∧ y i ≤ U ∧ 0 < t i ∧ t i ≤ U)
    (h : ∀ f g b : ℕ → ℝ, (∀ n, |f n| ≤ 1) → (∀ n, |g n| ≤ 1) → (∀ n, |b n| ≤ 1) →
      |∑ i ∈ S, z i * f (x i) * g (y i) * b (t i)| ≤ C) :
    |∑ i ∈ S, z i * (if T < x i * (y i * t i) then 1 else 0)| ≤ cost T U * C := by
  let m := productCutoffModulus T 3 U
  have hm : 0 < m := by unfold m productCutoffModulus; positivity
  letI : NeZero m := ⟨hm.ne'⟩
  have hi : productCutoffIndex T (Fintype.card (Fin 3)) + 1 < m := by
    simpa only [Fintype.card_fin] using productCutoffIndex_lt_modulus (k := 3) ht htu
  let c : Fin 3 → ι → ℕ := ![x,y,t]
  have hz (i : ι) (h' : i ∈ S) (j : Fin 3) : 0 < c j i := by
    obtain ⟨ha,_,hb,_,hd,_⟩ := hs i h'
    fin_cases j <;> simp [c,ha,hb,hd]
  have hu (i : ι) (h' : i ∈ S) (j : Fin 3) : c j i ≤ U := by
    obtain ⟨_,ha,_,hb,_,hd⟩ := hs i h'
    fin_cases j <;> simp [c,ha,hb,hd]
  have h₁ := of_real S z x y t h
  have h₂ := h₁.restrict_product_le (fun _ => id) ht hi hz
    (fun i h' => sum_productCutoffCoordinate_lt_modulus T U (fun j => c j i) (hu i h'))
  have plain : |∑ i ∈ S, z i| ≤ C := by simpa using h 1 1 1 (by simp) (by simp) (by simp)
  have low : |∑ i ∈ S, z i * (if x i * (y i * t i) ≤ T then 1 else 0)| ≤
      (3 + 2 * Real.log m) * (8*C) := by
    have h₃ := h₂ (fun _ _ => 1) (by simp)
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sum]
    simpa [Fin.prod_univ_succ,Complex.ofReal_mul, apply_ite Complex.ofReal] using h₃
  have eq : (∑ i ∈ S, z i * (if T < x i * (y i * t i) then 1 else 0)) =
      (∑ i ∈ S, z i) - ∑ i ∈ S, z i * (if x i * (y i * t i) ≤ T then 1 else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hd : x i * (y i * t i) ≤ T
    · simp [hd,not_lt_of_ge hd]
    · simp [hd,lt_of_not_ge hd]
  rw [eq]
  refine (abs_sub _ _).trans ((add_le_add plain low).trans ?_)
  have hC := (abs_nonneg _).trans plain
  change C + (3 + 2 * Real.log m) * (8*C) ≤ (4 + 2 * Real.log m) * 8 * C
  linarith

end Trilinear
end WangS1

end
end

section

/-! A two-factor option when the exponent of the product is smaller.
This option does not require a second internal decomposition. -/
noncomputable section
namespace WangS1
open Finset Goldbach.Dyadic2k.HighModulus

def LeanRight (H : ℕ) (ν : ℝ) (α β : ℕ → ℝ) : Prop :=
  4399/10000 ≤ ν ∧ (∀ r, β r ≠ 0 → PrimeSupport H r) ∧
    ∀ q r, α q ≠ 0 → β r ≠ 0 →
      (q:ℝ)*(r:ℝ)^5 ≤ (H:ℝ)^(19998/10000 - 5*ν/2)

def FlexSplit (J k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ ν : ℝ, 333/1000 ≤ ν → ν ≤ 1/2 →
    ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
      (∑ i, |b i|) ≤ (1 + (k : ℝ))^J ∧
      (∀ i, APFactor J k ν (α i) (β i) ∧
        (Shape (2^k) J ν (β i) ∨ LeanRight (2^k) ν (α i) (β i))) ∧
      ∀ r ∈ highModuli k, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

theorem RawSplit.flex {J k : ℕ} {c : ℕ → ℝ} (h : RawSplit J k c) : FlexSplit J k c := by
  intro ν hn hn'
  obtain ⟨n,b,α,β,hb,he,hc⟩ := h ν hn hn'
  exact ⟨n,b,α,β,hb,fun i => ⟨(he i).1,Or.inl (he i).2⟩,hc⟩

def Available (H J : ℕ) (ν : ℝ) (α β : ℕ → ℝ) : Prop :=
  Bins H J ν β ∨ LeanRight H ν α β

def RightOptions (H J Q D R : ℕ) (ν : ℝ) (ell : ℕ → ℕ → ℂ) : Prop :=
  RightShape H J D R ν ell ∨
    (4399/10000 ≤ ν ∧ (Q:ℝ)*(R:ℝ)^5 ≤ (H:ℝ)^(19998/10000 - 5*ν/2))

def FlexWindow (J k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ ν : ℝ, 333/1000 ≤ ν → ν ≤ 1/2 →
    ∀ (G : ℕ → ℝ) (C : ℝ), 0 ≤ C →
    (∀ α β : ℕ → ℝ, APFactor J k ν α β → Available (2^k) J ν α β →
      ‖hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k)) G α
          (r3SmallBeta (2^k) β) 1 1‖ ≤ C) →
    |weightedError (highModuliAbove (49999/100000) k) c G| ≤
      (1 + (k : ℝ))^J * C

end WangS1

end
end
