import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.Lattice
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.HFullZero
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.DualAmplitude
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MZeroZeroPair

/- HFullLattice -/
section

/-! Full-frequency Poisson inversion on one congruence class. -/

open Finset Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap
noncomputable section

namespace BB.First
open BB.Second

private def residue {c : ℕ} (z : ZMod c) (t : ℤ) : ℂ :=
  if (t : ZMod c) = z then 1 else 0

private theorem residue_transform {c : ℕ} [NeZero c] (z : ZMod c) (h : ℤ) :
    (∑ a ∈ range c, residue z a * crossCuspExp ((h:ℝ)*a/c)) =
      ZMod.stdAddChar ((h:ZMod c)*z) := by
  rw [sum_eq_single_of_mem z.val (mem_range.mpr (ZMod.val_lt _))]
  · simp only [residue, Int.cast_natCast, ZMod.natCast_zmod_val, ite_true, one_mul]
    have ha (j : ℤ) : ZMod.stdAddChar (j : ZMod c) = crossCuspExp ((j:ℝ)/c) := by
      rw [ZMod.stdAddChar_coe, crossCuspExp, Complex.ofReal_div, Complex.ofReal_intCast,
        Complex.ofReal_natCast, ← mul_div_assoc]
    have hchar := ha (h*z.val)
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul,
      Int.cast_natCast] at hchar
    exact hchar.symm
  · intro a ha hn
    have he : (a : ZMod c) ≠ z := by
      intro h
      exact hn ((ZMod.val_natCast_of_lt (mem_range.mp ha)).symm.trans (congrArg ZMod.val h))
    simp [residue, he]

theorem hfull_lattice {c L : ℕ} [NeZero c] {B : ℝ} (hB : 0 < B)
    (hL : 10^9 * (c:ℝ) / B ≤ L) (G : 𝓢(ℝ,ℂ))
    (hs : Function.support (G : ℝ → ℂ) ⊆ Set.Icc (-10^9:ℝ) (-1/10^6))
    (z : ZMod c) :
    (∑' h : ℤ, 𝓕 (G : ℝ → ℂ) ((h:ℝ)/B) * ZMod.stdAddChar ((h:ZMod c)*z)) =
      (B:ℂ) * ∑ Y ∈ Icc (-(L:ℤ)) L, if (Y:ZMod c)=z then G (B*Y/c) else 0 := by
  have hc : 0 < c := NeZero.pos c
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  have hper : Function.Periodic (residue z) (c:ℤ) := by
    intro t
    simp [residue]
  have hzero (Y : ℤ) (h : Y ∉ Icc (-(L:ℤ)) L) : G (B*Y/c) = 0 := by
    by_contra he
    obtain ⟨h₁,h₂⟩ := hs he
    have h₃ := (le_div_iff₀ hc').1 h₁
    have h₄ := (div_le_iff₀ hc').1 h₂
    have h₅ := (div_le_iff₀ hB).1 hL
    apply h
    rw [mem_Icc]
    have hy₁ : -(L:ℝ) ≤ Y := by apply le_of_mul_le_mul_left _ hB; linarith
    have hy₂ : (Y:ℝ) ≤ 0 := by apply le_of_mul_le_mul_left _ hB; linarith
    exact_mod_cast And.intro hy₁ (hy₂.trans (Nat.cast_nonneg (α := ℝ) L))
  have hsc (Y : ℤ) : (Y:ℝ) / (c/B) = B*Y/c := by field_simp
  have hz (Y : ℤ) (h : Y ∉ Icc (-(L:ℤ)) L) :
      G ((Y:ℝ)/(c/B)) * residue z Y = 0 := by rw [hsc, hzero Y h, zero_mul]
  have he := poisson_periodic G hc (div_pos hc' hB) _ hper (summable_of_ne_finset_zero hz)
  rw [tsum_eq_sum hz] at he
  have ha (h : ℤ) : (h:ℝ)*(c/B)/c = h/B := by field_simp
  simp only [hsc, ha, residue_transform, show ((c:ℝ)/B)/c = B⁻¹ by field_simp] at he
  calc
    _ = (B:ℂ) * ∑' h : ℤ, ((B⁻¹:ℝ):ℂ) * 𝓕 (G : ℝ → ℂ) ((h:ℝ)/B) *
        ZMod.stdAddChar ((h:ZMod c)*z) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun h => ?_
      rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hB.ne',
        Complex.ofReal_one, one_mul]
    _ = _ := by
      rw [← he]
      simp [residue]

end BB.First
end

end

/- HFull -/
section

/-! Both frequency completions, with neither zero frequency discarded. -/

open Finset
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.First
open BB.Second

theorem hfull_unit {c d L : ℕ} [NeZero c] (hcd : c.Coprime d)
    {B : ℝ} (hB : 0 < B) (hL : 10^9 * (c:ℝ) / B ≤ L) (G : 𝓢(ℝ,ℂ))
    (hs : Function.support (G : ℝ → ℂ) ⊆ Set.Icc (-10^9:ℝ) (-1/10^6))
    (n : ℤ) (x : (ZMod c)ˣ) :
    hFull G B n c x d =
      (B:ℂ) * ∑ Z ∈ Icc (-(L:ℤ)) L,
        if (d:ZMod c)*(Z:ZMod c)*(x:ZMod c)=(n:ZMod c) then G (B*Z/c) else 0 := by

  let D := (x:ZMod c) * (d:ZMod c)
  have hD : IsUnit D := x.isUnit.mul ((ZMod.isUnit_iff_coprime _ _).mpr hcd.symm)
  have hi := ZMod.mul_inv_of_unit _ hD
  have hp (h : ℤ) : phase c (n*h) ((x.val.val:ℤ)*d) =
      ZMod.stdAddChar ((h:ZMod c)*((n:ZMod c)*D⁻¹)) := by
    rw [phase_eq, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val]
    change ZMod.stdAddChar ((n:ZMod c)*(h:ZMod c)*D⁻¹) = _
    rw [mul_comm (n:ZMod c), mul_assoc]
  have he (Z : ℤ) : (Z:ZMod c) = (n:ZMod c)*D⁻¹ ↔
      (d:ZMod c)*(Z:ZMod c)*(x:ZMod c)=(n:ZMod c) := by
    rw [show (d:ZMod c)*(Z:ZMod c)*(x:ZMod c)=(Z:ZMod c)*D by unfold D; ring]
    constructor
    · intro h
      rw [h, mul_assoc, mul_comm D⁻¹, hi, mul_one]
    · intro h
      rw [← h, mul_assoc, hi, mul_one]
  unfold hFull
  simp_rw [hp]
  rw [hfull_lattice hB hL G hs]
  simp_rw [he]

private theorem sum_rotate {α β : Type} (I : Finset α) (J : Finset β)
    (f : β → β → α → ℂ) :
    (∑ y ∈ J, ∑ z ∈ J, ∑ x ∈ I, f y z x) =
      ∑ x ∈ I, ∑ y ∈ J, ∑ z ∈ J, f y z x := by
  rw [sum_comm (s := I)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem hfull_cell {γ a b c L : ℕ} (hc : 0 < c) (hcop : c.Coprime (γ*a*b))
    {B : ℝ} (hB : 0 < B) (hL : 10^9 * (c:ℝ) / B ≤ L) (G₁ G₂ : 𝓢(ℝ,ℂ))
    (hs₁ : Function.support (G₁ : ℝ → ℂ) ⊆ Set.Icc (-10^9:ℝ) (-1/10^6))
    (hs₂ : Function.support (G₂ : ℝ → ℂ) ⊆ Set.Icc (-10^9:ℝ) (-1/10^6))
    (n m : ℤ) :
    hBoth G₁ G₂ B n m c (γ*a) (γ*b) =
      (B:ℂ)^2 * ∑ Y ∈ Icc (-(L:ℤ)) L, ∑ Z ∈ Icc (-(L:ℤ)) L,
        G₁ (B*Z/c) * star (G₂ (B*Y/c)) * cell γ a b c n m Y Z := by

  let : NeZero c := ⟨hc.ne'⟩
  have h₁ := (Nat.coprime_mul_iff_right.mp hcop).1
  have h₂ : c.Coprime (γ*b) :=
    Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.coprime_mul_iff_right.mp h₁).1,(Nat.coprime_mul_iff_right.mp hcop).2⟩
  simp only [hBoth, cell, dite_eq_left hc.ne', mul_sum]
  rw [sum_rotate univ (Icc (-(L:ℤ)) L)]
  refine sum_congr rfl fun x _ => ?_
  rw [hfull_unit h₁ hB hL G₁ hs₁, hfull_unit h₂ hB hL G₂ hs₂]
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, map_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun Y _ => sum_congr rfl fun Z _ => ?_
  split_ifs <;> simp_all
  ring

theorem hfull_before (γ a b C₀ L : ℕ) {B : ℝ} (hB : 0 < B)
    (hL : 10^9 * (C₀:ℝ) / B ≤ L) (G₁ G₂ : 𝓢(ℝ,ℂ))
    (hs₁ : Function.support (G₁ : ℝ → ℂ) ⊆ Set.Icc (-10^9:ℝ) (-1/10^6))
    (hs₂ : Function.support (G₂ : ℝ → ℂ) ⊆ Set.Icc (-10^9:ℝ) (-1/10^6))
    (w g : ℝ → ℂ) (C K : ℝ) (f : ℕ) (n m : ℤ) :
    (∑ c ∈ Icc 1 C₀, if c.Coprime (γ*a*b) then
      w (c/C) * g (m*C/(K*c)) / (c:ℂ) * hBoth G₁ G₂ B n m c (γ*a) (γ*b)
    else 0) = (B:ℂ)^2 * before γ a b C₀ L n m (dualWeight w g G₁ G₂ B C K f m) := by
  rw [before, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  split
  next hcop =>
    have hc₁ : 0 < c := (mem_Icc.mp hc).1
    have hc₂ : (c:ℝ) ≤ C₀ := by exact_mod_cast (mem_Icc.mp hc).2
    have hly : 10^9 * (c:ℝ) / B ≤ L := le_trans (by gcongr) hL
    rw [hfull_cell hc₁ hcop hB hly G₁ G₂ hs₁ hs₂]
    simp only [mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    rw [dualWeight]
    ring
  next => rw [mul_zero]

end BB.First
end

end

/- HFullOpen -/
section

/-! Exchange the finite modulus sum and the nonzero dual modes.
This gives the input for the second modulus switch. -/

open Finset BB.Second
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.First

theorem fullOpen_before (L F C K : ℕ) (t : ℤ) (v : ℝ) {B : ℝ} (hB : 0 < B)
    (γ a b M₀ Y₀ : ℕ) (hY : 10^9 * ((8*C:ℕ):ℝ) / B ≤ Y₀) :
    fullOpen L F C K t v B (γ*a) (γ*b) M₀ =
      (B:ℂ)^2 * ∑ f ∈ Icc 1 F, ∑ m ∈ nz M₀,
        before γ a b (8*C) Y₀ (t*L*f) m
          (dualWeight w (𝓕 (g₀ : ℝ → ℂ))
            (Separate.test (v*(((γ*a:ℕ):ℝ)/K))) (Separate.test (v*(((γ*b:ℕ):ℝ)/K)))
            B C K f m) := by
  unfold fullOpen
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [mul_sum]
  simp_rw [← hfull_before γ a b (8*C) Y₀ hB hY _ _
    (Separate.test_support _) (Separate.test_support _) w (𝓕 (g₀ : ℝ → ℂ)) C K f]
  rw [sum_comm (s := nz M₀)]
  refine sum_congr rfl fun c _ => ?_
  have hc : (c.Coprime (γ*a) ∧ c.Coprime (γ*b)) ↔ c.Coprime (γ*a*b) := by
    simp only [Nat.coprime_mul_iff_right]
    tauto
  simp only [hc, mul_comm (L:ℤ) t]
  simp [Wc]

end BB.First
end

end
