import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part014
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondCore
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SelSlow
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.DualKernel

/- DualZeroBase -/
section

/-! The zero frequency uses the common-divisor majorant of
Dyadic2kLitHighModulusGhClosure.Part014. Short and long signed intervals
are handled alike by summation with the harmonic weight. -/

open Finset Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.WideZero
noncomputable section
namespace BB.Second

private theorem weighted_upper (a : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, (∑ i ∈ Ioc 0 n, a i) ≤ (n:ℝ)*C) (n : ℕ) :
    (∑ i ∈ Ioc 0 n, a i / i) ≤ C * (1 + Real.log n) := by
  have main (m : ℕ) : (∑ i ∈ Ioc 0 m, a i / i) ≤
      C * (harmonic m:ℝ) + ((∑ i ∈ Ioc 0 m, a i) - (m:ℝ)*C) / (m+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hh : 0 < (m:ℝ)+1 := by positivity
      have ht : 0 < ((m+1 : ℕ):ℝ) := by positivity
      refine le_trans ?_ (add_le_add_right ((div_le_div_iff₀ ht (by positivity)).mpr
        (mul_le_mul_of_nonpos_left (le_add_of_nonneg_right (by norm_num))
          (sub_nonpos.mpr (ha (m+1))))) _)
      rw [sum_Ioc_succ_top (Nat.zero_le m), sum_Ioc_succ_top (Nat.zero_le m), harmonic_succ]
      push_cast
      refine (add_le_add_left ih _).trans_eq ?_
      field_simp
      ring
  refine (main n).trans ?_
  have hn := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha n))
    (by positivity : 0 ≤ (n:ℝ)+1)
  exact (add_le_of_nonpos_right hn).trans (mul_le_mul_of_nonneg_left
    (harmonic_le_one_add_log n) hC)

def ramCap (s n c : ℕ) : ℝ :=
  ∑ l ∈ n.divisors, if l ∣ s*c then (l:ℝ) else 0

theorem ramCap_nonneg (s n c : ℕ) : 0 ≤ ramCap s n c :=
  sum_nonneg fun l _ => by split <;> positivity

theorem ramCap_sum (s X : ℕ) {n : ℕ} (hn : 0 < n) :
    (∑ c ∈ Ioc 0 X, ramCap s n c) ≤
      (X:ℝ) * ((n.divisors.card:ℝ) * n.gcd s) := by
  have h := abl_sum_common_divisors_le s X n hn
  rw [← mul_assoc]
  unfold ramCap
  norm_cast

theorem ramCap_harm (s Y : ℕ) {n : ℕ} (hn : 0 < n) :
    (∑ c ∈ Ioc 0 Y, ramCap s n c / c) ≤
      (n.divisors.card:ℝ) * n.gcd s * (1 + Real.log Y) :=
  weighted_upper _ (by positivity) (fun X => ramCap_sum s X hn) Y

theorem fixed_gcd_sum (X : ℕ) {s : ℕ} (hs : 0 < s) :
    (∑ c ∈ Ioc 0 X, (c.gcd s:ℝ)) ≤ (X:ℝ)*s.divisors.card := by
  have hu := ramCap_sum 1 X hs
  rw [Nat.gcd_one_right, Nat.cast_one, mul_one] at hu
  refine le_trans (sum_le_sum fun c _ => ?_) hu
  have hg : c.gcd s ∈ s.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hs.ne'⟩
  unfold ramCap
  refine le_trans ?_ (single_le_sum (f := fun l => if l ∣ 1 * c then (l:ℝ) else 0)
    (fun i _ => by split <;> positivity) hg)
  rw [one_mul, ite_eq_left (Nat.gcd_dvd_left _ _)]

theorem gcd_factor_bound {L s : ℕ} (hL : L.Coprime s) (hs : 0 < s) (f m : ℕ) :
    (L*f*m).gcd s ≤ f.gcd s * m.gcd s := by
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hs) (Nat.gcd_pos_of_pos_right _ hs))
  rw [Nat.gcd_comm, Nat.gcd_comm f, Nat.gcd_comm m]
  have hf : s.gcd (L*f) ∣ s.gcd f := by
    have ha : s.gcd (L*f) ∣ s.gcd L * s.gcd f := gcd_mul_dvd_mul_gcd s L f
    rwa [hL.symm.gcd_eq_one, one_mul] at ha
  exact (gcd_mul_dvd_mul_gcd s (L*f) m).trans (Nat.mul_dvd_mul hf dvd_rfl)

theorem nz_abs_sum (M : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ nz M, f i.natAbs) = 2 * ∑ i ∈ Ioc 0 M, f i := by
  let pos : ℕ → ℤ := fun n => n
  let neg : ℕ → ℤ := fun n => -(n:ℤ)
  have he : nz M = (Ioc 0 M).image pos ∪ (Ioc 0 M).image neg := by
    ext z
    simp only [nz, mem_erase, mem_Icc, mem_union, mem_image, mem_Ioc, pos, neg]
    constructor
    · rintro ⟨hz,hl,hu⟩
      by_cases h : 0 < z
      · exact Or.inl ⟨z.toNat, by omega, by omega⟩
      · exact Or.inr ⟨(-z).toNat, by omega, by omega⟩
    · rintro (⟨i,⟨hi,hi'⟩,rfl⟩ | ⟨i,⟨hi,hi'⟩,rfl⟩) <;> omega
  have hd : Disjoint ((Ioc 0 M).image pos) ((Ioc 0 M).image neg) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,h⟩ := mem_image.mp hz'
    dsimp [pos, neg] at h
    have := (mem_Ioc.mp hi).1
    omega
  rw [he, sum_union hd, sum_image, sum_image]
  · simp [pos, neg, two_mul]
  · intro i _ j _ h
    dsimp [neg] at h
    omega
  · intro i _ j _ h
    dsimp [pos] at h
    omega

theorem fixed_gcd_nz (M : ℕ) {s : ℕ} (hs : 0 < s) :
    (∑ i ∈ nz M, (i.natAbs.gcd s:ℝ)) ≤ 2 * ((M:ℝ)*s.divisors.card) := by
  rw [nz_abs_sum M (fun i => (i.gcd s:ℝ))]
  exact mul_le_mul_of_nonneg_left (fixed_gcd_sum M hs) (by norm_num)

theorem ramCap_nz (s Y : ℕ) {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ nz Y, ramCap s n i.natAbs / i.natAbs) ≤
      2 * ((n.divisors.card:ℝ) * n.gcd s * (1 + Real.log Y)) := by
  rw [nz_abs_sum Y (fun i => ramCap s n i / i)]
  exact mul_le_mul_of_nonneg_left (ramCap_harm s Y hn) (by norm_num)

end BB.Second
end

end

/- DualZeroSum -/
section

/-! Average the common-divisor sum without grouping by the product of the
two frequencies. The signed harmonic cost and the two divisor averages
fit in five factors of the same slowly growing function. -/

open Finset Filter BB.Spectrum.Sel
noncomputable section
namespace BB.Second

private theorem zero_inner {L s f Y M : ℕ} {Q : ℝ}
    (hL : 0 < L) (hs : 0 < s) (hf : 0 < f) (hc : L.Coprime s) (hQ : 0 ≤ Q)
    (ht : ∀ t : ℕ, t ≤ L*f*M → (t.divisors.card:ℝ) ≤ Q)
    (hlog : 1 + Real.log (Y:ℝ) ≤ Q) :
    (∑ m ∈ nz M, ∑ y ∈ nz Y, ramCap s (L*f*m.natAbs) y.natAbs / y.natAbs) ≤
      (2*Q*Q * (f.gcd s:ℝ)) * (2*((M:ℝ)*s.divisors.card)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fixed_gcd_nz M hs) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hm0,hm'⟩ := mem_erase.mp hm
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm'
  have h₀ : 0 < L * f * m.natAbs := Nat.mul_pos (Nat.mul_pos hL hf) (Int.natAbs_pos.mpr hm0)
  refine (ramCap_nz s Y h₀).trans ?_
  have hg : ((L*f*m.natAbs).gcd s:ℝ) ≤ (f.gcd s:ℝ) * m.natAbs.gcd s := by
    exact_mod_cast gcd_factor_bound hc hs f m.natAbs
  have hmM : m.natAbs ≤ M := by omega
  have hd := ht _ (Nat.mul_le_mul_left (L*f) hmM)
  have := Real.log_natCast_nonneg Y
  calc
    _ ≤ 2 * (Q * ((f.gcd s:ℝ) * m.natAbs.gcd s) * Q) := by gcongr
    _ = _ := by ring

theorem zero_arith (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {L s F M Y : ℕ},
    0 < L → 0 < s → L.Coprime s → L ≤ H → s ≤ H^10 → F ≤ H^10 →
    M ≤ H^10 → Y ≤ H^10 →
    (∑ f ∈ Icc 1 F, ∑ m ∈ nz M, ∑ y ∈ nz Y,
      ramCap s (L*f*m.natAbs) y.natAbs / y.natAbs) ≤ (H:ℝ)^δ * F * M := by
  have ht : Tendsto (fun H : ℕ => H^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [ht.eventually (budget_eventually δ hδ), eventually_ge_atTop 1] with H h hH
  intro L s F M Y hL hs hc hLH hS hF hM hY
  let Q := (((H^2 : ℕ) : ℝ)^(δ/10:ℝ))
  have hQ8 : 8 ≤ Q := h.const
  have hQ : 0 ≤ Q := by linarith
  have hsa : H^10 ≤ (H^2)^10 := Nat.pow_le_pow_left (by nlinarith) _
  have hsb : (H^2)^10 ≤ 4*((H^2)^10)^2 := by nlinarith
  have hτ : (s.divisors.card:ℝ) ≤ Q := h.tau s (hS.trans (hsa.trans hsb))
  have hlog : 1 + Real.log (Y:ℝ) ≤ Q := by
    rcases (Nat.zero_le Y).eq_or_lt with he|hy
    · rw [← he, Nat.cast_zero, Real.log_zero]; linarith
    refine le_trans ?_ h.log
    gcongr
    exact hY.trans (hsa.trans (by omega))
  have hqpow : Q^5 = (H:ℝ)^δ := by
    unfold Q
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), Nat.cast_pow, ← Real.rpow_natCast_mul
      (Nat.cast_nonneg _)]
    push_cast
    congr 1
    ring
  have hb : L * F * M ≤ 4*((H^2)^10)^2 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul hLH hF) hM).trans ?_
    rw [← pow_mul, ← pow_mul]
    have hh : H * H^10 * H^10 = H^21 := by ring
    rw [hh]
    exact (Nat.pow_le_pow_right hH (by decide : 21 ≤ 2*(10*2))).trans (by omega)
  calc
    _ ≤ ∑ f ∈ Icc 1 F, (2*Q*Q * (f.gcd s:ℝ)) * (2*((M:ℝ)*s.divisors.card)) := by
      refine sum_le_sum fun f hf => zero_inner hL hs (mem_Icc.mp hf).1 hc hQ ?_ hlog
      exact fun t ht' => h.tau t (ht'.trans ((Nat.mul_le_mul_right M
        (Nat.mul_le_mul_left L (mem_Icc.mp hf).2)).trans hb))
    _ ≤ (2*Q*Q * ((F:ℝ)*s.divisors.card)) * (2*((M:ℝ)*s.divisors.card)) := by
      rw [← sum_mul, ← mul_sum, show Icc 1 F = Ioc 0 F by ext; simp; omega]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (fixed_gcd_sum F hs) (by positivity)) (by positivity)
    _ ≤ (2*Q*Q * ((F:ℝ)*Q)) * (2*((M:ℝ)*Q)) := by gcongr
    _ = 4 * Q^4 * F * M := by ring
    _ ≤ Q * Q^4 * F * M := by gcongr; linarith
    _ = _ := by rw [← pow_succ', hqpow]

end BB.Second
end

end

/- DualZero -/
section

/-! Zero frequency in the last completion. We keep the full signed
intervals, the progression filter and the normalization by the level. -/

open Finset Filter Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.WideZero
noncomputable section
namespace BB.Second

theorem zeroKernel_bound {r s : ℕ} {y n : ℤ} (hy : y ≠ 0) (hn : n ≠ 0) :
    ‖zeroKernel r s y n‖ ≤ ramCap s n.natAbs y.natAbs / y.natAbs / ((r*s:ℕ):ℝ) := by
  unfold zeroKernel dualKernel
  split
  next hh =>
    let : NeZero (s*y.natAbs) := ⟨hh.2⟩
    have hs : (-Int.sign y*n).natAbs = n.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_sign_of_ne_zero hy, one_mul]
    have hp : -Int.sign y*n ≠ 0 :=
      Int.natAbs_ne_zero.mp (by rw [hs]; exact Int.natAbs_ne_zero.mpr hn)
    have h := hbWide_zero_majorant hp (ZMod.unitOfCoprime r hh.1)⁻¹
    rw [hs] at h
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Int.cast_zero,
      mul_comm (↑(ZMod.unitOfCoprime r hh.1)⁻¹ : ZMod (s*y.natAbs)), div_div,
      mul_comm (y.natAbs:ℝ)]
    exact div_le_div_of_nonneg_right h (by positivity)
  next =>
    rw [norm_zero]
    have := ramCap_nonneg s n.natAbs y.natAbs
    positivity

theorem zeroKernel_sum_bound {r s L f Y : ℕ} {σ m : ℤ} {R : ℝ} (W : ℤ → ℂ)
    (hσ : |σ| = 1) (hL : 0 < L) (hf : 0 < f) (hm : m ≠ 0) (hR : 0 ≤ R)
    (hW : ∀ y ∈ nz Y, r.Coprime (s*y.natAbs) → ‖W y‖ ≤ R) :
    (∑ y ∈ nz Y with r.Coprime (s*y.natAbs),
       ‖zeroKernel r s y (σ*L*f*m) * W y‖) ≤
      (∑ y ∈ nz Y, ramCap s (L*f*m.natAbs) y.natAbs / y.natAbs) * R / ((r*s:ℕ):ℝ) := by
  have hs : σ.natAbs = 1 := by
    rwa [← Nat.cast_inj (R := ℤ), Int.natCast_natAbs, Nat.cast_one]
  have ha : (σ*L*f*m).natAbs = L*f*m.natAbs := by
    simp only [Int.natAbs_mul, hs, one_mul, Int.natAbs_natCast]
  have hn : σ*L*f*m ≠ 0 := Int.natAbs_ne_zero.mp (by
    rw [ha]
    exact (Nat.mul_pos (Nat.mul_pos hL hf) (Int.natAbs_pos.mpr hm)).ne')
  rw [sum_mul, sum_div]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun y _ _ => by have := ramCap_nonneg s (L*f*m.natAbs) y.natAbs; positivity))
  intro y hy
  obtain ⟨hy',hc⟩ := mem_filter.mp hy
  have h₁ := zeroKernel_bound (r := r) (s := s) (mem_erase.mp hy').1 hn
  rw [ha] at h₁
  rw [norm_mul, mul_div_right_comm]
  exact mul_le_mul h₁ (hW y hy' hc) (norm_nonneg _) ((norm_nonneg _).trans h₁)
theorem zero_pay (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {L r s F M Y : ℕ} {σ : ℤ} {R : ℝ},
    0 < L → 0 < s → L.Coprime s → L ≤ H → s ≤ H^10 → F ≤ H^10 →
    M ≤ H^10 → Y ≤ H^10 → |σ| = 1 → 0 ≤ R →
    ∀ J : Finset ℤ, ∀ W : ℕ → ℤ → ℤ → ℤ → ℂ,
    (∀ f ∈ Icc 1 F, ∀ m ∈ nz M, ∀ j ∈ J,
      ∀ y ∈ nz Y, r.Coprime (s*y.natAbs) → ‖W f m j y‖ ≤ R) →
    ‖∑ f ∈ Icc 1 F, ∑ m ∈ nz M, ∑ j ∈ J,
        ∑ y ∈ nz Y with r.Coprime (s*y.natAbs),
          zeroKernel r s y (σ*L*f*m) * W f m j y‖ ≤
      (H:ℝ)^δ * R * J.card * F * M / ((r*s:ℕ):ℝ) := by
  filter_upwards [zero_arith δ hδ] with H h
  intro L r s F M Y σ R hL hs hc hLH hS hF hM hY hσ hR J W hW
  have ha := h hL hs hc hLH hS hF hM hY
  calc
    _ ≤ ∑ f ∈ Icc 1 F, ∑ m ∈ nz M, ∑ _j ∈ J,
        (∑ y ∈ nz Y, ramCap s (L*f*m.natAbs) y.natAbs / y.natAbs) * R / ((r*s:ℕ):ℝ) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun f hf => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
      exact (norm_sum_le _ _).trans (zeroKernel_sum_bound (W f m j) hσ hL
        (mem_Icc.mp hf).1 (mem_erase.mp hm).1 hR (hW f hf m hm j hj))
    _ = (J.card:ℝ) * (((∑ f ∈ Icc 1 F, ∑ m ∈ nz M, ∑ y ∈ nz Y,
        ramCap s (L*f*m.natAbs) y.natAbs / y.natAbs) * R) / ((r*s:ℕ):ℝ)) := by
      simp only [sum_const, nsmul_eq_mul, sum_mul, sum_div, mul_sum]
    _ ≤ (J.card:ℝ) * (((H:ℝ)^δ * F * M * R) / ((r*s:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ha hR) (by positivity)) (by positivity)
    _ = _ := by ring

end BB.Second
end

end
