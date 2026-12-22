import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MixDefs
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MCutWeight
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MixBox

/- MixCut -/
section

/-!
Frequency truncation of the second completion inside the mixed term.
The single-mode truncation adapts `BB.First.mode_tail` from `MCutInner`.
-/

open Filter Finset BB.Second
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.First

private def hMode (K : ℕ) (v B : ℝ) (n : ℤ) (c : ℕ) [NeZero c] (x : (ZMod c)ˣ)
    (d : ℕ) (h : ℤ) : ℂ :=
  if h = 0 then 0
  else mixHat K v B d h * Second.phase c (n * h) ((x.val.val : ℤ) * d)

private theorem hMode_sum_Icc (K : ℕ) (v B : ℝ) (n : ℤ) (c : ℕ) [NeZero c]
    (x : (ZMod c)ˣ) (d Y₀ : ℕ) :
    (∑ h ∈ Icc (-(Y₀ : ℤ)) Y₀, hMode K v B n c x d h) =
      ∑ h ∈ nz Y₀, mixHat K v B d h * Second.phase c (n * h) ((x.val.val : ℤ) * d) := by
  have h0 : (0 : ℤ) ∈ Icc (-(Y₀ : ℤ)) Y₀ := mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← sum_erase_add _ _ h0, show (Icc (-(Y₀ : ℤ)) Y₀).erase 0 = nz Y₀ from rfl]
  have hz : hMode K v B n c x d 0 = 0 := by simp [hMode]
  rw [hz, add_zero]
  refine sum_congr rfl fun h hh => ?_
  have hne : h ≠ 0 := ne_of_mem_erase hh
  simp [hMode, hne]

private theorem hSum_tail (a : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {K c Y₀ d : ℕ} [NeZero c] {v B R : ℝ},
      0 < K → 0 < B → K ≤ d → d ≤ 2 * K →
      0 < R → R ≤ (Y₀ : ℝ) * (1 / B) →
      ∀ (n : ℤ) (x : (ZMod c)ˣ),
        ‖hSum (Separate.test (v * ((d : ℝ) / K))) B n c x d -
          ∑ h ∈ nz Y₀, mixHat K v B d h * Second.phase c (n * h) ((x.val.val : ℤ) * d)‖ ≤
          A * (1 + |v|) ^ (a + 2) * B ^ 2 / R ^ a := by
  obtain ⟨Ct, hCt, hdecay⟩ := test_decay (a + 2)
  obtain ⟨Cg, hCg, htrunc⟩ := truncate_tsum
  refine ⟨Cg * Ct, by positivity, ?_⟩
  intro K c Y₀ d _ v B R hK hB hd1 hd2 hR hY n x
  have hw1 : (1 : ℝ) ≤ (d : ℝ) / K :=
    (one_le_div (by positivity : (0 : ℝ) < K)).mpr (by exact_mod_cast hd1)
  have hw2 : (d : ℝ) / K ≤ 2 :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < K)).mpr (by exact_mod_cast hd2)
  let D := Ct * (1 + |v|) ^ (a + 2)
  have hD : 0 ≤ D := by unfold D; positivity
  have hf (h : ℤ) (hh : h ≠ 0) :
      ‖hMode K v B n c x d h‖ * |(h : ℝ) * (1 / B)| ^ (a + 2) ≤ D := by
    have hnorm : ‖hMode K v B n c x d h‖ = ‖mixHat K v B d h‖ := by
      simp [hMode, hh, Second.phase_eq, ZMod.stdAddChar_apply]
    rw [hnorm, mul_one_div]
    have hpow : |(h : ℝ) / B| ^ (a + 2) ≤ (1 + |(h : ℝ) / B|) ^ (a + 2) :=
      pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) (a + 2)
    exact (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans
      (hdecay v ((d : ℝ) / K) hw1 hw2 ((h : ℝ) / B))
  have ht := (htrunc a Y₀ (1 / B) R D (hMode K v B n c x d)
    (by positivity) hR hY hD hf).2
  rw [hMode_sum_Icc] at ht
  change ‖(∑' h : ℤ, hMode K v B n c x d h) - _‖ ≤ _
  refine ht.trans_eq ?_
  rw [one_div_one_div]
  dsimp [D]
  ring

private theorem mixInner_tail (a : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {K c Y₀ d : ℕ} {v B R : ℝ},
      0 < K → 0 < B → K ≤ d → d ≤ 2 * K →
      0 < R → R ≤ (Y₀ : ℝ) * (1 / B) →
      ∀ (L : ℕ) (t : ℤ) (f : ℕ) (m : ℤ),
        ‖mixInner L K t v B f c d m -
          ∑ h ∈ nz Y₀, mixHat K v B d h * mixKlo d c m ((L : ℤ) * t * f * h)‖ ≤
          (c : ℝ) * (A * (1 + |v|) ^ (a + 2) * B ^ 2 / R ^ a) := by
  obtain ⟨A, hA, htail⟩ := hSum_tail a
  refine ⟨A, hA, ?_⟩
  intro K c Y₀ d v B R hK hB hd1 hd2 hR hY L t f m
  by_cases hc : c = 0
  · simp [mixInner, mixKlo, hc]
  have : NeZero c := ⟨hc⟩
  have hklo :
      (∑ h ∈ nz Y₀, mixHat K v B d h * mixKlo d c m ((L : ℤ) * t * f * h)) =
        ∑ x : (ZMod c)ˣ, ZMod.stdAddChar ((m : ZMod c) * x.val) *
          ∑ h ∈ nz Y₀, mixHat K v B d h *
            Second.phase c (((L : ℤ) * t * f) * h) ((x.val.val : ℤ) * d) := by
    simp only [mixKlo, dite_eq_left hc, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun h _ => ?_
    ring
  simp only [mixInner, dite_eq_left hc]
  rw [hklo, ← sum_sub_distrib]
  let E := A * (1 + |v|) ^ (a + 2) * B ^ 2 / R ^ a
  have hE : 0 ≤ E := by unfold E; positivity
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => E) ?_).trans ?_)
  · intro x _
    rw [← mul_sub, norm_mul]
    have hchar : ‖ZMod.stdAddChar ((m : ZMod c) * x.val)‖ = 1 := by
      simp [ZMod.stdAddChar_apply]
    rw [hchar, one_mul]
    exact htail hK hB hd1 hd2 hR hY ((L : ℤ) * t * f) x
  · rw [sum_const, nsmul_eq_mul, card_univ, ZMod.card_units_eq_totient]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le c) hE

private theorem Wc_bound :
    ∃ Cg : ℝ, 0 < Cg ∧ ∀ (C K c : ℕ) (m : ℤ), ‖Wc C K c m‖ ≤ Cg / (c : ℝ) := by
  obtain ⟨Cg, hCg, hg⟩ := schwartz_decay g₀ 0
  refine ⟨Cg, hCg, fun C K c m => ?_⟩
  rw [Wc, norm_div, norm_mul, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg c)
  have h1 := w_norm_le_one ((c : ℝ) / C)
  have h2 : ‖𝓕 (g₀ : ℝ → ℂ) ((m : ℝ) * C / (K * c))‖ ≤ Cg := by
    simpa using hg ((m : ℝ) * C / (K * c))
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by simpa only [one_mul] using h2)

private theorem card_nz (M : ℕ) : (nz M).card = 2 * M := by
  rw [nz, card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩), Int.card_Icc]
  omega

private theorem mix_diff_bound (a : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {L F C K : ℕ} {t : ℤ} {v B R : ℝ} {d d' M₀ Y₀ : ℕ},
      0 < K → 0 < B → K ≤ d → d ≤ 2 * K →
      0 < R → R ≤ (Y₀ : ℝ) * (1 / B) →
      ‖mixOpen L F C K t v B d d' M₀ - mixCut L F C K t v B d d' M₀ Y₀‖ ≤
        A * (1 + |v|) ^ (a + 2) * ((F : ℝ) * (C : ℝ) * (M₀ : ℝ) * B ^ 2 / R ^ a) := by
  obtain ⟨Ai, hAi, hinner⟩ := mixInner_tail a
  obtain ⟨Cg, hCg, hWc⟩ := Wc_bound
  refine ⟨16 * Cg * Ai, by positivity, ?_⟩
  intro L F C K t v B R d d' M₀ Y₀ hK hB hd1 hd2 hR hY
  let E := Ai * (1 + |v|) ^ (a + 2) * B ^ 2 / R ^ a
  have hE : 0 ≤ E := by unfold E; positivity
  have hCgE : 0 ≤ Cg * E := mul_nonneg hCg.le hE
  unfold mixOpen mixCut
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ =>
      (8 * (C : ℝ)) * ((2 * (M₀ : ℝ)) * (Cg * E))) ?_).trans ?_)
  · intro f _
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ =>
        (2 * (M₀ : ℝ)) * (Cg * E)) ?_).trans ?_)
    · intro c hc
      have hc0 : c ≠ 0 := by
        have := (mem_Icc.mp hc).1
        omega
      split_ifs
      · rw [← sum_sub_distrib]
        refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => Cg * E) ?_).trans ?_)
        · intro m _
          rw [← mul_sub, norm_mul]
          refine (mul_le_mul (hWc C K c m) (hinner hK hB hd1 hd2 hR hY L t f m)
            (norm_nonneg _) (by positivity)).trans_eq ?_
          rw [← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hc0)]
        · rw [sum_const, nsmul_eq_mul, card_nz, Nat.cast_mul, Nat.cast_ofNat]
      · rw [sub_zero, norm_zero]
        positivity
    · rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
  · rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    dsimp [E]
    ring_nf
    exact le_rfl

private theorem mix_cut_of_exp (a k : ℕ) (hk : a + 2 = k)
    (ha : (1 / 10^9 : ℝ) * (a : ℝ) = 40) :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {t : ℤ} {v B : ℝ} {d d' : ℕ},
      F ≤ H^2 → 0 < C → C ≤ H^2 → 0 < K → K ≤ H^2 →
      0 < B → B ≤ (H:ℝ)^2 → K ≤ d → d ≤ 2*K →
      let M₀ := ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊
      let Y₀ := ⌈(H:ℝ)^(1/10^9:ℝ)*B⌉₊
      ‖mixOpen L F C K t v B d d' M₀ - mixCut L F C K t v B d d' M₀ Y₀‖ ≤
        (1+|v|)^k * (H:ℝ)^(-(10:ℝ)) := by
  obtain ⟨A, hA, hdiff⟩ := mix_diff_bound a
  refine eventually_atTop.mpr ⟨max 1 ⌈A⌉₊, fun H hH => ?_⟩
  intro L F C K t v B d d' hF _ hC hK hKH hB hBH hd1 hd2 M₀ Y₀
  have hH1_nat : 1 ≤ H := le_of_max_le_left hH
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1_nat
  have hHpos : (0 : ℝ) < (H : ℝ) := zero_lt_one.trans_le hH1
  have hAH : A ≤ (H : ℝ) ^ (19 : ℝ) := by
    have hA1 : A ≤ (H : ℝ) :=
      (Nat.le_ceil A).trans (by exact_mod_cast le_of_max_le_right hH)
    exact hA1.trans ((Real.rpow_one (H : ℝ)).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)))
  let R := (H : ℝ) ^ (1 / 10^9 : ℝ)
  have hRpos : 0 < R := Real.rpow_pos_of_pos hHpos _
  have hRH : R ≤ (H : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)).trans_eq (Real.rpow_one _)
  have hRa : R ^ a = (H : ℝ) ^ (40 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hHpos.le, ha]
  have hRY : R ≤ (Y₀ : ℝ) * (1 / B) := by
    have hceil : R * B ≤ (Y₀ : ℝ) := Nat.le_ceil (R * B)
    calc
      R = (R * B) * (1 / B) := by rw [mul_assoc, mul_one_div_cancel hB.ne', mul_one]
      _ ≤ (Y₀ : ℝ) * (1 / B) := mul_le_mul_of_nonneg_right hceil (by positivity)
  have hM₀ : (M₀ : ℝ) ≤ (H : ℝ) ^ 3 := by
    have hMK : R * (K : ℝ) ≤ ((H ^ 3 : ℕ) : ℝ) := by
      have hKr : (K : ℝ) ≤ (H : ℝ) ^ 2 := by exact_mod_cast hKH
      calc
        R * (K : ℝ) ≤ (H : ℝ) * (H : ℝ) ^ 2 :=
          mul_le_mul hRH hKr (Nat.cast_nonneg _) hHpos.le
        _ = ((H ^ 3 : ℕ) : ℝ) := by push_cast; ring
    have hm : M₀ ≤ H ^ 3 := Nat.ceil_le.mpr hMK
    exact_mod_cast hm
  have hnum : (F : ℝ) * (C : ℝ) * (M₀ : ℝ) * B ^ 2 ≤ (H : ℝ) ^ (11 : ℝ) := by
    have hFr : (F : ℝ) ≤ (H : ℝ) ^ 2 := by exact_mod_cast hF
    have hCr : (C : ℝ) ≤ (H : ℝ) ^ 2 := by exact_mod_cast hC
    have hBr : B ^ 2 ≤ ((H : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hB.le hBH 2
    calc
      (F : ℝ) * (C : ℝ) * (M₀ : ℝ) * B ^ 2
        ≤ (H : ℝ) ^ 2 * (H : ℝ) ^ 2 * (H : ℝ) ^ 3 * ((H : ℝ) ^ 2) ^ 2 := by gcongr
      _ = (H : ℝ) ^ (11 : ℕ) := by ring
      _ = (H : ℝ) ^ (11 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
  have hb := hdiff (L := L) (F := F) (C := C) (t := t) (v := v) (d' := d') (M₀ := M₀)
    hK hB hd1 hd2 hRpos hRY
  rw [hk, hRa] at hb
  let V := (1 + |v|) ^ k
  have hV : 0 ≤ V := by unfold V; positivity
  refine hb.trans ?_
  calc
    A * V * ((F : ℝ) * (C : ℝ) * (M₀ : ℝ) * B ^ 2 / (H : ℝ) ^ (40 : ℝ))
      = V * (A * ((F : ℝ) * (C : ℝ) * (M₀ : ℝ) * B ^ 2) / (H : ℝ) ^ (40 : ℝ)) := by ring
    _ ≤ V * ((H : ℝ) ^ (19 : ℝ) * (H : ℝ) ^ (11 : ℝ) / (H : ℝ) ^ (40 : ℝ)) := by gcongr
    _ = V * (H : ℝ) ^ (-(10 : ℝ)) := by
      rw [← Real.rpow_add hHpos, ← Real.rpow_sub hHpos]
      norm_num

theorem mix_cut :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {t : ℤ} {v B : ℝ} {d d' : ℕ},
      F ≤ H^2 → 0 < C → C ≤ H^2 → 0 < K → K ≤ H^2 →
      0 < B → B ≤ (H:ℝ)^2 → K ≤ d → d ≤ 2*K →
      let M₀ := ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊
      let Y₀ := ⌈(H:ℝ)^(1/10^9:ℝ)*B⌉₊
      ‖mixOpen L F C K t v B d d' M₀ - mixCut L F C K t v B d d' M₀ Y₀‖ ≤
        (1+|v|)^(40000000002 : ℕ) * (H:ℝ)^(-(10:ℝ)) :=
  mix_cut_of_exp 40000000000 40000000002 (by norm_num) (by norm_num)

end BB.First
end

end

/- MixMobius -/
section

/-!
Möbius inversion removing the second coprimality condition `c.Coprime d'`
from `mixCut`, reducing it to divisor-indexed sums `mixDir`.
The Möbius indicator sum and norm bound adapt `UnitFiberSieve` and `SecondOuter`
from `Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise`.
-/

open Finset BB.Second
noncomputable section
namespace BB.First

private theorem w_zero_of_gt {C c : ℕ} (hC : 0 < C) (hc : 8 * C < c) :
    w ((c : ℝ) / C) = 0 := by
  by_contra hn
  have hu := (div_le_iff₀ (by positivity : (0 : ℝ) < C)).mp (w_support hn).2
  have hlt : 8 * (C : ℝ) < (c : ℝ) := by exact_mod_cast hc
  linarith

private theorem Wc_zero_of_gt {C K c : ℕ} (m : ℤ) (hC : 0 < C) (hc : 8 * C < c) :
    Wc C K c m = 0 := by
  rw [Wc, w_zero_of_gt hC hc, zero_mul, zero_div]

private theorem moebius_coprime {d' : ℕ} (hd' : 0 < d') (c : ℕ) :
    (∑ s ∈ d'.divisors.filter (· ∣ c), (ArithmeticFunction.moebius s : ℂ)) =
      if c.Coprime d' then 1 else 0 := by
  have hs : d'.divisors.filter (· ∣ c) = (c.gcd d').divisors := by
    ext s
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hd'.ne',
      (Nat.gcd_pos_of_pos_right c hd').ne', ne_eq, not_false_eq_true, true_and, and_comm]
  rw [hs, ← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  simp only [Nat.coprime_iff_gcd_eq_one, Int.cast_ite, Int.cast_zero, Int.cast_one]

private theorem sum_div_reindex {N s : ℕ} (hs : 0 < s) (A : ℕ → ℂ)
    (hA : ∀ c, N < c → A c = 0) :
    (∑ c ∈ (Icc 1 N).filter (s ∣ ·), A c) = ∑ y ∈ Icc 1 N, A (s * y) := by
  have hrhs : (∑ y ∈ (Icc 1 N).filter (fun y => s * y ≤ N), A (s * y)) =
      ∑ y ∈ Icc 1 N, A (s * y) := by
    refine sum_subset (filter_subset _ _) fun y hy hnot => ?_
    rw [mem_filter] at hnot
    exact hA (s * y) (lt_of_not_ge fun hle => hnot ⟨hy, hle⟩)
  rw [← hrhs]
  symm
  refine sum_bij (fun y _ => s * y) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    obtain ⟨hyI, hle⟩ := mem_filter.mp hy
    obtain ⟨hy1, _⟩ := mem_Icc.mp hyI
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hs hy1, hle⟩, dvd_mul_right s y⟩
  · intro y₁ _ y₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hs h
  · intro c hc
    obtain ⟨hcI, hdvd⟩ := mem_filter.mp hc
    obtain ⟨hc1, hcN⟩ := mem_Icc.mp hcI
    have hmul : s * (c / s) = c := Nat.mul_div_cancel' hdvd
    have hq1 : 1 ≤ c / s := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hmul
      omega
    exact ⟨c / s, mem_filter.mpr ⟨mem_Icc.mpr ⟨hq1, (Nat.div_le_self c s).trans hcN⟩,
      hmul.le.trans hcN⟩, hmul⟩

private theorem mixLine_eq_zero_of_not_coprime (C K d s : ℕ) (m n : ℤ)
    (hns : ¬ d.Coprime s) :
    mixLine C K d s m n = 0 := by
  unfold mixLine
  refine sum_eq_zero fun y _ => ite_eq_right fun hcop => ?_
  exact hns (Nat.coprime_mul_iff_left.mp hcop).1.symm

private theorem c_sum_moebius (C K d d' : ℕ) (m n : ℤ) (hC : 0 < C) (hd' : 0 < d') :
    (∑ c ∈ Icc 1 (8 * C),
      if c.Coprime d ∧ c.Coprime d' then Wc C K c m * mixKlo d c m n else 0) =
      ∑ s ∈ d'.divisors.filter (fun s => d.Coprime s),
        (ArithmeticFunction.moebius s : ℂ) * mixLine C K d s m n := by
  let A : ℕ → ℂ := fun c => if c.Coprime d then Wc C K c m * mixKlo d c m n else 0
  have hA : ∀ c, 8 * C < c → A c = 0 := by
    intro c hc
    simp only [A, Wc_zero_of_gt m hC hc, zero_mul, ite_self]
  have hsplit (c : ℕ) :
      (if c.Coprime d ∧ c.Coprime d' then Wc C K c m * mixKlo d c m n else 0) =
        (if c.Coprime d' then (1 : ℂ) else 0) * A c := by
    dsimp only [A]
    split_ifs <;> first | tauto | simp only [one_mul, zero_mul]
  simp_rw [hsplit, ← moebius_coprime hd']
  calc
    (∑ c ∈ Icc 1 (8 * C),
        (∑ s ∈ d'.divisors.filter (· ∣ c), (ArithmeticFunction.moebius s : ℂ)) * A c)
      = ∑ c ∈ Icc 1 (8 * C), ∑ s ∈ d'.divisors,
          if s ∣ c then (ArithmeticFunction.moebius s : ℂ) * A c else 0 := by
        refine sum_congr rfl fun c _ => ?_
        rw [sum_filter, sum_mul]
        exact sum_congr rfl fun s _ => by split_ifs <;> simp
    _ = ∑ s ∈ d'.divisors,
          (ArithmeticFunction.moebius s : ℂ) * ∑ c ∈ (Icc 1 (8 * C)).filter (s ∣ ·), A c := by
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        rw [sum_filter, mul_sum]
        exact sum_congr rfl fun c _ => by split_ifs <;> simp
    _ = ∑ s ∈ d'.divisors,
          (ArithmeticFunction.moebius s : ℂ) * mixLine C K d s m n := by
        refine sum_congr rfl fun s hs => ?_
        rw [sum_div_reindex (Nat.pos_of_mem_divisors hs) A hA]
        rfl
    _ = ∑ s ∈ d'.divisors.filter (fun s => d.Coprime s),
          (ArithmeticFunction.moebius s : ℂ) * mixLine C K d s m n := by
        symm
        refine sum_subset (filter_subset _ _) fun s hs hnot => ?_
        rw [mem_filter] at hnot
        have hns : ¬ d.Coprime s := fun hcop => hnot ⟨hs, hcop⟩
        rw [mixLine_eq_zero_of_not_coprime C K d s m n hns, mul_zero]

private theorem mixCut_eq_moebius (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d d' M₀ Y₀ : ℕ)
    (hC : 0 < C) (hd' : 0 < d') :
    mixCut L F C K t v B d d' M₀ Y₀ =
      ∑ s ∈ d'.divisors.filter (fun s => d.Coprime s),
        (ArithmeticFunction.moebius s : ℂ) * mixDir L F C K t v B d s M₀ Y₀ := by
  have hcell (f c : ℕ) :
      (if c.Coprime d ∧ c.Coprime d' then
        ∑ m ∈ nz M₀, Wc C K c m * ∑ h ∈ nz Y₀,
          mixHat K v B d h * mixKlo d c m ((L : ℤ) * t * f * h)
      else 0) =
        ∑ m ∈ nz M₀, ∑ h ∈ nz Y₀,
          mixHat K v B d h *
            (if c.Coprime d ∧ c.Coprime d' then
              Wc C K c m * mixKlo d c m ((L : ℤ) * t * f * h)
            else 0) := by
    by_cases hcop : c.Coprime d ∧ c.Coprime d'
    · simp only [ite_eq_left hcop, mul_sum]
      refine sum_congr rfl fun m _ => sum_congr rfl fun h _ => ?_
      ring
    · simp only [ite_eq_right hcop, mul_zero, sum_const_zero]
  have hlhs :
      mixCut L F C K t v B d d' M₀ Y₀ =
        ∑ f ∈ Icc 1 F, ∑ m ∈ nz M₀, ∑ h ∈ nz Y₀,
          mixHat K v B d h *
            ∑ s ∈ d'.divisors.filter (fun s => d.Coprime s),
              (ArithmeticFunction.moebius s : ℂ) * mixLine C K d s m ((L : ℤ) * t * f * h) := by
    unfold mixCut
    refine sum_congr rfl fun f _ => ?_
    simp_rw [hcell f]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [← mul_sum, c_sum_moebius C K d d' m ((L : ℤ) * t * f * h) hC hd']
  rw [hlhs]
  symm
  unfold mixDir
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  exact sum_congr rfl fun s _ => mul_left_comm _ _ _

theorem mix_mobius (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d d' M₀ Y₀ : ℕ)
    (hC : 0 < C) (hd' : 0 < d') :
    ‖mixCut L F C K t v B d d' M₀ Y₀‖ ≤
      ∑ s ∈ d'.divisors.filter (fun s => d.Coprime s),
        ‖mixDir L F C K t v B d s M₀ Y₀‖ := by
  rw [mixCut_eq_moebius L F C K t v B d d' M₀ Y₀ hC hd']
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  rw [norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := s)

end BB.First
end

end

/- MixSigns -/
section

/-! Sign splitting for the mixed frequency sum `mixDir` into the four signed
pieces `mixPiece` with `τ, σ ∈ {1, -1}`. The `nz` splitting follows the pattern
of `BB.Second.nz_abs_sum` in
`Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.DualZeroBase`. -/

open Finset BB.Second
noncomputable section
namespace BB.First

private theorem nz_sum_eq (M : ℕ) (g : ℤ → ℂ) :
    (∑ i ∈ nz M, g i) =
      (∑ i ∈ Icc 1 M, g (1 * (i : ℤ))) + (∑ i ∈ Icc 1 M, g ((-1) * (i : ℤ))) := by
  let pos : ℕ → ℤ := fun n => 1 * (n : ℤ)
  let neg : ℕ → ℤ := fun n => (-1) * (n : ℤ)
  have he : nz M = (Icc 1 M).image pos ∪ (Icc 1 M).image neg := by
    ext z
    simp only [nz, mem_erase, mem_Icc, mem_union, mem_image, pos, neg]
    constructor
    · rintro ⟨hz, hl, hu⟩
      by_cases h : 0 < z
      · exact Or.inl ⟨z.toNat, by omega, by omega⟩
      · exact Or.inr ⟨(-z).toNat, by omega, by omega⟩
    · rintro (⟨i, ⟨hi, hi'⟩, rfl⟩ | ⟨i, ⟨hi, hi'⟩, rfl⟩) <;> omega
  have hd : Disjoint ((Icc 1 M).image pos) ((Icc 1 M).image neg) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨j, hj, h⟩ := mem_image.mp hz'
    dsimp [pos, neg] at h
    have hi1 := (mem_Icc.mp hi).1
    have hj1 := (mem_Icc.mp hj).1
    omega
  rw [he, sum_union hd, sum_image, sum_image]
  · intro i _ j _ h
    dsimp [neg] at h
    omega
  · intro i _ j _ h
    dsimp [pos] at h
    omega

private theorem mixPiece_eq (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d s M₀ Y₀ : ℕ) (τ σ : ℤ) :
    mixPiece L F C K t v B d s M₀ Y₀ τ σ =
      ∑ f ∈ Icc 1 F, ∑ m ∈ Icc 1 M₀, ∑ h ∈ Icc 1 Y₀,
        mixHat K v B d (σ * (h : ℤ)) *
          mixLine C K d s (τ * (m : ℤ)) ((L : ℤ) * t * (f : ℤ) * (σ * (h : ℤ))) := by
  unfold mixPiece mixCoeff
  have hinner : ∀ m ∈ Icc 1 M₀,
      (∑ n ∈ Icc 1 (F * Y₀),
        (∑ z ∈ ((Icc 1 F) ×ˢ (Icc 1 Y₀)).filter (fun z => z.1 * z.2 = n),
          mixHat K v B d (σ * (z.2 : ℤ))) *
          mixLine C K d s (τ * (m : ℤ)) ((L : ℤ) * t * σ * (n : ℤ))) =
      ∑ f ∈ Icc 1 F, ∑ h ∈ Icc 1 Y₀,
        mixHat K v B d (σ * (h : ℤ)) *
          mixLine C K d s (τ * (m : ℤ)) ((L : ℤ) * t * (f : ℤ) * (σ * (h : ℤ))) := by
    intro m _
    have hmul : ∀ n ∈ Icc 1 (F * Y₀),
        (∑ z ∈ ((Icc 1 F) ×ˢ (Icc 1 Y₀)).filter (fun z => z.1 * z.2 = n),
          mixHat K v B d (σ * (z.2 : ℤ))) *
          mixLine C K d s (τ * (m : ℤ)) ((L : ℤ) * t * σ * (n : ℤ)) =
        ∑ z ∈ ((Icc 1 F) ×ˢ (Icc 1 Y₀)).filter (fun z => z.1 * z.2 = n),
          mixHat K v B d (σ * (z.2 : ℤ)) *
            mixLine C K d s (τ * (m : ℤ)) ((L : ℤ) * t * (z.1 : ℤ) * (σ * (z.2 : ℤ))) := by
      intro n _
      rw [sum_mul]
      refine sum_congr rfl fun z hz => ?_
      have hzn : z.1 * z.2 = n := (mem_filter.mp hz).2
      have harg : (L : ℤ) * t * σ * (n : ℤ) = (L : ℤ) * t * (z.1 : ℤ) * (σ * (z.2 : ℤ)) := by
        rw [← hzn, Nat.cast_mul]
        ring
      rw [harg]
    rw [sum_congr rfl hmul]
    rw [sum_fiberwise_of_maps_to (g := fun z : ℕ × ℕ => z.1 * z.2)]
    · rw [sum_product]
    · intro z hz
      rw [mem_product, mem_Icc, mem_Icc] at hz
      rw [mem_Icc]
      exact ⟨Nat.mul_le_mul hz.1.1 hz.2.1, Nat.mul_le_mul hz.1.2 hz.2.2⟩
  rw [sum_congr rfl hinner, sum_comm]

theorem mix_signs (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d s M₀ Y₀ : ℕ)
    {E : ℝ} (h : ∀ τ σ : ℤ, |τ| = 1 → |σ| = 1 →
      ‖mixPiece L F C K t v B d s M₀ Y₀ τ σ‖ ≤ E) :
    ‖mixDir L F C K t v B d s M₀ Y₀‖ ≤ 4*E := by
  have hsplit : mixDir L F C K t v B d s M₀ Y₀ =
      (mixPiece L F C K t v B d s M₀ Y₀ 1 1 + mixPiece L F C K t v B d s M₀ Y₀ 1 (-1)) +
      (mixPiece L F C K t v B d s M₀ Y₀ (-1) 1 + mixPiece L F C K t v B d s M₀ Y₀ (-1) (-1)) := by
    rw [mixDir]
    have h1 : ∀ f ∈ Icc 1 F,
        (∑ m ∈ nz M₀, ∑ h ∈ nz Y₀,
          mixHat K v B d h * mixLine C K d s m ((L : ℤ) * t * (f : ℤ) * h)) =
        ((∑ m ∈ Icc 1 M₀, ∑ h ∈ Icc 1 Y₀,
            mixHat K v B d (1 * (h : ℤ)) *
              mixLine C K d s (1 * (m : ℤ)) ((L : ℤ) * t * (f : ℤ) * (1 * (h : ℤ)))) +
          (∑ m ∈ Icc 1 M₀, ∑ h ∈ Icc 1 Y₀,
            mixHat K v B d ((-1) * (h : ℤ)) *
              mixLine C K d s (1 * (m : ℤ)) ((L : ℤ) * t * (f : ℤ) * ((-1) * (h : ℤ))))) +
        ((∑ m ∈ Icc 1 M₀, ∑ h ∈ Icc 1 Y₀,
            mixHat K v B d (1 * (h : ℤ)) *
              mixLine C K d s ((-1) * (m : ℤ)) ((L : ℤ) * t * (f : ℤ) * (1 * (h : ℤ)))) +
          (∑ m ∈ Icc 1 M₀, ∑ h ∈ Icc 1 Y₀,
            mixHat K v B d ((-1) * (h : ℤ)) *
              mixLine C K d s ((-1) * (m : ℤ)) ((L : ℤ) * t * (f : ℤ) * ((-1) * (h : ℤ))))) := by
      intro f _
      rw [nz_sum_eq M₀]
      simp_rw [nz_sum_eq Y₀, sum_add_distrib]
    rw [sum_congr rfl h1]
    simp_rw [sum_add_distrib, ← mixPiece_eq]
  rw [hsplit]
  have h11 := h 1 1 (by norm_num) (by norm_num)
  have h1m := h 1 (-1) (by norm_num) (by norm_num)
  have hm1 := h (-1) 1 (by norm_num) (by norm_num)
  have hmm := h (-1) (-1) (by norm_num) (by norm_num)
  calc
    ‖(mixPiece L F C K t v B d s M₀ Y₀ 1 1 + mixPiece L F C K t v B d s M₀ Y₀ 1 (-1)) +
        (mixPiece L F C K t v B d s M₀ Y₀ (-1) 1 + mixPiece L F C K t v B d s M₀ Y₀ (-1) (-1))‖
      ≤ ‖mixPiece L F C K t v B d s M₀ Y₀ 1 1 + mixPiece L F C K t v B d s M₀ Y₀ 1 (-1)‖ +
        ‖mixPiece L F C K t v B d s M₀ Y₀ (-1) 1 + mixPiece L F C K t v B d s M₀ Y₀ (-1) (-1)‖ :=
        norm_add_le _ _
    _ ≤ (‖mixPiece L F C K t v B d s M₀ Y₀ 1 1‖ + ‖mixPiece L F C K t v B d s M₀ Y₀ 1 (-1)‖) +
        (‖mixPiece L F C K t v B d s M₀ Y₀ (-1) 1‖ + ‖mixPiece L F C K t v B d s M₀ Y₀ (-1) (-1)‖) :=
        by exact add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ ≤ 4 * E := by linarith

end BB.First
end

end

/- MixBound -/
section

/-! The mixed term with one vanishing frequency. The second coprimality
condition is expanded over divisors before we apply the spectral estimate. -/
open Filter Finset
noncomputable section
namespace BB.First

lemma mix_finite :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K d d' M₀ Y₀ : ℕ} {B v : ℝ} {t : ℤ},
    MixRange H L F C K d M₀ Y₀ B → d' ≤ 2*K → Odd d' → L.Coprime d' →
    |t| = 1 → ‖mixCut L F C K t v B d d' M₀ Y₀‖ ≤
      mixE H ^ 206 * (H:ℝ)^(1/4+1/100000:ℝ) * Real.sqrt K * F * B := by
  filter_upwards [mix_ambient,mix_piece] with H he hpiece
  intro L F C K d d' M₀ Y₀ B v t h hku ho hc ht
  let S := d'.divisors.filter (fun s => d.Coprime s)
  have hs : (S.card:ℝ) ≤ mixE H :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (he.divisors h.Kh hku)
  let Z := mixE H ^ 204 * (H:ℝ)^(1/4+1/100000:ℝ) * Real.sqrt K * F * B
  have hz : 0 ≤ Z := by have := h.Bp; unfold Z; positivity
  refine (mix_mobius L F C K t v B d d' M₀ Y₀ h.Cp ho.pos).trans ?_
  refine le_trans (b:=∑ _ ∈ S, 4*Z) (sum_le_sum ?_) ?_
  · intro s hs
    obtain ⟨hd,hdc⟩ := mem_filter.mp hs
    have hv := (Nat.mem_divisors.mp hd).1
    have hsl := (Nat.le_of_dvd ho.pos hv).trans hku
    have hcs := hc.of_dvd_right hv
    have hos : Odd s := by
      obtain ⟨u,hu⟩ := hv
      rw [hu] at ho
      exact (Nat.odd_mul.mp ho).1
    exact mix_signs _ _ _ _ _ _ _ _ _ _ _ fun _ _ hτ hσ =>
      hpiece h hsl hos hcs hdc ht hτ hσ
  · rw [sum_const,nsmul_eq_mul]
    have h4 : 4 ≤ mixE H := le_trans (by norm_num) he.large
    exact (mul_le_mul hs (mul_le_mul_of_nonneg_right h4 hz) (by positivity)
      he.pos.le).trans_eq (by unfold Z; ring)

private lemma mix_absorb {H K F : ℕ} {B X : ℝ}
    (h : MixAmbient H) (hK : 0 < K) (hF : 0 < F) (hb : 0 < B)
    (hB : 1 ≤ mixE H ^ 100 * B) (hX : 1 ≤ X) :
    X * (H:ℝ)^(-(10:ℝ)) +
      mixE H ^ 206 * (H:ℝ)^(1/4+1/100000:ℝ) * Real.sqrt K * F * B ≤
        X * (H:ℝ)^(1/4+3/100000:ℝ) * Real.sqrt K * F * B := by
  have hH : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by have := h.big; omega)
  have hH0 : (0:ℝ) < H := zero_lt_one.trans_le hH
  have hE : 2 ≤ mixE H := le_trans (by norm_num) h.large
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  let Z := mixE H ^ 206 * (H:ℝ)^(1/4+1/100000:ℝ) * Real.sqrt K * F * B
  have hz : 1 ≤ Z := by
    have hk : 1 ≤ Real.sqrt (K:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hK)
    have hf : 1 ≤ (F:ℝ) := by exact_mod_cast hF
    have hz := Real.one_le_rpow hH (by norm_num : (0:ℝ) ≤ 1/4+1/100000)
    refine hB.trans (mul_le_mul_of_nonneg_right ?_ hb.le)
    exact (pow_le_pow_right₀ h.one (by decide : 100 ≤ 206)).trans
      (le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hz hk) hf) |>.trans_eq
          (by ring))
  have hz' : (H:ℝ)^(-(10:ℝ)) ≤ Z :=
    (Real.rpow_le_one_of_one_le_of_nonpos hH (by norm_num)).trans hz
  have hpow : mixE H ^ 207 * (H:ℝ)^(1/4+1/100000:ℝ) ≤ (H:ℝ)^(1/4+3/100000:ℝ) := by
    rw [mixE,← Real.rpow_mul_natCast hH0.le,← Real.rpow_add hH0]
    exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  calc
    _ ≤ X*Z + X*Z := add_le_add (mul_le_mul_of_nonneg_left hz' hX0.le)
      (le_mul_of_one_le_left (zero_le_one.trans hz) hX)
    _ = 2*(X*Z) := by ring
    _ ≤ mixE H*(X*Z) := mul_le_mul_of_nonneg_right hE
      (mul_nonneg hX0.le (zero_le_one.trans hz))
    _ = X * (mixE H ^ 207 * (H:ℝ)^(1/4+1/100000:ℝ)) * Real.sqrt K * F * B := by
      unfold Z
      ring
    _ ≤ _ := by gcongr

theorem mix_bound :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {t : ℤ} {v B : ℝ} {d d' : ℕ},
      H ≤ 2*L → L ≤ H → 0 < F → F ≤ H^2 → 0 < C → C ≤ H^2 →
      0 < K → K ≤ H^2 → (H:ℝ)^(-(1/10000000:ℝ)) ≤ B → B ≤ (H:ℝ)^2 →
      (C:ℝ)^2 ≤ 10^9*(L:ℝ)*F*B → (L:ℝ)*F*B ≤ 10^9*(C:ℝ)^2 →
      4*(K:ℝ)^2 ≤ (H:ℝ)^(1/2:ℝ) → |t| = 1 →
      (K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
      (K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ L.Coprime d' ∧ Squarefree d') →
      let M₀ := ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊
      ‖mixOpen L F C K t v B d d' M₀‖ ≤
        (1+|v|)^(40000000002:ℕ) * (H:ℝ)^(1/4+3/100000:ℝ) * Real.sqrt K * F * B := by
  filter_upwards [mix_ambient,mix_finite,mix_cut] with H he hf hcut
  intro L F C K t v B d d' hhl hl hF hF' hC hC' hK hK' hb hb' hlo hhi hlev ht hd hd'
  let M₀ := ⌈mixE H * K⌉₊
  let Y₀ := ⌈mixE H * B⌉₊
  have hr := mix_range he hhl hl hF hF' hC hC' hK hK' hb hb' hlo hhi hlev hd
  have h₁ := hcut (L:=L) (d':=d') (v:=v) (t:=t) hF' hC hC' hK hK' hr.Bp hb' hd.1 hd.2.1
  have h₂ := hf (v:=v) hr hd'.2.1 hd'.2.2.1 hd'.2.2.2.1 ht
  have hX : 1 ≤ (1+|v|)^(40000000002 : ℕ) :=
    one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  exact (norm_le_norm_sub_add (mixOpen L F C K t v B d d' M₀)
    (mixCut L F C K t v B d d' M₀ Y₀)).trans
    ((add_le_add h₁ h₂).trans (mix_absorb he hK hF hr.Bp hr.Bo hX))

end BB.First

end

end
