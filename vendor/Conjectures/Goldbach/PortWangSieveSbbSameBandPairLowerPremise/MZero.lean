import Mathlib
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.FirstPoisson
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.DualZero
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SelSlow
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MCutWeight
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.FirstLarge

/- MZeroSample -/
section

/-! Sampling bound for the quadratic rolloff cap on multiples of `a`. -/

open Finset Filter
noncomputable section
namespace BB.First

def roll (B : ℝ) (h : ℤ) : ℝ := 1 + |(h : ℝ) / B|

def cap (B : ℝ) (h : ℤ) : ℝ := if h = 0 then 0 else ((roll B h)⁻¹) ^ 2

theorem cap_sample {B : ℝ} (hB : 0 < B) {a : ℕ} (ha : 0 < a) :
    Summable (fun h : ℤ => if (a : ℤ) ∣ h then cap B h else 0) ∧
      (∑' h : ℤ, if (a : ℤ) ∣ h then cap B h else 0) ≤ 2 * B / a := by
  let f : ℤ → ℝ := fun h => if (a : ℤ) ∣ h then cap B h else 0
  have hcap_nonneg : ∀ h : ℤ, 0 ≤ cap B h := by
    intro h
    unfold cap
    split_ifs <;> positivity
  have hf_le_cap : ∀ h : ℤ, f h ≤ cap B h := by
    intro h
    dsimp only [f]
    split_ifs
    · exact le_rfl
    · exact hcap_nonneg h
  have hf_nonneg : ∀ h : ℤ, 0 ≤ f h := by
    intro h
    dsimp only [f]
    split_ifs
    · exact hcap_nonneg h
    · exact le_rfl
  set δ : ℝ := (a : ℝ) / B
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have haZ : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  have hδ : 0 < δ := div_pos haR hB
  let g : ℕ → ℝ := fun n => (1 + (n : ℝ) * δ)⁻¹
  have hstep : ∀ n : ℕ, ((1 + ((n + 1 : ℕ) : ℝ) * δ)⁻¹) ^ 2 ≤ δ⁻¹ * (g n - g (n + 1)) := by
    intro n
    dsimp only [g]
    have hx : 0 < 1 + (n : ℝ) * δ := by positivity
    have hy : 0 < 1 + ((n + 1 : ℕ) : ℝ) * δ := by positivity
    have hxy : 1 + (n : ℝ) * δ ≤ 1 + ((n + 1 : ℕ) : ℝ) * δ := by
      push_cast
      linarith
    have hdiff : δ⁻¹ * ((1 + (n : ℝ) * δ)⁻¹ - (1 + ((n + 1 : ℕ) : ℝ) * δ)⁻¹) =
        ((1 + (n : ℝ) * δ) * (1 + ((n + 1 : ℕ) : ℝ) * δ))⁻¹ := by
      field_simp
      push_cast
      ring
    rw [hdiff, inv_pow]
    exact inv_anti₀ (mul_pos hx hy) (by nlinarith)
  have hrange_bound : ∀ N : ℕ,
      ∑ n ∈ range N, ((1 + ((n + 1 : ℕ) : ℝ) * δ)⁻¹) ^ 2 ≤ B / a := by
    intro N
    calc
      ∑ n ∈ range N, ((1 + ((n + 1 : ℕ) : ℝ) * δ)⁻¹) ^ 2
          ≤ ∑ n ∈ range N, δ⁻¹ * (g n - g (n + 1)) := sum_le_sum fun n _ => hstep n
      _ = δ⁻¹ * ∑ n ∈ range N, (g n - g (n + 1)) := by rw [← mul_sum]
      _ = δ⁻¹ * (g 0 - g N) := by rw [sum_range_sub']
      _ ≤ δ⁻¹ * 1 := by
        gcongr
        have hgN : 0 ≤ g N := by dsimp only [g]; positivity
        have hg0 : g 0 = 1 := by simp [g]
        linarith
      _ = B / a := by simp [δ]
  have hcap_pos : ∀ n : ℕ, cap B ((a : ℤ) * (n + 1 : ℕ)) =
      ((1 + ((n + 1 : ℕ) : ℝ) * δ)⁻¹) ^ 2 := by
    intro n
    have hne : (a : ℤ) * (n + 1 : ℕ) ≠ 0 := by positivity
    rw [cap, ite_eq_right hne, roll]
    congr 3
    have hval : (((a : ℤ) * (n + 1 : ℕ) : ℤ) : ℝ) / B = ((n + 1 : ℕ) : ℝ) * δ := by
      simp only [δ]
      push_cast
      ring
    rw [hval, abs_of_nonneg (by positivity)]
  have hcap_neg : ∀ n : ℕ, cap B (-((a : ℤ) * (n + 1 : ℕ))) =
      ((1 + ((n + 1 : ℕ) : ℝ) * δ)⁻¹) ^ 2 := by
    intro n
    have hne : -((a : ℤ) * (n + 1 : ℕ)) ≠ 0 := by
      have : (a : ℤ) * (n + 1 : ℕ) ≠ 0 := by positivity
      exact neg_ne_zero.mpr this
    rw [cap, ite_eq_right hne, roll]
    congr 3
    have hval : ((-((a : ℤ) * (n + 1 : ℕ)) : ℤ) : ℝ) / B = -(((n + 1 : ℕ) : ℝ) * δ) := by
      simp only [δ]
      push_cast
      ring
    rw [hval, abs_neg, abs_of_nonneg (by positivity)]
  have hpos_inj : Function.Injective (fun n : ℕ => (a : ℤ) * (n + 1 : ℕ)) := by
    intro i j hij
    have h' : ((i + 1 : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) :=
      mul_left_cancel₀ (ne_of_gt haZ) hij
    omega
  have hfin : ∀ s : Finset ℤ, ∑ h ∈ s, f h ≤ 2 * B / a := by
    intro s
    let N : ℕ := s.sup Int.natAbs
    let posS : Finset ℤ := (range N).image fun n : ℕ => (a : ℤ) * (n + 1 : ℕ)
    let negS : Finset ℤ := (range N).image fun n : ℕ => -((a : ℤ) * (n + 1 : ℕ))
    have hdisj : Disjoint posS negS := by
      rw [disjoint_left]
      intro h hp hn
      rcases mem_image.mp hp with ⟨i, _, rfl⟩
      rcases mem_image.mp hn with ⟨j, _, hj⟩
      have h1 : (0 : ℤ) < (a : ℤ) * (i + 1 : ℕ) := by positivity
      have h2 : (0 : ℤ) < (a : ℤ) * (j + 1 : ℕ) := by positivity
      omega
    have hsub : s.filter (fun h => f h ≠ 0) ⊆ posS ∪ negS := by
      intro h hh
      rw [mem_filter] at hh
      obtain ⟨hs, hnz⟩ := hh
      have hdiv : (a : ℤ) ∣ h := by
        by_contra hnd
        exact hnz (by simp [f, hnd])
      have hh0 : h ≠ 0 := by
        intro h0
        exact hnz (by simp [f, cap, h0])
      obtain ⟨k, rfl⟩ := hdiv
      have hk0 : k ≠ 0 := fun hk => hh0 (by simp [hk])
      have hleN : ((a : ℤ) * k).natAbs ≤ N := le_sup (f := Int.natAbs) hs
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hleN
      have hk_le : k.natAbs ≤ N := le_trans (Nat.le_mul_of_pos_left k.natAbs ha) hleN
      have hk_pos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
      have hmem : k.natAbs - 1 ∈ range N := mem_range.mpr (by omega)
      rw [mem_union]
      by_cases hkn : 0 ≤ k
      · left
        refine mem_image.mpr ⟨k.natAbs - 1, hmem, ?_⟩
        have : ((k.natAbs - 1 + 1 : ℕ) : ℤ) = k := by omega
        rw [this]
      · right
        refine mem_image.mpr ⟨k.natAbs - 1, hmem, ?_⟩
        have : -((k.natAbs - 1 + 1 : ℕ) : ℤ) = k := by omega
        rw [← mul_neg, this]
    have hpos : ∑ h ∈ posS, f h ≤ B / a := by
      calc
        ∑ h ∈ posS, f h
            = ∑ n ∈ range N, f ((a : ℤ) * (n + 1 : ℕ)) :=
              sum_image (fun i _ j _ hij => hpos_inj hij)
        _ ≤ ∑ n ∈ range N, cap B ((a : ℤ) * (n + 1 : ℕ)) :=
              sum_le_sum fun n _ => hf_le_cap _
        _ = ∑ n ∈ range N, ((1 + ((n + 1 : ℕ) : ℝ) * δ)⁻¹) ^ 2 :=
              sum_congr rfl fun n _ => hcap_pos n
        _ ≤ B / a := hrange_bound N
    have hneg : ∑ h ∈ negS, f h ≤ B / a := by
      calc
        ∑ h ∈ negS, f h
            = ∑ n ∈ range N, f (-((a : ℤ) * (n + 1 : ℕ))) :=
              sum_image (fun i _ j _ hij => hpos_inj (neg_inj.mp hij))
        _ ≤ ∑ n ∈ range N, cap B (-((a : ℤ) * (n + 1 : ℕ))) :=
              sum_le_sum fun n _ => hf_le_cap _
        _ = ∑ n ∈ range N, ((1 + ((n + 1 : ℕ) : ℝ) * δ)⁻¹) ^ 2 :=
              sum_congr rfl fun n _ => hcap_neg n
        _ ≤ B / a := hrange_bound N
    calc
      ∑ h ∈ s, f h
          = ∑ h ∈ s.filter (fun h => f h ≠ 0), f h := (sum_filter_ne_zero s).symm
      _ ≤ ∑ h ∈ posS ∪ negS, f h := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf_nonneg _
      _ = ∑ h ∈ posS, f h + ∑ h ∈ negS, f h := sum_union hdisj
      _ ≤ B / a + B / a := add_le_add hpos hneg
      _ = 2 * B / a := by ring
  have hsum : Summable f := summable_of_sum_le hf_nonneg hfin
  exact ⟨hsum, le_of_tendsto hsum.hasSum (Eventually.of_forall hfin)⟩

end BB.First
end

end

/- MZeroKernel -/
section

/-!
The product of the two characters is a Ramanujan character of frequency
n(d'h - dh'). Using the entire product dd' in the unit avoids any
squarefreeness condition. We pass through finite frequency sets so that
the arithmetic estimates are independent of the Fourier tails.
-/

open Finset Filter Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.WideZero
open scoped ComplexConjugate Topology FourierTransform SchwartzMap
noncomputable section
namespace BB.First

def mWave {c : ℕ} [NeZero c] (n : ℤ) (x : (ZMod c)ˣ) (d : ℕ) (h : ℤ) :=
  Second.phase c (n*h) ((x.val.val:ℤ)*d)

private lemma mWave_unit {c d : ℕ} [NeZero c] (hd : d.Coprime c)
    (n : ℤ) (x : (ZMod c)ˣ) (h : ℤ) :
    mWave n x d h = ZMod.stdAddChar ((n:ZMod c) * (h:ZMod c) *
      ((↑(ZMod.unitOfCoprime d hd)⁻¹ : ZMod c) * (↑x⁻¹:ZMod c))) := by
  rw [mWave,Second.phase_eq]
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime d hd]
  rw [← Units.val_mul, ZMod.inv_coe_unit, mul_inv_rev, Units.val_mul]

private lemma combine {c d d' : ℕ} [NeZero c] (hd : d.Coprime c) (hd' : d'.Coprime c)
    (n : ℤ) (x : (ZMod c)ˣ) (h h' : ℤ) :
    mWave n x d h * conj (mWave n x d' h') =
      ZMod.stdAddChar
        (((n*((d':ℤ)*h-(d:ℤ)*h'):ℤ):ZMod c) *
          (↑((ZMod.unitOfCoprime d hd * ZMod.unitOfCoprime d' hd')⁻¹) : ZMod c) * (↑x⁻¹:ZMod c)) := by
  rw [mWave_unit hd,mWave_unit hd',← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]
  congr 1
  let u := ZMod.unitOfCoprime d hd
  let v := ZMod.unitOfCoprime d' hd'
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, ← ZMod.coe_unitOfCoprime d hd,
    ← ZMod.coe_unitOfCoprime d' hd', mul_inv_rev, Units.val_mul]
  linear_combination
    -((n : ZMod c)*(h:ZMod c)*(↑u⁻¹ : ZMod c)*(↑x⁻¹ : ZMod c)) * v.mul_inv +
      ((n : ZMod c)*(h':ZMod c)*(↑v⁻¹ : ZMod c)*(↑x⁻¹ : ZMod c)) * u.mul_inv

def mKernel (c d d' : ℕ) (n h h' : ℤ) : ℂ :=
  if hc : c ≠ 0 then
    letI : NeZero c := ⟨hc⟩
    ∑ x : (ZMod c)ˣ, mWave n x d h * conj (mWave n x d' h')
  else 0

theorem norm_mKernel (c d d' : ℕ) (n h h' : ℤ) :
    ‖mKernel c d d' n h h'‖ ≤ (c:ℝ) := by
  by_cases hc : c = 0
  · simp [hc,mKernel]
  let : NeZero c := ⟨hc⟩
  rw [mKernel, dite_eq_left hc]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, RCLike.norm_conj, mWave, Second.phase_eq, AddChar.norm_apply,
    sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul,mul_one]
  exact_mod_cast Nat.totient_le c

theorem norm_mKernel_le {c d d' : ℕ} (hc : 0 < c) (hcop : c.Coprime (d*d'))
    {n h h' : ℤ} (hne : n*((d':ℤ)*h-(d:ℤ)*h') ≠ 0) :
    ‖mKernel c d d' n h h'‖ ≤ Second.ramCap 1 (n*((d':ℤ)*h-(d:ℤ)*h')).natAbs c := by
  let : NeZero c := ⟨hc.ne'⟩
  obtain ⟨hd,hd'⟩ := Nat.coprime_mul_iff_left.mp hcop.symm
  have he := hbWide_zero_majorant hne
    (ZMod.unitOfCoprime d hd * ZMod.unitOfCoprime d' hd')⁻¹
  simp only [kloostermanSum,zero_mul,zero_add] at he
  simp only [mKernel,dite_eq_left hc.ne',combine hd hd',Second.ramCap,one_mul]
  exact he

def mCoeff (G : 𝓢(ℝ,ℂ)) (B : ℝ) (h : ℤ) :=
  if h = 0 then 0 else 𝓕 (G : ℝ → ℂ) ((h:ℝ)/B)

def mPart (U V : ℤ → ℂ) (d d' : ℕ) (n : ℤ) (c : ℕ) (S : Finset ℤ) :=
  ∑ h ∈ S, ∑ h' ∈ S, U h * conj (V h') * mKernel c d d' n h h'

private lemma mPart_eq (U V : ℤ → ℂ) (d d' : ℕ) (n : ℤ) (c : ℕ) [NeZero c] (S : Finset ℤ) :
    mPart U V d d' n c S =
      ∑ x : (ZMod c)ˣ,
        (∑ h ∈ S, U h * mWave n x d h) * star (∑ h ∈ S, V h * mWave n x d' h) := by
  simp only [mPart, mKernel, dite_eq_left (NeZero.ne c), Complex.star_def, map_sum, map_mul,
    sum_mul, mul_sum]
  conv_rhs => arg 2; ext x; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro h _
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun h' _ => sum_congr rfl fun x _ => ?_
  ring

private lemma mCoeff_lim (G : 𝓢(ℝ,ℂ)) (B : ℝ)
    (hs : Summable (fun h : ℤ => ‖mCoeff G B h‖))
    {c : ℕ} [NeZero c] (x : (ZMod c)ˣ) (n : ℤ) (d : ℕ) :
    Tendsto (fun S : Finset ℤ => ∑ h ∈ S, mCoeff G B h * mWave n x d h)
      atTop (𝓝 (hSum G B n c x d)) := by
  have h : Summable (fun h => mCoeff G B h * mWave n x d h) := by
    apply Summable.of_norm
    simpa only [norm_mul, mWave, Second.phase_eq,AddChar.norm_apply,mul_one] using hs
  have he : hSum G B n c x d = ∑' h, mCoeff G B h * mWave n x d h := by
    refine tsum_congr fun h => ?_
    by_cases hh : h = 0 <;> simp [mCoeff,mWave,hh]
  rw [he]
  exact h.hasSum

theorem mPart_lim (L K : ℕ) (t : ℤ) (v B : ℝ) (f c d d' : ℕ) (hc : 0 < c)
    (hs : Summable (fun h : ℤ => ‖mCoeff (Separate.test (v*((d:ℝ)/K))) B h‖))
    (hs' : Summable (fun h : ℤ => ‖mCoeff (Separate.test (v*((d':ℝ)/K))) B h‖)) :
    Tendsto (mPart (mCoeff (Separate.test (v*((d:ℝ)/K))) B)
      (mCoeff (Separate.test (v*((d':ℝ)/K))) B) d d' ((L:ℤ)*t*f) c)
      atTop (𝓝 (inner L K t v B f c d d' 0)) := by
  let : NeZero c := ⟨hc.ne'⟩
  rw [inner_eq]
  simp only [Int.cast_zero, zero_mul, AddChar.map_zero_eq_one, one_mul]
  conv => arg 1; ext S; rw [mPart_eq]
  exact tendsto_finsetSum _ fun x _ =>
    (mCoeff_lim _ _ hs x _ _).mul (mCoeff_lim _ _ hs' x _ _).star

end BB.First
end

end

/- MZeroDiv -/
section

/-! Common-divisor harmonic bound for the zero frequency in the first completion,
using `BB.Second.ramCap_harm` (`DualZeroBase`), `BB.Spectrum.Sel.budget_eventually`
(`SelSlow`), and `Goldbach.Dyadic2k.HighModulus.card_divisors_le_rpow`
(`Dyadic2kLitHighModulusGhClosure.Part005`). -/

open Finset Filter Goldbach.Dyadic2k.HighModulus BB.Second BB.Spectrum.Sel

noncomputable section
namespace BB.First

theorem ram_bound (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {n Y : ℕ} {R S : ℝ},
      0 < n → Y ≤ H^10 → 1 ≤ R → 1 ≤ S → (n:ℝ) ≤ (H:ℝ)^50 * R * S →
      (∑ c ∈ Finset.Ioc 0 Y, BB.Second.ramCap 1 n c / c) ≤ (H:ℝ)^δ * R * S := by
  let η : ℝ := min 1 (δ / 100)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηδ : η ≤ δ / 100 := min_le_right _ _
  obtain ⟨B, hB⟩ := exists_nat_gt (1 / η)
  have hBp' : (0 : ℝ) < B := lt_trans (by positivity) hB
  have hBp : 0 < B := by exact_mod_cast hBp'
  have hBinv : 1 / (B : ℝ) ≤ η :=
    (one_div_le_one_div_of_le (by positivity : 0 < 1 / η) hB.le).trans_eq (one_div_one_div η)
  let C : ℝ := (B : ℝ) ^ (2 ^ B : ℕ)
  have hC0 : 0 ≤ C := by positivity
  have hτ : ∀ {n : ℕ}, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ η := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (card_divisors_le_rpow B n hBp hn.ne').trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hBinv) hC0)
  have ht : Tendsto (fun H : ℕ => (H : ℝ) ^ (2 * δ / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 2 * δ / 5)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, budget_eventually δ hδ,
    ht.eventually (eventually_ge_atTop C)] with H hH1_nat hbud hCH
  intro n Y R S hn hY hR hS hn_le
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH1_nat
  have hH0 : (0 : ℝ) < H := by positivity
  have hR0 : 0 ≤ R := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hlog_nonneg : 0 ≤ 1 + Real.log (Y : ℝ) := by
    have := Real.log_natCast_nonneg Y
    linarith
  have hlog : 1 + Real.log (Y : ℝ) ≤ (H : ℝ) ^ (δ / 10 : ℝ) := by
    rcases (Nat.zero_le Y).eq_or_lt with hY0 | hYp
    · rw [← hY0, Nat.cast_zero, Real.log_zero]
      linarith [hbud.const]
    · refine le_trans ?_ hbud.log
      have hY2 : Y ≤ 2 * H^10 := by omega
      gcongr
  have hn_rpow : (n : ℝ) ^ η ≤ (H : ℝ) ^ (δ / 2 : ℝ) * R * S := by
    have h1 : (n : ℝ) ^ η ≤ ((H : ℝ)^50 * R * S) ^ η :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le hη.le
    rw [Real.mul_rpow (by positivity) hS0, Real.mul_rpow (by positivity) hR0] at h1
    have hH_pow : ((H : ℝ)^50) ^ η ≤ (H : ℝ) ^ (δ / 2 : ℝ) := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg H)]
      apply Real.rpow_le_rpow_of_exponent_le hH1
      push_cast
      linarith
    have hR_pow : R ^ η ≤ R :=
      (Real.rpow_le_rpow_of_exponent_le hR hη1).trans_eq (Real.rpow_one R)
    have hS_pow : S ^ η ≤ S :=
      (Real.rpow_le_rpow_of_exponent_le hS hη1).trans_eq (Real.rpow_one S)
    exact h1.trans (mul_le_mul (mul_le_mul hH_pow hR_pow (by positivity) (by positivity))
      hS_pow (by positivity) (by positivity))
  have hdiv : (n.divisors.card : ℝ) ≤ (H : ℝ) ^ (2 * δ / 5 : ℝ) * ((H : ℝ) ^ (δ / 2 : ℝ) * R * S) := by
    calc
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ η := hτ hn
      _ ≤ C * ((H : ℝ) ^ (δ / 2 : ℝ) * R * S) :=
        mul_le_mul_of_nonneg_left hn_rpow hC0
      _ ≤ (H : ℝ) ^ (2 * δ / 5 : ℝ) * ((H : ℝ) ^ (δ / 2 : ℝ) * R * S) :=
        mul_le_mul_of_nonneg_right hCH (by positivity)
  have harm := ramCap_harm 1 Y hn
  rw [Nat.gcd_one_right, Nat.cast_one, mul_one] at harm
  refine harm.trans ?_
  calc
    (n.divisors.card : ℝ) * (1 + Real.log (Y : ℝ))
      ≤ ((H : ℝ) ^ (2 * δ / 5 : ℝ) * ((H : ℝ) ^ (δ / 2 : ℝ) * R * S)) * (H : ℝ) ^ (δ / 10 : ℝ) :=
        mul_le_mul hdiv hlog hlog_nonneg (by positivity)
    _ = ((H : ℝ) ^ (2 * δ / 5 : ℝ) * (H : ℝ) ^ (δ / 2 : ℝ) * (H : ℝ) ^ (δ / 10 : ℝ)) * R * S := by
        ring
    _ = (H : ℝ) ^ δ * R * S := by
        rw [← Real.rpow_add hH0, ← Real.rpow_add hH0]
        congr 2
        congr 1
        ring

end BB.First
end

end

/- MZeroArith -/
section

/-! The diagonal frequencies are multiples of d / gcd(d,d').
Off the diagonal, the extra cubic power of decay pays for the size of
each signed frequency in the divisor estimate. -/

open Finset Filter
open scoped ComplexConjugate Topology
noncomputable section
namespace BB.First

lemma roll_lower (B : ℝ) (h : ℤ) : 1 ≤ roll B h :=
  le_add_of_nonneg_right (abs_nonneg _)

lemma cap_nonneg (B : ℝ) (h : ℤ) : 0 ≤ cap B h := by
  unfold cap
  split <;> positivity

private lemma cap_upper (B : ℝ) (h : ℤ) : cap B h ≤ 1 := by
  rw [cap]
  split
  · exact zero_le_one
  have hr := roll_lower B h
  simpa using (pow_le_pow_left₀ (by positivity) (inv_le_one_of_one_le₀ hr) 2)

lemma caps {B : ℝ} (hB : 0 < B) : Summable (cap B) ∧ ∑' h, cap B h ≤ 2*B := by
  simpa using cap_sample hB (a:=1) one_pos

private lemma diag_dvd {d d' : ℕ} (hd : 0 < d) {h h' : ℤ}
    (he : (d':ℤ)*h = (d:ℤ)*h') : ((d / d.gcd d' : ℕ) : ℤ) ∣ h := by
  have hg := Nat.gcd_pos_of_pos_left d' hd
  rw [Int.natCast_dvd]
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  rw [← Nat.mul_dvd_mul_iff_left hg, ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left d d'), Nat.mul_div_cancel' (Nat.gcd_dvd_right d d')]
  exact ⟨h'.natAbs, by simpa only [Int.natAbs_mul,Int.natAbs_natCast] using (congrArg Int.natAbs he)⟩

private lemma diag_bound {d d' : ℕ} (hd : 0 < d) {B : ℝ} (hB : 0 < B)
    (S : Finset ℤ) :
    (∑ h ∈ S, ∑ h' ∈ S, if (d':ℤ)*h = (d:ℤ)*h' then cap B h else 0) ≤
      2 * B * (d.gcd d' : ℝ) / d := by
  have hg := Nat.gcd_pos_of_pos_left d' hd
  have hdiv : 0 < d / d.gcd d' := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) hg
  have hr : ((d / d.gcd d' : ℕ) : ℝ) * (d.gcd d' : ℝ) = d := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left d d')
  have hlim := cap_sample hB hdiv
  have he : 2 * B * (d.gcd d' : ℝ) / d = 2 * B / ((d / d.gcd d' : ℕ) : ℝ) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination 2 * B * hr
  rw [he]
  refine le_trans (sum_le_sum ?_) ((hlim.1.sum_le_tsum S (fun h _ => ?_)).trans hlim.2)
  · intro h _
    by_cases ht : ∃ h' ∈ S, (d':ℤ)*h = (d:ℤ)*h'
    · obtain ⟨k,hk,hk'⟩ := ht
      rw [sum_eq_single_of_mem k hk,ite_eq_left hk',ite_eq_left (diag_dvd hd hk')]
      intro l _ hne
      exact ite_eq_right (fun h₁ => hne (mul_left_cancel₀
        (by exact_mod_cast hd.ne' : (d:ℤ) ≠ 0) (h₁.symm.trans hk')))
    · rw [sum_eq_zero (fun h' hh => ite_eq_right (fun e => ht ⟨h',hh,e⟩))]
      split
      · exact cap_nonneg _ _
      exact le_rfl
  · split
    · exact cap_nonneg _ _
    exact le_rfl

private lemma size_bound {H L f d d' : ℕ} {t h h' : ℤ} {B : ℝ}
    (hH : 2 ≤ H) (hL : L ≤ H) (hf : f ≤ H^2)
    (hd : d ≤ 2*H^2) (hd' : d' ≤ 2*H^2) (ht : t = 1 ∨ t = -1)
    (hB : 0 < B) (hb : B ≤ (H:ℝ)^2) :
    (((L:ℤ)*t*f*((d':ℤ)*h-(d:ℤ)*h')).natAbs:ℝ) ≤
      (H:ℝ)^50 * roll B h * roll B h' := by
  have ht₁ : t.natAbs = 1 := by rcases ht with rfl|rfl <;> rfl
  have hp (z : ℤ) : (z.natAbs:ℝ) ≤ (H:ℝ)^2 * roll B z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (zero_le_one.trans (roll_lower B z)))
    rw [roll,abs_div,abs_of_pos hB,mul_add,mul_div_cancel₀ _ hB.ne',mul_one]
    simpa using le_add_of_nonneg_left (a := |(z:ℝ)|) hB.le
  have hpow : 4 * (H:ℝ)^7 ≤ (H:ℝ)^50 := by
    have hh : 2 ≤ (H:ℝ) := by exact_mod_cast hH
    calc
      _ ≤ (H:ℝ)^2 * (H:ℝ)^7 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = (H:ℝ)^9 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hcomb : (d':ℝ) * h.natAbs + (d:ℝ) * h'.natAbs ≤
      (2*(H:ℝ)^2) * ((H:ℝ)^2 * roll B h * roll B h') +
      (2*(H:ℝ)^2) * ((H:ℝ)^2 * roll B h * roll B h') := by
    have hs := roll_lower B h
    have hs' := roll_lower B h'
    refine add_le_add (mul_le_mul (by exact_mod_cast hd') ((hp h).trans ?_)
      (by positivity) (by positivity))
      (mul_le_mul (by exact_mod_cast hd) ((hp h').trans ?_) (by positivity) (by positivity))
    · exact le_mul_of_one_le_right (by positivity) hs'
    rw [mul_right_comm]
    exact le_mul_of_one_le_right (by positivity) hs
  have hl : (L:ℝ) ≤ H := by exact_mod_cast hL
  have hf' : (f:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast hf
  simp only [Int.natAbs_mul,ht₁,Int.natAbs_natCast,mul_one,Nat.cast_mul]
  have he := Nat.cast_le (α:=ℝ) |>.mpr (Int.natAbs_sub_le ((d':ℤ)*h) ((d:ℤ)*h'))
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,Nat.cast_add] at he
  have := roll_lower B h
  have := roll_lower B h'
  refine le_trans (mul_le_mul (mul_le_mul hl hf' (by positivity) (by positivity))
    (he.trans hcomb) (by positivity) (by positivity)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity))
  exact le_of_eq (by ring)

private def levelSet (C d d' : ℕ) := (Icc 1 (8*C)).filter (fun c => c.Coprime (d*d'))

private def CorrBound (H : ℕ) (δ : ℝ) : Prop :=
  ∀ {n Y : ℕ} {R S : ℝ},
    0 < n → Y ≤ H^10 → 1 ≤ R → 1 ≤ S → (n:ℝ) ≤ (H:ℝ)^50 * R * S →
      (∑ c ∈ Ioc 0 Y, Second.ramCap 1 n c / c) ≤ (H:ℝ)^δ * R * S

private lemma kernel_sum {H L f C d d' : ℕ} {t : ℤ} {B δ : ℝ}
    (hc : CorrBound H δ) (hH : 2 ≤ H) (hL₀ : 0 < L) (hL : L ≤ H)
    (hf₀ : 0 < f) (hf : f ≤ H^2) (hC : C ≤ H^2)
    (hd : d ≤ 2*H^2) (hd' : d' ≤ 2*H^2) (ht : t = 1 ∨ t = -1)
    (hB : 0 < B) (hb : B ≤ (H:ℝ)^2) (h h' : ℤ) :
    (∑ c ∈ levelSet C d d', ‖mKernel c d d' ((L:ℤ)*t*f) h h'‖ / c) ≤
      (H:ℝ)^δ * roll B h * roll B h' +
        (if (d':ℤ)*h = (d:ℤ)*h' then 8*(C:ℝ) else 0) := by
  by_cases he : (d':ℤ)*h = (d:ℤ)*h'
  · rw [ite_eq_left he]
    have hsub : (levelSet C d d').card ≤ 8*C := by
      have := card_filter_le (Icc 1 (8*C)) (fun c => c.Coprime (d*d'))
      simpa [levelSet, Nat.card_Icc] using this
    have hd₁ := roll_lower B h
    have hd₂ := roll_lower B h'
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    calc
      _ ≤ ∑ _c ∈ levelSet C d d', (1:ℝ) := sum_le_sum fun c hc' =>
        div_le_one_of_le₀ (norm_mKernel _ _ _ _ _ _) (by positivity)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast hsub
  rw [ite_eq_right he,add_zero]
  have hn : (L:ℤ)*t*f*((d':ℤ)*h-(d:ℤ)*h') ≠ 0 := by
    have ht₁ : t ≠ 0 := by omega
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr he)
  have hy : 8*C ≤ H^10 :=
    calc
      _ ≤ H^3 * H^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hH 3) hC
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have hl := hc (Int.natAbs_pos.mpr hn) hy (roll_lower B h) (roll_lower B h')
    (size_bound hH hL hf hd hd' ht hB hb)
  refine le_trans (sum_le_sum fun c hc' =>
    div_le_div_of_nonneg_right (norm_mKernel_le
      (mem_Icc.mp (mem_filter.mp hc').1).1 (mem_filter.mp hc').2 hn)
      (by positivity)) ?_
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) hl
  · exact fun c hc' => mem_Ioc.mpr (mem_Icc.mp (mem_filter.mp hc').1)
  exact fun c _ _ => div_nonneg (Second.ramCap_nonneg ..) (by positivity)

private lemma diag_finite {d d' K : ℕ} {B : ℝ} (hB : 0 < B) (hK : 0 < K) (hd : K ≤ d)
    (S : Finset ℤ) :
    (∑ h ∈ S, ∑ h' ∈ S, if (d':ℤ)*h = (d:ℤ)*h' then cap B h else 0) ≤
      2 * B * (d.gcd d' : ℝ) / K :=
  (diag_bound (hK.trans_le hd) hB S).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hd))

private lemma row {M δ B : ℝ} {H C d d' : ℕ} (hM : 0 ≤ M)
    (U V : ℤ → ℂ) (hu : ∀ h, ‖U h‖ * roll B h ≤ M * cap B h)
    (hv : ∀ h, ‖V h‖ * roll B h ≤ M * cap B h) (h h' : ℤ) :
    ‖U h‖ * ‖V h'‖ * ((H:ℝ)^δ * roll B h * roll B h' +
      (if (d':ℤ)*h = (d:ℤ)*h' then 8*(C:ℝ) else 0)) ≤
    M^2 * ((H:ℝ)^δ * (cap B h * cap B h') +
      (8*(C:ℝ)) * (if (d':ℤ)*h = (d:ℤ)*h' then cap B h else 0)) := by
  rw [mul_add,mul_add]
  refine add_le_add ?_ ?_
  · calc
      _ = (H:ℝ)^δ * ((‖U h‖ * roll B h) * (‖V h'‖ * roll B h')) := by ring
      _ ≤ (H:ℝ)^δ * ((M * cap B h) * (M * cap B h')) := by
        have := cap_nonneg B h
        have := roll_lower B h'
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hu h) (hv h') (by positivity)
          (by positivity)) (by positivity)
      _ = _ := by ring
  split
  · have huu := (le_mul_of_one_le_right (norm_nonneg _) (roll_lower B h)).trans (hu h)
    have hvv := ((le_mul_of_one_le_right (norm_nonneg _) (roll_lower B h')).trans
      (hv h')).trans (mul_le_of_le_one_right hM (cap_upper B h'))
    have := cap_nonneg B h
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul huu hvv (by positivity) (by positivity)) (by positivity)) ?_
    exact le_of_eq (by ring)
  simp

private lemma finite_reorder (U V : ℤ → ℂ) (C d d' : ℕ) (n : ℤ) (S : Finset ℤ) :
    (∑ c ∈ levelSet C d d', ‖mPart U V d d' n c S‖ / c) ≤
    ∑ h ∈ S, ∑ h' ∈ S,
      ‖U h‖ * ‖V h'‖ * (∑ c ∈ levelSet C d d', ‖mKernel c d d' n h h'‖ / c) := by
  simp only [mul_sum,mul_div_assoc']
  conv_rhs =>
    arg 2
    ext h
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun c _ => ?_
  rw [mPart]
  simp only [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul,RCLike.norm_conj]

private lemma finite_sum {H K C d d' : ℕ} {δ M B : ℝ}
    (hK : 0 < K) (hd : K ≤ d) (hB : 0 < B) (S : Finset ℤ) :
    (∑ h ∈ S, ∑ h' ∈ S, M^2 * ((H:ℝ)^δ * (cap B h * cap B h') +
      (8*(C:ℝ)) * (if (d':ℤ)*h = (d:ℤ)*h' then cap B h else 0))) ≤
      M^2 * ((H:ℝ)^δ * ((2*B)*(2*B)) + 8*(C:ℝ)*(2*B*(d.gcd d':ℝ)/K)) := by
  have hcap : (∑ h ∈ S, cap B h) ≤ 2*B :=
    ((caps hB).1.sum_le_tsum _ (fun h _ => cap_nonneg _ _)).trans (caps hB).2
  have hnn : 0 ≤ ∑ h ∈ S, cap B h := sum_nonneg fun h _ => cap_nonneg _ _
  have hdiag := diag_finite (d':=d') hB hK hd S
  simp only [← mul_sum, sum_add_distrib, ← sum_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul hcap hcap hnn (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left hdiag (by positivity))) (sq_nonneg _)

theorem m_finite (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {L f C K d d' : ℕ} {t : ℤ} {B M : ℝ},
      0 < L → L ≤ H → 0 < f → f ≤ H^2 → C ≤ H^2 → 0 < K → K ≤ H^2 →
      t = 1 ∨ t = -1 → 0 < B → B ≤ (H:ℝ)^2 →
      K ≤ d → d ≤ 2*K → d' ≤ 2*K → 0 ≤ M →
      ∀ U V : ℤ → ℂ, (∀ h, ‖U h‖ * roll B h ≤ M * cap B h) →
        (∀ h, ‖V h‖ * roll B h ≤ M * cap B h) →
        ∀ S : Finset ℤ, (∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
          ‖mPart U V d d' ((L:ℤ)*t*f) c S‖ / c) ≤
            16 * M^2 * (H:ℝ)^δ * ((C:ℝ)*B*(d.gcd d':ℝ)/K+B^2) := by
  filter_upwards [ram_bound δ hδ,eventually_ge_atTop 2] with H hc hH
  intro L f C K d d' t B M hL₀ hL hf₀ hf hC hK₀ hK ht hB hb hd hd₁ hd₂ hM U V hu hv S
  refine (finite_reorder U V C d d' ((L:ℤ)*t*f) S).trans ?_
  refine le_trans ?_ (le_trans (finite_sum (d':=d') (C:=C) (H:=H) (δ:=δ) (M:=M) hK₀ hd hB S) ?_)
  · refine sum_le_sum fun h _ => sum_le_sum fun h' _ => ?_
    exact (mul_le_mul_of_nonneg_left
      (kernel_sum hc hH hL₀ hL hf₀ hf hC (hd₁.trans (Nat.mul_le_mul_left _ hK))
        (hd₂.trans (Nat.mul_le_mul_left _ hK)) ht hB hb h h') (by positivity)).trans
        (row hM U V hu hv h h')
  have hx := Real.one_le_rpow (show 1 ≤ (H:ℝ) by exact_mod_cast (by omega : 1 ≤ H)) hδ.le
  have he := le_mul_of_one_le_left (by positivity : 0 ≤ M^2*(C:ℝ)*B*(d.gcd d':ℝ)/K) hx
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he, (by positivity : 0 ≤ M^2 * (H:ℝ)^δ * B^2)]

end BB.First
end

end

/- MZero -/
section

/-!
The zero dual frequency of the x completion. All signed frequencies of the
two inner Fourier transforms are retained except zero. The bound is valid
at every positive width B, even if B times the common divisor is below K.
-/

open Finset Filter
open scoped ComplexConjugate Topology FourierTransform SchwartzMap
noncomputable section
namespace BB.First

private lemma test_budget :
    ∃ D : ℝ, 0 < D ∧ ∀ (v B : ℝ) (K d : ℕ), 0 < K → K ≤ d → d ≤ 2*K →
      ∀ h : ℤ, ‖mCoeff (Separate.test (v*((d:ℝ)/K))) B h‖ * roll B h ≤
        D*(1+|v|)^3 * cap B h := by
  obtain ⟨D,hD,h⟩ := test_decay 3
  refine ⟨D,hD,?_⟩
  intro v B K d hK hd hd' j
  by_cases hj : j = 0
  · simp [mCoeff,cap,hj]
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have he := h v ((d:ℝ)/K) ((one_le_div hk).mpr (by exact_mod_cast hd))
    ((div_le_iff₀ hk).mpr (by exact_mod_cast hd')) ((j:ℝ)/B)
  rw [mCoeff,ite_eq_right hj,cap,ite_eq_right hj,inv_pow,← div_eq_mul_inv,
    le_div_iff₀ (by have := roll_lower B j; positivity),mul_assoc,← pow_succ']
  exact he

private lemma coeff_sum {B D : ℝ} (hB : 0 < B) {U : ℤ → ℂ}
    (hu : ∀ h, ‖U h‖ * roll B h ≤ D * cap B h) :
    Summable fun h => ‖U h‖ :=
  ((caps hB).1.mul_left D).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun h => (le_mul_of_one_le_right (norm_nonneg _) (roll_lower B h)).trans (hu h))

private theorem zero_one (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {L f C K : ℕ} {t : ℤ} {v B : ℝ} {d d' : ℕ},
      0 < L → L ≤ H → 0 < f → f ≤ H^2 → C ≤ H^2 → 0 < K → K ≤ H^2 →
      t = 1 ∨ t = -1 → 0 < B → B ≤ (H:ℝ)^2 →
      K ≤ d → d ≤ 2*K → K ≤ d' → d' ≤ 2*K →
      (∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
        ‖inner L K t v B f c d d' 0‖ / c) ≤
          (1+|v|)^6 * (H:ℝ)^δ * ((C:ℝ)*B*(d.gcd d':ℝ)/K+B^2) := by
  obtain ⟨D,hD,h⟩ := test_budget
  have hh := half_pos hδ
  have ht := (tendsto_rpow_atTop hh).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [m_finite (δ/2) hh,ht.eventually_ge_atTop (16 * D^2),
    eventually_ge_atTop 1] with H h₁ h₂ hH
  intro L f C K t v B d d' hl hL hf hF hC hk hK hsign hB hb hd hd₁ hd' hd₂
  have hu := h v B K d hk hd hd₁
  have hv := h v B K d' hk hd' hd₂
  have hfin := h₁ hl hL hf hF hC hk hK hsign hB hb hd hd₁ hd₂
    (by positivity : 0 ≤ D*(1+|v|)^3) _ _ hu hv
  let U := mCoeff (Separate.test (v*((d:ℝ)/K))) B
  let V := mCoeff (Separate.test (v*((d':ℝ)/K))) B
  have hlim : Tendsto (fun S => ∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
      ‖mPart U V d d' ((L:ℤ)*t*f) c S‖ / c) atTop
      (𝓝 (∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
        ‖inner L K t v B f c d d' 0‖ / c)) :=
    tendsto_finsetSum _ fun c hc => (mPart_lim L K t v B f c d d'
      (mem_Icc.mp (mem_filter.mp hc).1).1 (coeff_sum hB hu) (coeff_sum hB hv)).norm.div_const _
  refine le_trans (le_of_tendsto hlim (Eventually.of_forall hfin))
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  change 16 * D^2 ≤ (H:ℝ)^(δ/2) at h₂
  calc
    _ = (16 * D^2) * (1+|v|)^6 * (H:ℝ)^(δ/2) := by ring
    _ ≤ (H:ℝ)^(δ/2) * (1+|v|)^6 * (H:ℝ)^(δ/2) := by gcongr
    _ = _ := by
      rw [mul_comm _ ((1+|v|)^6),mul_assoc,← Real.rpow_add (by positivity : 0 < (H:ℝ)), add_halves]

theorem m_zero_inner (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {t : ℤ} {v B : ℝ} {d d' : ℕ},
      0 < L → L ≤ H → F ≤ H^2 → C ≤ H^2 → 0 < K → K ≤ H^2 →
      t = 1 ∨ t = -1 → 0 < B → B ≤ (H:ℝ)^2 →
      K ≤ d → d ≤ 2*K → K ≤ d' → d' ≤ 2*K →
      (∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
        ‖inner L K t v B f c d d' 0‖ / c) ≤
          (1+|v|)^6 * (H:ℝ)^δ * F * ((C:ℝ)*B*(d.gcd d':ℝ)/K+B^2) := by
  filter_upwards [zero_one δ hδ] with H hh
  intro L F C K t v B d d' hl hL hF hC hk hK hsign hB hb hd hd₁ hd' hd₂
  refine le_trans (sum_le_sum (s:=Icc 1 F) (fun f hf =>
    hh (v:=v) hl hL (mem_Icc.mp hf).1 ((mem_Icc.mp hf).2.trans hF)
      hC hk hK hsign hB hb hd hd₁ hd' hd₂)) ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  exact le_of_eq (by ring)

theorem m_zero (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {t : ℤ} {v B : ℝ} {d d' : ℕ},
      0 < L → L ≤ H → F ≤ H^2 → C ≤ H^2 → 0 < K → K ≤ H^2 →
      t = 1 ∨ t = -1 → 0 < B → B ≤ (H:ℝ)^2 →
      K ≤ d → d ≤ 2*K → K ≤ d' → d' ≤ 2*K →
      ‖∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
        w ((c:ℝ)/C) * ((((C:ℝ)/K/c:ℝ):ℂ) *
          𝓕 (g₀:ℝ→ℂ) ((0:ℝ)*((C:ℝ)/K)/c) * inner L K t v B f c d d' 0)‖ ≤
          (1+|v|)^6 * (H:ℝ)^δ * ((C:ℝ)/K) * F * ((C:ℝ)*B*(d.gcd d':ℝ)/K+B^2) := by
  let D := ‖𝓕 (g₀:ℝ→ℂ) 0‖
  have hD : 0 ≤ D := norm_nonneg _
  have hh := half_pos hδ
  have ht := (tendsto_rpow_atTop hh).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [m_zero_inner (δ/2) hh,ht.eventually_ge_atTop D,
    eventually_ge_atTop 1] with H h₁ h₂ hH
  intro L F C K t v B d d' hl hL hF hC hk hK hsign hB hb hd hd₁ hd' hd₂
  have hlim := h₁ (v:=v) hl hL hF hC hk hK hsign hB hb hd hd₁ hd' hd₂
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hlim
    (by positivity : 0 ≤ (C:ℝ)/K * D)) ?_)
  · rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (w_norm_le_one _)).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      zero_mul, zero_div]
    unfold D
    exact le_of_eq (by ring)
  change D ≤ (H:ℝ)^(δ/2) at h₂
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (C:ℝ)/K)) (by positivity)) ?_
  rw [show (H:ℝ)^δ = (H:ℝ)^(δ/2) * (H:ℝ)^(δ/2) by
    rw [← Real.rpow_add (by positivity : 0 < (H:ℝ)),add_halves]]
  exact le_of_eq (by ring)

end BB.First
end

end
