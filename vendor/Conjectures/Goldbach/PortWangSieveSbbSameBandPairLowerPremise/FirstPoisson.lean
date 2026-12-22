import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MomentIndex
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondCore
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.FirstLarge
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.Lattice

/- FirstPoissonDefs -/
section

/-! The two independent nonzero frequency factors of the first completion. -/

open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.First

def hSum (G : 𝓢(ℝ,ℂ)) (B : ℝ) (n : ℤ) (c : ℕ) [NeZero c] (x : (ZMod c)ˣ) (d : ℕ) : ℂ :=
  ∑' h : ℤ, if h = 0 then 0 else
    𝓕 (G : ℝ → ℂ) ((h:ℝ)/B) * Second.phase c (n*h) ((x.val.val:ℤ)*d)

def inner (L K : ℕ) (t : ℤ) (v B : ℝ) (f c d d' : ℕ) (m : ℤ) : ℂ :=
  if hc : c ≠ 0 then
    letI : NeZero c := ⟨hc⟩
    ∑ x : (ZMod c)ˣ, ZMod.stdAddChar ((m:ZMod c) * x.val) *
      (hSum (Separate.test (v*((d:ℝ)/K))) B ((L:ℤ)*t*f) c x d *
        star (hSum (Separate.test (v*((d':ℝ)/K))) B ((L:ℤ)*t*f) c x d'))
  else 0

theorem inner_eq (L K : ℕ) (t : ℤ) (v B : ℝ) (f c d d' : ℕ) (m : ℤ) [NeZero c] :
    inner L K t v B f c d d' m =
    ∑ x : (ZMod c)ˣ, ZMod.stdAddChar ((m:ZMod c) * x.val) *
      (hSum (Separate.test (v*((d:ℝ)/K))) B ((L:ℤ)*t*f) c x d *
        star (hSum (Separate.test (v*((d':ℝ)/K))) B ((L:ℤ)*t*f) c x d')) := by
  simp only [inner, dite_eq_left (NeZero.ne c)]

end BB.First
end

end

/- FirstPoissonSum -/
section

/-! The discrete transform of the unit-supported periodic weight and its summability. -/

open Finset Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap Classical
noncomputable section
namespace BB.First

def unitPair (L K : ℕ) (t : ℤ) (v B : ℝ) (f c d d' : ℕ) [NeZero c] (x : ZMod c) : ℂ :=
  if hx : IsUnit x then
    hSum (Separate.test (v*((d:ℝ)/K))) B ((L:ℤ)*t*f) c hx.unit d *
      star (hSum (Separate.test (v*((d':ℝ)/K))) B ((L:ℤ)*t*f) c hx.unit d')
  else 0

open private Goldbach.Dyadic2k.HighModulus.hbWide_stdAddChar_intCast from
  Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part013

private theorem sum_on_units {c : ℕ} [NeZero c] (U : ZMod c → ℂ)
    (hU : ∀ x, ¬ IsUnit x → U x = 0) (m : ℤ) :
    (∑ a ∈ range c, U a * crossCuspExp ((m:ℝ)*a/c)) =
      ∑ x : (ZMod c)ˣ, ZMod.stdAddChar ((m:ZMod c) * x.val) * U x.val := by
  symm
  calc
    _ = ∑ a ∈ (range c).filter (fun a : ℕ => IsUnit (a:ZMod c)),
        U (a:ZMod c) * crossCuspExp ((m:ℝ)*a/c) := by
      refine sum_bij (fun x _ => x.val.val) ?_ ?_ ?_ ?_
      · intro x _
        exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), by
          rw [ZMod.natCast_zmod_val]
          exact x.isUnit⟩
      · intro x _ y _ h
        exact Units.ext (ZMod.val_injective c h)
      · intro a ha
        obtain ⟨ha,hu⟩ := mem_filter.mp ha
        exact ⟨hu.unit, mem_univ _, by rw [hu.unit_spec, ZMod.val_natCast_of_lt (mem_range.mp ha)]⟩
      · intro x _
        have hχ := Goldbach.Dyadic2k.HighModulus.hbWide_stdAddChar_intCast c (m * (x.val.val:ℤ))
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul,
          Int.cast_natCast] at hχ
        rw [ZMod.natCast_zmod_val, hχ, mul_comm]
    _ = _ := by
      refine sum_subset (filter_subset _ _) ?_
      intro a ha h
      rw [hU _ (fun hu => h (mem_filter.mpr ⟨ha,hu⟩)), zero_mul]

theorem inner_transform (L K : ℕ) (t : ℤ) (v B : ℝ) (f c d d' : ℕ) [NeZero c] (m : ℤ) :
    (∑ a ∈ range c, unitPair L K t v B f c d d' a * crossCuspExp ((m:ℝ)*a/c)) =
      inner L K t v B f c d d' m := by
  rw [sum_on_units _ (fun x hx => by simp [unitPair, hx]), inner_eq]
  refine sum_congr rfl fun x _ => ?_
  have hx : x.isUnit.unit = x := Units.ext x.isUnit.unit_spec
  simp only [unitPair, dite_eq_left x.isUnit, hx]

theorem summable_inner (L K : ℕ) (t : ℤ) (v B : ℝ) (f c d d' : ℕ)
    (hc : 0 < c) {V : ℝ} (hV : 0 < V) :
    Summable fun m : ℤ => ((V/c:ℝ):ℂ) * 𝓕 (g₀:ℝ→ℂ) ((m:ℝ)*V/c) *
      inner L K t v B f c d d' m := by
  let : NeZero c := ⟨hc.ne'⟩
  simp_rw [← inner_transform, mul_sum]
  exact summable_sum fun a _ => Second.summable_lattice g₀ hc hV a (unitPair L K t v B f c d d' a)

end BB.First
end

end

/- FirstPoisson -/
section

/-! Poisson summation in the first variable, with separate nonzero frequency factors. -/

open Finset Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap Classical
noncomputable section
namespace BB.First

private theorem pulse_hSum (L K : ℕ) (t : ℤ) (v B : ℝ) (f x c d : ℕ) [NeZero c]
    (hx : IsUnit (x:ZMod c)) (hd : d.Coprime c) :
    Rates.pulse L K t v B f x c d =
      hSum (Separate.test (v*((d:ℝ)/K))) B ((L:ℤ)*t*f) c hx.unit d := by
  have hxd : (x*d).Coprime c :=
    Nat.coprime_mul_iff_left.mpr ⟨(ZMod.isUnit_iff_coprime x c).mp hx,hd⟩
  simp only [Rates.pulse, ite_eq_left hxd, hSum, dispersionInversePhase_of_neZero, Second.phase_eq,
    Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, IsUnit.unit_spec, Nat.cast_mul]

private theorem pulse_pair (L K : ℕ) (t : ℤ) (v B : ℝ) (f x c d d' : ℕ) [NeZero c]
    (hd : c.Coprime (d*d')) :
    Rates.pulse L K t v B f x c d * star (Rates.pulse L K t v B f x c d') =
      unitPair L K t v B f c d d' x := by
  by_cases hx : IsUnit (x:ZMod c)
  · obtain ⟨hd,hd'⟩ := Nat.coprime_mul_iff_left.mp hd.symm
    rw [unitPair, dite_eq_left hx, pulse_hSum L K t v B f x c d hx hd,
      pulse_hSum L K t v B f x c d' hx hd']
  · have hn : ¬ (x*d).Coprime c :=
      fun h => hx ((ZMod.isUnit_iff_coprime x c).mpr (Nat.coprime_mul_iff_left.mp h).1)
    rw [unitPair, dite_eq_right hx, Rates.pulse, ite_eq_right hn, zero_mul]

private theorem pulse_pair_zero (L K : ℕ) (t : ℤ) (v B : ℝ) (f x c d d' : ℕ)
    (hd : ¬ c.Coprime (d*d')) :
    Rates.pulse L K t v B f x c d * star (Rates.pulse L K t v B f x c d') = 0 := by
  by_cases hx : (x*d).Coprime c
  · have hx' : ¬ (x*d').Coprime c := by
      intro h
      exact hd (Nat.coprime_mul_iff_left.mpr
        ⟨(Nat.coprime_mul_iff_left.mp hx).2,(Nat.coprime_mul_iff_left.mp h).2⟩).symm
    simp only [Rates.pulse, ite_eq_right hx', star_zero, mul_zero]
  · rw [Rates.pulse, ite_eq_right hx, zero_mul]

private theorem g₀_zero_outside {C K : ℕ} (hC : 0 < C) (hK : 0 < K)
    (x : ℤ) (hx : x ∉ (Icc 1 (16*C)).image (Nat.cast : ℕ → ℤ)) :
    g₀ ((x:ℝ)/((C:ℝ)/K)) = 0 := by
  by_contra hn
  obtain ⟨hl,hu⟩ := g₀_support hn
  have hv : 0 < (C:ℝ)/K := by positivity
  have hlo := (le_div_iff₀ hv).mp hl
  have hi := (div_le_iff₀ hv).mp hu
  have hpos : (0:ℝ) < x := lt_of_lt_of_le (by positivity) hlo
  have hupp : (x:ℝ) ≤ 16 * C :=
    hi.trans (mul_le_mul_of_nonneg_left
      (div_le_self (by positivity) (by exact_mod_cast hK)) (by norm_num))
  have hx₁ : (0 : ℤ) < x := by exact_mod_cast hpos
  have hx₂ : x ≤ (16:ℤ) * C := by exact_mod_cast hupp
  apply hx
  exact mem_image.mpr ⟨x.toNat, mem_Icc.mpr ⟨by omega,by omega⟩, Int.toNat_of_nonneg hx₁.le⟩

private theorem poisson_cell (L C K : ℕ) (t : ℤ) (v B : ℝ) (f c d d' : ℕ)
    (hC : 0 < C) (hK : 0 < K) (hc : 0 < c) (hd : c.Coprime (d*d')) :
    (∑ x ∈ Icc 1 (16*C), g₀ ((x:ℝ)*K/C) *
      (Rates.pulse L K t v B f x c d * star (Rates.pulse L K t v B f x c d'))) =
    ∑' m : ℤ, (((C:ℝ)/K/c:ℝ):ℂ) *
      𝓕 (g₀:ℝ→ℂ) ((m:ℝ)*((C:ℝ)/K)/c) * inner L K t v B f c d d' m := by
  let : NeZero c := ⟨hc.ne'⟩
  let U : ℤ → ℂ := fun x => unitPair L K t v B f c d d' (x:ZMod c)
  have hper : Function.Periodic U (c:ℤ) := by
    intro x
    simp [U]
  have hz (x : ℤ) (hx : x ∉ (Icc 1 (16*C)).image (Nat.cast : ℕ → ℤ)) :
      g₀ ((x:ℝ)/((C:ℝ)/K)) * U x = 0 := by
    rw [g₀_zero_outside hC hK x hx, zero_mul]
  have he := Second.poisson_periodic g₀ hc (by positivity : 0 < (C:ℝ)/K) U hper
    (summable_of_ne_finset_zero hz)
  rw [tsum_eq_sum hz, sum_image (Nat.cast_injective (R := ℤ)).injOn] at he
  simp only [U, Int.cast_natCast, div_div_eq_mul_div, inner_transform] at he
  simp_rw [pulse_pair L K t v B f _ c d d' hd]
  exact he

theorem pair_poisson (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d d' : ℕ) (hC : 0 < C) (hK : 0 < K) :
    pair L F C K t v B d d' =
      ∑ f ∈ Icc 1 F, ∑ c ∈ (Icc 1 (8*C)).filter (fun c => c.Coprime (d*d')),
        w ((c:ℝ)/C) * ∑' m : ℤ, (((C:ℝ)/K/c:ℝ):ℂ) *
          𝓕 (g₀:ℝ→ℂ) ((m:ℝ)*((C:ℝ)/K)/c) * inner L K t v B f c d d' m := by
  unfold pair
  refine sum_congr rfl fun f _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun c hc => ?_
  by_cases hd : c.Coprime (d*d')
  · rw [ite_eq_left hd, ← mul_sum, poisson_cell L C K t v B f c d d' hC hK (mem_Icc.mp hc).1 hd]
  · simp_rw [ite_eq_right hd, pulse_pair_zero L K t v B f _ c d d' hd, mul_zero, sum_const_zero]

theorem pair_poisson_outer (L F C K : ℕ) (t : ℤ) (v B : ℝ) (γ a b : ℕ) (hC : 0 < C) (hK : 0 < K) :
    pair L F C K t v B (γ*a) (γ*b) =
      ∑' m : ℤ, ∑ f ∈ Icc 1 F, ∑ c ∈ (Icc 1 (8*C)).filter (fun c => c.Coprime (γ*a*b)),
        w ((c:ℝ)/C) * ((((C:ℝ)/K/c:ℝ):ℂ) *
          𝓕 (g₀:ℝ→ℂ) ((m:ℝ)*((C:ℝ)/K)/c) * inner L K t v B f c (γ*a) (γ*b) m) := by
  have hcop (c : ℕ) : c.Coprime (γ*a*(γ*b)) ↔ c.Coprime (γ*a*b) := by
    simp only [Nat.coprime_mul_iff_right]
    tauto
  rw [pair_poisson L F C K t v B (γ*a) (γ*b) hC hK]
  simp_rw [hcop]
  let S := (Icc 1 (8*C)).filter (fun c => c.Coprime (γ*a*b))
  let φ : ℕ → ℕ → ℤ → ℂ := fun f c m =>
    (((C:ℝ)/K/c:ℝ):ℂ) * 𝓕 (g₀:ℝ→ℂ) ((m:ℝ)*((C:ℝ)/K)/c) *
      inner L K t v B f c (γ*a) (γ*b) m
  have hs (f c : ℕ) (hc : c ∈ S) :
      Summable (fun m => w ((c:ℝ)/C) * φ f c m) :=
    (summable_inner L K t v B f c (γ*a) (γ*b) (mem_Icc.mp (mem_filter.mp hc).1).1
      (by positivity : 0 < (C:ℝ)/K)).mul_left _
  have hf (f : ℕ) : Summable (fun m => ∑ c ∈ S, w ((c:ℝ)/C) * φ f c m) :=
    summable_sum (hs f)
  rw [Summable.tsum_finsetSum (fun f _ => hf f)]
  refine sum_congr rfl fun f _ => ?_
  rw [Summable.tsum_finsetSum (hs f)]
  exact sum_congr rfl fun _ _ => tsum_mul_left.symm

end BB.First
end

end
