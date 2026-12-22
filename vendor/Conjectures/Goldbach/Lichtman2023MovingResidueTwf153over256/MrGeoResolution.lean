import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrGeoResolved

/-!
Simultaneous ordinary and weighted estimates on one spectral resolution.
Adapted from Goldbach-Proofs, WeakChenLi2026S1SieveLower.Spectrum.Bands
and HeathBrown1986ArtinThreePrimesPrimitiveRootV2.ArtinSpectrum (Apache-2.0).
These use logtrusoul's Dyadic2kLitHighModulusGhClosure.Part041 and Part053,
revision ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
-/

noncomputable section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
open Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Spec

namespace MR.Spectrum

private theorem single_paid {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {p : R8Spectrum Ω} {N : ℕ} [NeZero N] {ε : ℤ} {B : Ω → ℕ → ℂ}
    (d : p.Expansion N ε B) (he : |ε| = 1) (w : R7Synthesis N (-ε) p.ν p.u B)
    (ha : ∀ i, p.a i ≤ 1/4) :
    SinglePaid N p.a (fun j => p.μd j + p.μc j) B := by
  intro j n hn W Q hR
  let _ := p.fE
  have ho := single_band d w ha he j n hn Q hR.single
  have hx := hR.exc d.excOrtho he (p.exc_rangeQuarter ha) d.excTable
  refine (MRArtin.Spectral.paid_of_exc p j hR.pos ho hx).mono ?_
  have ht : 1 ≤ ((2:ℝ)^(2*j))^3 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  rw [add_mul, one_mul, add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_left hR.single.nn ht)

private def WeightedClassical {r s : ℕ} [NeZero (r*s)] {ε : ℤ}
    (P : R7Classical r s ε) : Prop :=
  let _ := P.mΩ
  SoloPriced P ∧ SinglePaid (r*s) P.a (fun j => P.μd j + P.μc j) P.B

open R9MS
set_option maxHeartbeats 1300000 in
private theorem weighted_classical {r s : ℕ} {ε : ℤ} [NeZero (r*s)] (D : R9System r s ε)
    (hr : Odd r) (hs : Odd s) (hc : r.Coprime s) (he : |ε| = 1)
    (ha : let _ := D.mΩ; ∀ i, D.p.a i ≤ 1/4)
    (hg : let _ := D.mΩ; D.w.PairInput PhysicalPair)
    (hcpl : let _ := D.mΩ; ε = 1 → D.e.HolComplete) (hi : R11Horizontal D hr.pos) :
    ∃ P : R7Classical r s ε, (∀ i, P.a i ≤ 1/4) ∧ WeightedClassical P := by
  let _ := D.mΩ
  let _ := D.mS
  have hh : D.w.PairInput GreenPair := fun b d => PhysicalPair.greenPair (hg b d)
  let a := D.w.incoming (D.w.family hh)
  let j := D.e.joint he
  obtain ⟨t,hm⟩ := a.channels.modes he j a.modes
  obtain ⟨⟨wL⟩,⟨wR⟩⟩ := a.synthesis he (D.w.plancherel hh)
  have hD : ε ≠ 0 := by intro h; simp [h] at he
  have hleft := single_band (p:=D.p) j.d wL ha (by norm_num)
  have hpaid := single_paid (p:=D.p) j.d (by norm_num) wL ha
  refine ⟨D.p.classicalQuarter ha hm j.d (j.right he) one_ne_zero hD wL wR ?_,ha,
    ⟨hleft,fun l _ hS c => band (j.right he) wR ha l hS c⟩,
    hpaid⟩
  exact (hi.common hs.pos hc he).formulaQuarter he j ha wL wR D.w.q
    (fun h => D.e.complete_petersson he (hcpl h))

set_option maxHeartbeats 1400000 in
private theorem weighted_trace : ∀ r s : ℕ, Odd r → Odd s → r.Coprime s →
    ∀ ε : ℤ, |ε| = 1 → ∀ [NeZero (r*s)], ∃ P : R7Classical r s ε,
      (∀ i, P.a i ≤ 1/4) ∧ WeightedClassical P := by
  intro r s hr hs hc ε he h0
  obtain ⟨b,d,hr',hw,V,hV⟩ := R14.wave_resolution r s hr hs hc
  let M := V.maass hr hs
  let D := M.system hr hs he
  have hP := M.pair hr hs he
  have hAx : ∀ k, R12SpecDecay k → R13.Coefficients D k := fun _ hk => R13Spec.waves V hr hs he hk
  have hh : R11Horizontal D hr.pos := by
    intro P hp m n hm hn
    have hK := R13.restore D P hP (hV ε he)
      (R13.mass_of_coefficients D hP hAx P hp) (hAx _ (r12_spec_decay P ε))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h := R12.Pretrace.scaled_eq D _ (r11_kcont P ε) hP hK hm hn hu
    exact (D.projection P he hm hn hu).symm.trans (h.symm.trans
      (R12.scaled_orbit hr.pos (s:=s) (b:=M.b) (d:=M.d) (by simpa using M.hw) P hp ε hm hn hu))
  exact weighted_classical D hr hs hc he (V.spectrum_quarter hr hs) hP (fun _ => M.complete hr hs he) hh

theorem weighted_resolution : ∃ A : ℝ, 0 ≤ A ∧ ∀ r s : ℕ, Odd r → Odd s → r.Coprime s →
    ∀ ε : ℤ, |ε| = 1 → ∀ [NeZero (r*s)], ∃ P : R7Resolution r s ε A 1,
      (∀ i, P.a i ≤ 1/4) ∧ WeightedResolved P := by
  obtain ⟨B,hB,hb⟩ := r7_bessel_bounds
  obtain ⟨A,hA,ha⟩ := r7_kernel_apply hB hb
  refine ⟨A,zero_le_one.trans hA,?_⟩
  intro r s hr hs hc ε he h0
  obtain ⟨p,hp,hq⟩ := weighted_trace r s hr hs hc ε he
  exact ⟨p.convert (hr.mul hs) ha,hp,hq.1,hq.2⟩

end MR.Spectrum
end
