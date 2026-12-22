import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSrcArtinBand

/- Adapted from Goldbach-Proofs (Apache-2.0), HeathBrown1986ArtinThreePrimesPrimitiveRootV2.ArtinSpectrum
by gfhdhytghd, ee556a1fb181d53f86fc05c7c9b04e07a79c3271. Local namespace for this proof. -/

/-!
# Resolving a trace with the exceptional part retained

Adapted from logtrusoul’s Dyadic2kLitHighModulusGhClosure.Part041 and Part053,
revision ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
Both sides refer to the same spectral resolution. In particular the
exceptional exponents in their two quadratic estimates coincide.
-/

noncomputable section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
open Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Spec

namespace MRArtin.Spectral

/-- A bound for the exceptional coefficients, independent of the chosen basis. -/
def ExceptionalEstimate (N : ℕ) [NeZero N] (S : Finset ℕ) (b : ℕ → ℂ) (W E : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {g : ι → ℍ → ℂ} {ε : ℤ}
    {B : ι → ℕ → ℂ} {a : ι → ℝ},
    maassFamily N g → |ε| = 1 → (∀ i, 0 ≤ a i ∧ a i ≤ 1/3) →
    (∀ i, whittakerTable (g i) ε (B i) (exceptionalK (a i))) →
    amplitudeSq (fun i n => ((W ^ a i : ℝ) : ℂ) * B i n) S b ≤ E

def WeightedSide {Ω : Type} [MeasurableSpace Ω] (N : ℕ) [NeZero N] (a : Ω → ℝ)
    (μ : ℕ → Measure Ω) (B : Ω → ℕ → ℂ) : Prop :=
  ∀ (j : ℕ) {S : Finset ℕ} {V L W E : ℝ} (b : ℕ → ℂ), Broad S V → 1 ≤ L → V ≤ L*N →
    0 < W → ExceptionalEstimate N S b W E →
    Paid (μ j) a W (packet B S b 0)
      (10 * (2^j * r6ProjectionCost L * (((2:ℝ)^(2*j))^2 + V/N) * coeffSq S b) + E)

theorem weighted_side {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {p : R8Spectrum Ω} {N : ℕ} [NeZero N] {ε : ℤ} {B : Ω → ℕ → ℂ}
    (d : p.Expansion N ε B) (he : |ε| = 1) (w : R7Synthesis N (-ε) p.ν p.u B)
    (ha : ∀ i, p.a i ≤ 1/4) :
    WeightedSide N p.a (fun j => p.μd j + p.μc j) B := by
  intro j S V L W E b hS hL hV hW hE
  let _ := p.fE
  have hε : ε ≠ 0 := by intro h; simp [h] at he
  have hP : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hl : 0 ≤ 2^j * r6ProjectionCost L :=
    mul_nonneg (by positivity) (r6_projection_pos hL).le
  have hs := R8Spectrum.sieveQuarter ha d hε w hL hV j
  exact paid_of_exc p j hW (broad_bound hs hl hP hS b)
    (hE d.excOrtho he (p.exc_rangeQuarter ha) d.excTable)

def WeightedClassical {r s : ℕ} [NeZero (r*s)] {ε : ℤ} (P : R7Classical r s ε) : Prop :=
  let _ := P.mΩ
  WeightedSide (r*s) P.a (fun j => P.μd j + P.μc j) P.B ∧
  WeightedSide (r*s) P.a (fun j => P.μd j + P.μc j) P.B'

def WeightedResolved {r s : ℕ} [NeZero (r*s)] {ε : ℤ} {A : ℝ}
    (P : R7Resolution r s ε A 1) : Prop :=
  let _ := P.mΩ
  WeightedSide (r*s) P.a (fun j => P.μd j + P.μc j) P.B ∧
  WeightedSide (r*s) P.a (fun j => P.μd j + P.μc j) P.B'

open R9MS
theorem weighted_classical {r s : ℕ} {ε : ℤ} [NeZero (r*s)] (D : R9System r s ε)
    (hr : Odd r) (hs : Odd s) (hc : r.Coprime s) (he : |ε| = 1)
    (ha : let _ := D.mΩ; ∀ i, D.p.a i ≤ 1/4)
    (hg : let _ := D.mΩ; D.w.PairInput PhysicalPair)
    (hcpl : let _ := D.mΩ; ε = 1 → D.e.HolComplete) (hi : R11Horizontal D hr.pos) :
    ∃ P : R7Classical r s ε, (∀ i, P.a i ≤ 1/4) ∧ Priced P ∧ WeightedClassical P := by
  let _ := D.mΩ
  let _ := D.mS
  have hh : D.w.PairInput GreenPair := fun b d => PhysicalPair.greenPair (hg b d)
  let a := D.w.incoming (D.w.family hh)
  let j := D.e.joint he
  obtain ⟨t,hm⟩ := a.channels.modes he j a.modes
  obtain ⟨⟨wL⟩,⟨wR⟩⟩ := a.synthesis he (D.w.plancherel hh)
  have hD : ε ≠ 0 := by intro h; simp [h] at he
  have hl := weighted_side j.d (by norm_num) wL ha
  have ht := weighted_side (j.right he) he wR ha
  refine ⟨D.p.classicalQuarter ha hm j.d (j.right he) one_ne_zero hD wL wR ?_,ha,
    ⟨fun l _ hS c => band j.d wL ha l hS c,fun l _ hS c => band (j.right he) wR ha l hS c⟩,
    hl,ht⟩
  exact (hi.common hs.pos hc he).formulaQuarter he j ha wL wR D.w.q
    (fun h => D.e.complete_petersson he (hcpl h))

theorem weighted_trace : ∀ r s : ℕ, Odd r → Odd s → r.Coprime s →
    ∀ ε : ℤ, |ε| = 1 → ∀ [NeZero (r*s)], ∃ P : R7Classical r s ε,
      (∀ i, P.a i ≤ 1/4) ∧ Priced P ∧ WeightedClassical P := by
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
      (∀ i, P.a i ≤ 1/4) ∧ Resolved P ∧ WeightedResolved P := by
  obtain ⟨B,hB,hb⟩ := r7_bessel_bounds
  obtain ⟨A,hA,ha⟩ := r7_kernel_apply hB hb
  refine ⟨A,zero_le_one.trans hA,?_⟩
  intro r s hr hs hc ε he h0
  obtain ⟨p,hp,hq,hw⟩ := weighted_trace r s hr hs hc ε he
  exact ⟨p.convert (hr.mul hs) ha,hp,hq,hw⟩

end MRArtin.Spectral
