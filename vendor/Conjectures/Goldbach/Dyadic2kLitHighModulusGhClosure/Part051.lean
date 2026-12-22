import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part050


/- Source module R16Cut

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

open scoped FourierTransform SchwartzMap ContDiff

def r16Ramp (x : ℝ) : ℂ := ↑(Real.smoothTransition (2-x))
def r16Cut (x : ℝ) : ℂ := r16Ramp x * r16Ramp (-x)
def r16Band (x : ℝ) : ℂ := r16Ramp x - r16Ramp (2*x)

theorem r16_ramp : ContDiff ℝ ∞ r16Ramp :=
  Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem r16_ramp_low {x : ℝ} (h : x ≤ 1) : r16Ramp x = 1 := by
  simp [r16Ramp,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2-x)]

theorem r16_ramp_high {x : ℝ} (h : 2 ≤ x) : r16Ramp x = 0 := by
  simp [r16Ramp,Real.smoothTransition.zero_of_nonpos (by linarith : 2-x ≤ 0)]

theorem r16_band : ContDiff ℝ ∞ r16Band :=
  r16_ramp.sub (r16_ramp.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 2*x)))

theorem r16_band_support (x : ℝ) (h : x ∉ Set.Icc (1/2:ℝ) 2) : r16Band x = 0 := by
  rcases not_and_or.mp h with h|h
  · rw [r16Band,r16_ramp_low (by linarith : x ≤ 1),r16_ramp_low (by linarith : 2*x ≤ 1),sub_self]
  rw [r16Band,r16_ramp_high (by linarith : 2 ≤ x),r16_ramp_high (by linarith : 2 ≤ 2*x),sub_self]

theorem r16_cut_one {x : ℝ} (h : |x| ≤ 1) : r16Cut x = 1 := by
  rw [r16Cut,r16_ramp_low (abs_le.mp h).2,r16_ramp_low (by linarith [(abs_le.mp h).1]),one_mul]

theorem r16_cut_high (x : ℝ) (h : 2 < |x|) : r16Cut x = 0 := by
  rcases lt_abs.mp h with h|h
  · rw [r16Cut,r16_ramp_high h.le,zero_mul]
  rw [r16Cut,r16_ramp_high (by linarith : 2 ≤ -x),mul_zero]

theorem r16_cut_neg (x : ℝ) : r16Cut (-x) = r16Cut x := by
  rw [r16Cut,r16Cut,neg_neg,mul_comm]

theorem r16_cut_real (x : ℝ) : star (r16Cut x) = r16Cut x := by
  change starRingEnd ℂ (r16Cut x) = _
  simp [r16Cut,r16Ramp]

theorem r16_cut_bump : ∃ C : ℝ, 1 ≤ C ∧ R15.SeedBump 2 r16Cut C :=
  R15.seed_bump_of_compact (r16_ramp.mul (r16_ramp.comp (by fun_prop :
    ContDiff ℝ ∞ (fun x : ℝ => -x)))) r16_cut_high 2

theorem r16_cut_bounds (x : ℝ) : ‖r16Cut x‖ ≤ 1 ∧ ‖1-r16Cut x‖ ≤ 1 := by
  let y := Real.smoothTransition (2-x)*Real.smoothTransition (2- -x)
  have hy : 0 ≤ y := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hy' : y ≤ 1 := (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)
  have he : r16Cut x = (y:ℂ) := by unfold r16Cut r16Ramp y;push_cast;rfl
  rw [he,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hy,abs_of_nonneg (by linarith : 0 ≤ 1-y)]
  exact ⟨hy',by linarith⟩

theorem r16_band_cover {m : ℕ} (hm : 0 < m) (k : ℕ) (h : (m:ℝ) ≤ 2^k) :
    ∑ j ∈ range (k+1), r16Band (m/2^j) = 1 := by
  have hi : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have aux (k : ℕ) : ∑ j ∈ range (k+1), r16Band (m/2^j) = r16Ramp (m/2^k) := by
    induction k with
    | zero => simp [r16Band,r16_ramp_high (show 2 ≤ 2*(m:ℝ) by linarith)]
    | succ k ih =>
      rw [sum_range_succ,ih,r16Band,show 2*((m:ℝ)/2^(k+1)) = m/2^k by rw [pow_succ];field_simp]
      abel
  rw [aux,r16_ramp_low ((div_le_one (by positivity)).mpr h)]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R16First

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped FourierTransform SchwartzMap ContDiff

def r16W (B : ℕ) (j : ℤ) := r16Cut (j/B)
def r16First (H d e : ℕ) (t : ℤ) (G : 𝓢(ℝ, ℂ)) (M : ℝ)
    (p : R3Outer) (r : ℕ × ℕ) (B : ℕ) (j : ℤ) :=
  r16W B j * r5First H d e t G M p r j

theorem r16_weight_tail (G : 𝓢(ℝ, ℂ)) (k B : ℕ) {L Z : ℝ}
    (hL : 0 < L) (hz : 0 < Z) (hb : Z * L ≤ B) (W : ℤ → ℂ) (hw : ∀ j, ‖W j‖ ≤ 1) :
    let F (j : ℤ) := (↑L⁻¹ : ℂ) * 𝓕 (G : ℝ → ℂ) ((j : ℝ) / L) * W j
    ‖(∑' j : ℤ, F j) - ∑ j ∈ Icc (-(↑(2*B:ℕ):ℤ)) (2*B:ℕ), r16W B j * F j‖ ≤
      r3TailCost G k 1 L Z := by
  intro F
  let S := Icc (-(↑(2*B:ℕ):ℤ)) (2*B:ℕ)
  let I := fun j => r16W B j * F j
  let W' := fun j => (1-r16W B j) * W j
  have hb' : 0 < (B:ℝ) := (mul_pos hz hL).trans_le hb
  have hI (j : ℤ) (hj : j ∉ S) : I j = 0 := by
    have hh : 2 < |(j:ℝ)/B| := by
      rw [abs_div,abs_of_pos hb',lt_div_iff₀ hb']
      have hx : (↑(2*B:ℕ):ℤ) < |j| := lt_of_not_ge (fun h => hj (mem_Icc.mpr (abs_le.mp h)))
      exact_mod_cast hx
    simp [I,r16W,r16_cut_high _ hh]
  have hsI : Summable I := summable_of_ne_finset_zero hI
  have hsF : Summable F := by
    apply Summable.of_norm
    refine (summable_schwartz_fourier_scaled G hL).norm.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro j
    unfold F
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hw j)
  have hw' : ∀ j, ‖W' j‖ ≤ 1 := by
    intro j
    rw [show W' j = (1-r16W B j) * W j from rfl,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw j)).trans (r16_cut_bounds _).2
  have ht := norm_r3Completion_tail_le G k hL hz zero_le_one hb W' hw'
  change ‖(∑' j, F j) - ∑ j ∈ S, I j‖ ≤ _
  have hh : (∑' j, I j) = ∑ j ∈ S, I j := tsum_eq_sum hI
  rw [← hh,← hsF.tsum_sub hsI]
  refine le_trans ?_ ht
  apply le_of_eq
  apply congrArg norm
  apply tsum_congr
  intro j
  split
  · unfold I F W'
    ring
  rename_i hj
  have hx : r16W B j = 1 := r16_cut_one (by rw [abs_div,abs_of_pos hb',div_le_one hb']; exact le_of_not_gt hj)
  simp [I,hx]

theorem r16_first_trunc {d e : ℕ} {t : ℤ} {A Q I W : Finset ℕ} {p : R3Outer}
    (h : R3Admissible d e t A Q I W p) (hd : 0 < d) (he : 0 < e) (hq : 0 < p.q)
    (H : ℕ) (r : ℕ × ℕ) (hr : 0 < r.1 ∧ 0 < r.2 ∧ r.1.Coprime r.2)
    (hm : p.v.1.Coprime r.1 ∧ p.v.2.Coprime r.2)
    (G : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M) (T : Finset ℕ)
    (hg : ∀ m : ℤ, G ((m:ℝ)/M) ≠ 0 → ∃ b ∈ T, m = b)
    (B k : ℕ) {Z : ℝ} (hz : 0 < Z) (hb : Z * r5Length d M p r ≤ B) :
    ‖r5Sharp H d e he T G M p r - (r5Zero d G M p r +
      ∑ j ∈ r3SignedFrequencies (2*B), r16First H d e t G M p r B j)‖ ≤
      r3TailCost G k 1 (r5Length d M p r) Z := by
  have h₁ := hr.1
  have h₂ := hr.2.1
  have hw := h.posw
  have hL : 0 < r5Length d M p r := by unfold r5Length; positivity
  have hh := r16_weight_tail G k B hL hz hb
    (r5Phase H d e t p r) (fun j => (r5_phase_norm _ _ _ _ _ _ j).le)
  have hzero : (0:ℤ) ∈ Icc (-(↑(2*B:ℕ):ℤ)) (2*B:ℕ) := by simp
  have hm0 : r5Zero d G M p r = r16First H d e t G M p r B 0 := by
    rw [r16First,r16W,Int.cast_zero,zero_div,r16_cut_one (by norm_num : |(0:ℝ)| ≤ 1),
      one_mul,r5_first_zero]
  rw [r5_sharp_joint h hd he hq H r hr hm G hM T hg,hm0,
    r3SignedFrequencies,add_sum_erase _ _ hzero]
  exact hh
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R16Trunc

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped FourierTransform SchwartzMap ContDiff
def r16Nonzero (H d e : ℕ) (t : ℤ) (S : Finset R3Outer) (P : Finset (ℕ × ℕ))
    (a : R5Pair → ℂ) (c : ℕ × ℕ → ℂ) (G : 𝓢(ℝ, ℂ)) (M : ℝ) (B : ℕ) :=
  r5Paired S P a c (fun p r => ∑ j ∈ r3SignedFrequencies (2*B), r16First H d e t G M p r B j)

variable {H d e : ℕ} {P : Finset (ℕ × ℕ)} {S : Finset R3Outer} {t : ℤ}
  {A Q I W : Finset ℕ} {a : R5Pair → ℂ} {c : ℕ × ℕ → ℂ}

theorem r16_paired_trunc (h : ∀ p ∈ S, R3Admissible d e t A Q I W p)
    (hd : 0 < d) (he : 0 < e) (hq : ∀ p ∈ S, 0 < p.q)
    (hr : ∀ r ∈ P, 0 < r.1 ∧ 0 < r.2 ∧ r.1.Coprime r.2)
    (G : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M) (T : Finset ℕ)
    (hg : ∀ m : ℤ, G ((m:ℝ)/M) ≠ 0 → ∃ b ∈ T, m = b)
    (B k : ℕ) {Z L U V : ℝ} (hz : 0 < Z) (hl : 0 ≤ L) (hb : Z * L ≤ B)
    (hL : ∀ p ∈ S, ∀ r ∈ P, r5Length d M p r ≤ L)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (ha : ∀ p ∈ S, ‖a p.original‖ ≤ U) (hc : ∀ r ∈ P, ‖c r‖ ≤ V) :
    ‖r5Paired S P a c (r5Sharp H d e he T G M) -
      (r5Paired S P a c (r5Zero d G M) + r16Nonzero H d e t S P a c G M B)‖ ≤
      ((A.card:ℝ)*Q.card*I.card*W.card) *
        (U * ((P.card:ℝ) * (V * r3TailCost G k 1 L Z))) := by
  let g (p : R3Outer) (r : ℕ × ℕ) := r5Sharp H d e he T G M p r -
    (r5Zero d G M p r + ∑ j ∈ r3SignedFrequencies (2*B), r16First H d e t G M p r B j)
  have hD : 0 ≤ r3TailCost G k 1 L Z := by
    have := apply_nonneg (SchwartzMap.seminorm ℝ (k + 2) 0) (𝓕 G)
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  have hgg (p : R3Outer) (hp : p ∈ S) (r : ℕ × ℕ) (hm : r ∈ r5Mask p P) :
      ‖g p r‖ ≤ r3TailCost G k 1 L Z := by
    obtain ⟨hr',hmask⟩ := mem_filter.mp hm
    have hle := hL p hp r hr'
    exact (r16_first_trunc (h _ hp) hd he (hq _ hp) H r (hr r hr') hmask G hM T hg B k hz
      ((mul_le_mul_of_nonneg_left hle hz.le).trans hb)).trans
        (r3_tail_mono G k hz zero_le_one (by unfold r5Length; positivity) le_rfl hle)
  have hn := (r5_paired_norm hu hv hD ha hc hgg).trans
    (mul_le_mul_of_nonneg_right
      (show (S.card:ℝ) ≤ (A.card:ℝ)*Q.card*I.card*W.card from by exact_mod_cast r3_outer_count h)
      (by positivity))
  simpa only [r16Nonzero, r5Paired, g, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] using hn

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R16Separate

-/
section
open Finset MeasureTheory
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r16Xi (d : ℕ) (M R : ℝ) (c : ℕ × ℕ → ℂ) (x : ℝ) (B : ℕ) (j : ℤ) (r : ℕ × ℕ) :=
  r16W B j * r5Xi d M R c x j r

variable {d : ℕ} {S : Finset R3Outer} {P : Finset (ℕ × ℕ)}
  {M R Q Y : ℝ} {G : 𝓢(ℝ, ℂ)}

set_option maxHeartbeats 800000 in
theorem r16_nonzero_integral (hd : 0 < d) (H e : ℕ) (t : ℤ)
    (hg : ∀ x ∉ Set.Icc (1/2:ℝ) (5/2), G x = 0)
    (hM : 0 < M) (hR : 0 < R) (hQ : 0 < Q)
    (hn : ∀ p ∈ S, 0 < p.n) (hq : ∀ p ∈ S, Q/2 ≤ (p.q:ℝ)*p.w)
    (hY : ∀ p ∈ S, |(H:ℝ)/(M*p.n)| ≤ Y) (hr : ∀ r ∈ P, 0 < r.1 ∧ 0 < r.2)
    (a : R5Pair → ℂ) (c : ℕ × ℕ → ℂ) (B : ℕ) :
    r16Nonzero H d e t S P a c G M B = ((M/((d:ℝ)*R):ℝ):ℂ) *
      ∫ x in r5Window Q Y, ∑ p ∈ S, (a p.original * r5Amp H G M x p) *
        r3Inner (2*B) ((H:ℤ)*e*t) P (r16Xi d M R c x B) p.out := by
  let D (p : R3Outer) (r : ℕ × ℕ) (j : ℤ) :=
    dispersionInversePhase (p.v.1*r.2) ((H:ℤ)*e*t*p.f*j) (p.v.2*r.1)
  let f (p : R3Outer) (r : ℕ × ℕ) (j : ℤ) (x : ℝ) :=
    (a p.original * r5Amp H G M x p) * (r16Xi d M R c x B j r * D p r j)
  have hint (p : R3Outer) (r : ℕ × ℕ) (j : ℤ) :
      IntegrableOn (f p r j) (r5Window Q Y) := by
    apply Continuous.integrableOn_Icc
    have hG := G.continuous
    unfold f r5Amp r16Xi r5Xi crossCuspExp
    fun_prop
  let J := r3SignedFrequencies (2*B)
  have hint' (p : R3Outer) (r : ℕ × ℕ) : IntegrableOn (fun x => ∑ j ∈ J, f p r j x)
      (r5Window Q Y) := integrable_finsetSum J fun j _ => hint p r j
  have hint'' (p : R3Outer) : IntegrableOn (fun x => ∑ r ∈ r5Mask p P, ∑ j ∈ J, f p r j x)
      (r5Window Q Y) := integrable_finsetSum (r5Mask p P) fun r _ => hint' p r
  have hh (p : R3Outer) (x : ℝ) : (a p.original * r5Amp H G M x p) *
      r3Inner (2*B) ((H:ℤ)*e*t) P (r16Xi d M R c x B) p.out =
      ∑ r ∈ r5Mask p P, ∑ j ∈ J, f p r j x := by
    simp only [r3Inner, mul_sum]
    rfl
  simp_rw [hh]
  rw [r16Nonzero,r5Paired,integral_finsetSum S (fun p _ => hint'' p), mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [integral_finsetSum _ (fun r _ => hint' p r), mul_sum, mul_sum]
  refine sum_congr rfl fun r hr' => ?_
  rw [integral_finsetSum _ (fun j _ => hint p r j), mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [r16First,mul_left_comm (c r) (r16W B j),r5_first_integral hd H e t G hg hM hR hQ p (hn _ hp) (hq _ hp) (hY _ hp)
    r (hr _ (mem_filter.mp hr').1) c j]
  have hshift (x : ℝ) (z : ℂ) : r5Amp H G M x p * (r16W B j * z) =
      r16W B j * (r5Amp H G M x p * z) := mul_left_comm _ _ _
  simp only [f, D, r16Xi, mul_assoc, hshift, integral_const_mul]
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R16CS

-/
section
open Finset MeasureTheory
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {d e X : ℕ} {S : Finset R3Outer} {P : Finset (ℕ × ℕ)} {t : ℤ}
  {M R Q Y Z : ℝ} {G : 𝓢(ℝ, ℂ)} {A J I W : Finset ℕ}
  {a : R5Pair → ℂ} {c : ℕ × ℕ → ℂ}

set_option maxHeartbeats 600000 in
theorem r16_nonzero_CS (hd : 0 < d) (he : 0 < e) (ht : t = 1 ∨ t = -1)
    (h : ∀ p ∈ S, R3Admissible d e t A J I W p) (H B : ℕ)
    (hg : ∀ x ∉ Set.Icc (1/2:ℝ) (5/2), G x = 0) (hG : ∀ x, ‖G x‖ ≤ 1)
    (hM : 0 < M) (hR : 0 < R) (hQ : 0 < Q) (hy : 0 ≤ Y)
    (hq : ∀ p ∈ S, Q/2 ≤ (p.q:ℝ)*p.w) (hY : ∀ p ∈ S, |(H:ℝ)/(M*p.n)| ≤ Y)
    (hr : ∀ r ∈ P, R ≤ (r.1:ℝ)*r.2)
    (ha : ∀ p ∈ S, ‖a p.original‖ ≤ 1) (hc : ∀ r ∈ P, ‖c r‖ ≤ 1)
    (hslot : ∀ p ∈ S, e = 1 ∨ p.w = 1)
    (U T : Finset ℕ) (hv : ∀ p ∈ S, p.n*p.w ∈ U ∧ p.b ∈ T)
    (hx : ∀ p ∈ S, p.n*p.w ≤ X) (Ψ : ℕ × ℕ → ℝ)
    (hΨ : ∀ v ∈ r3Congruent e U T, 0 ≤ Ψ v) (hm : ∀ p ∈ S, 1 ≤ Ψ p.v)
    (hZ : ∀ c' : ℕ × ℕ → ℂ, (∀ r ∈ P, ‖c' r‖ ≤ 1) → ∀ x ∈ r5Window Q Y,
      r3SecondExponentialSquare (2*B) 1 ((H:ℤ)*e) A (r3Congruent e U T) P
        (fun j r => r16Xi d M R c' x B (t*j) r) Ψ ≤ Z) :
    ‖r16Nonzero H d e t S P a c G M B‖ ≤
      M/((d:ℝ)*R) * (2*((5+2*Y)/Q)) *
        Real.sqrt (((A.card:ℝ) * J.card * I.card * W.card) * ((r3Tau X:ℝ) * Z)) := by
  have hrp (r : ℕ × ℕ) (hr' : r ∈ P) : 0 < r.1 ∧ 0 < r.2 := by
    have hp : 0 < r.1*r.2 := by exact_mod_cast hR.trans_le (hr r hr')
    exact ⟨Nat.pos_of_ne_zero (fun hz => by simp [hz] at hp),
      Nat.pos_of_ne_zero (fun hz => by simp [hz] at hp)⟩
  rw [r16_nonzero_integral hd H e t hg hM hR hQ (fun p hp => (h _ hp).posn) hq hY hrp a c B,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc (M/((d:ℝ)*R))]
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ M/((d:ℝ)*R) by positivity)
  let L := (5+2*Y)/Q
  let C := ((A.card:ℝ) * J.card * I.card * W.card) * ((r3Tau X:ℝ) * Z)
  have hpt (x : ℝ) (hx' : x ∈ Set.Icc (-L) L) :
      ‖∑ p ∈ S, (a p.original * r5Amp H G M x p) *
        r3Inner (2*B) ((H:ℤ)*e*t) P (r16Xi d M R c x B) p.out‖ ≤ Real.sqrt C := by
    have hh (p : R3Outer) (hp : p ∈ S) : ‖a p.original * r5Amp H G M x p‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha _ hp)).trans (hG _)
    have hs := (r3_outer_CS hd he ht h hslot U T hv hx Ψ hΨ hm (2*B) H P (r16Xi d M R c x B) _ hh).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hZ c hc x hx') (by positivity)) (by positivity))
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hs
  have hi := norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top (μ := volume)) hpt
  refine hi.trans_eq ?_
  have hL : 0 ≤ L := by unfold L; positivity
  rw [Real.volume_real_Icc_of_le (neg_le_self hL)]
  unfold L C
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R16Estimate

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {d e X : ℕ} {S : Finset R3Outer} {P : Finset (ℕ × ℕ)} {t : ℤ}
  {M R Q Y Z : ℝ} {G : 𝓢(ℝ, ℂ)} {A J I W : Finset ℕ}
  {a : R5Pair → ℂ} {c : ℕ × ℕ → ℂ}

theorem r16_nonzero_scale (H B : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    r16Nonzero H d e t S P a c G M B =
    (α:ℂ)*β*r16Nonzero H d e t S P (fun u => a u / α) (fun r => c r / β) G M B := by
  have h₁ : (α:ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have h₂ : (β:ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  simp only [r16Nonzero,r5Paired,mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => sum_congr rfl fun j _ => ?_
  field_simp

set_option maxHeartbeats 550000 in
theorem r16_paired_CS (hd : 0 < d) (he : 0 < e) (ht : t = 1 ∨ t = -1)
    (h : ∀ p ∈ S, R3Admissible d e t A J I W p) (H B : ℕ)
    (hg : ∀ x ∉ Set.Icc (1/2:ℝ) (5/2), G x = 0) (hG : ∀ x, ‖G x‖ ≤ 1)
    (hM : 0 < M) (hR : 0 < R) (hQ : 0 < Q) (hy : 0 ≤ Y)
    (hq : ∀ p ∈ S, Q/2 ≤ (p.q:ℝ)*p.w) (hY : ∀ p ∈ S, |(H:ℝ)/(M*p.n)| ≤ Y)
    (hr : ∀ r ∈ P, R ≤ (r.1:ℝ)*r.2) (hcop : ∀ r ∈ P, r.1.Coprime r.2)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ p ∈ S, ‖a p.original‖ ≤ α) (hc : ∀ r ∈ P, ‖c r‖ ≤ β)
    (hslot : ∀ p ∈ S, e = 1 ∨ p.w = 1)
    (U T : Finset ℕ) (hv : ∀ p ∈ S, p.n*p.w ∈ U ∧ p.b ∈ T)
    (hx : ∀ p ∈ S, p.n*p.w ≤ X) (Ψ : ℕ × ℕ → ℝ)
    (hΨ : ∀ v ∈ r3Congruent e U T, 0 ≤ Ψ v) (hm : ∀ p ∈ S, 1 ≤ Ψ p.v)
    (hZ : ∀ c' : ℕ × ℕ → ℂ, (∀ r ∈ P, ‖c' r‖ ≤ 1) → ∀ x ∈ r5Window Q Y,
      r3SecondExponentialSquare (2*B) 1 ((H:ℤ)*e) A (r3Congruent e U T) P
        (fun j r => r16Xi d M R c' x B (t*j) r) Ψ ≤ Z)
    (V : Finset ℕ) (hg' : ∀ m : ℤ, G ((m:ℝ)/M) ≠ 0 → ∃ b ∈ V, m = b)
    (k : ℕ) {L D : ℝ} (hD : 0 < D) (hl : 0 ≤ L) (hb : D * L ≤ B)
    (hL : ∀ p ∈ S, ∀ r ∈ P, r5Length d M p r ≤ L) :
    ‖r5Paired S P a c (r5Sharp H d e he V G M) - r5Paired S P a c (r5Zero d G M)‖ ≤
    (α*β) * (r5CSCost X d M R Q Y Z A J I W + r5TruncCost G k L D A J I W P) := by
  have hq' (p : R3Outer) (hp : p ∈ S) : 0 < p.q := by
    exact_mod_cast pos_of_mul_pos_left ((half_pos hQ).trans_le (hq _ hp)) (by positivity)
  have hr' (r : ℕ × ℕ) (hrp : r ∈ P) : 0 < r.1 ∧ 0 < r.2 ∧ r.1.Coprime r.2 := by
    have hp : 0 < r.1*r.2 := by exact_mod_cast hR.trans_le (hr r hrp)
    exact ⟨Nat.pos_of_ne_zero (fun hz => by simp [hz] at hp),
      Nat.pos_of_ne_zero (fun hz => by simp [hz] at hp),hcop _ hrp⟩
  have ha' (p : R3Outer) (hp : p ∈ S) : ‖a p.original / α‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα, div_le_one hα]
    exact ha _ hp
  have hc' (r : ℕ × ℕ) (hrp : r ∈ P) : ‖c r / β‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ, div_le_one hβ]
    exact hc _ hrp
  have hcs : ‖r16Nonzero H d e t S P a c G M B‖ ≤ α*β*r5CSCost X d M R Q Y Z A J I W := by
    rw [r16_nonzero_scale H B hα hβ, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hα, abs_of_pos hβ]
    exact mul_le_mul_of_nonneg_left (r16_nonzero_CS (a := fun u => a u / α)
      (c := fun r => c r / β) hd he ht h H B hg hG hM hR hQ hy hq hY hr ha' hc'
      hslot U T hv hx Ψ hΨ hm hZ) (by positivity)
  have htr := r16_paired_trunc (H := H) h hd he hq' hr' G hM V hg' B k hD hl hb hL
    hα.le hβ.le ha hc
  generalize r5Paired S P a c (r5Sharp H d e he V G M) = E,
    r5Paired S P a c (r5Zero d G M) = E₀, r16Nonzero H d e t S P a c G M B = F at *
  rw [show E-E₀ = F + (E-(E₀+F)) by abel]
  refine (norm_add_le _ _).trans ((add_le_add hcs htr).trans_eq ?_)
  unfold r5TruncCost
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R16Branch

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {s : Bool} {H M N Q D R d e F B k : ℕ} {t : ℤ}
  {A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ} {U V δ Z : ℝ}

set_option maxHeartbeats 950000 in
theorem r16_branch_estimate (hm : 0 < M) (hn : 0 < N) (hq : 0 < Q) (hr : 0 < R)
    (hd : d ∈ r4Ds H D) (he : e ∈ r4Aux H N) (hs : s = true → e = 1)
    (hf : 2*N ≤ Q*D*r4ZeroE H N*F)
    (hk : 0 < δ) (hb : δ * r5LengthCap M Q D R ≤ B)
    (hu : 0 < U) (hv : 0 < V)
    (ha : ∀ n ∈ Ioc N (2*N), |A n| ≤ U) (hc : ∀ r ∈ r4Rs H R, ‖ell d r‖ ≤ V)
    (hz : ∀ (c : ℕ × ℕ → ℂ), (∀ r ∈ r5PhysP s H R e, ‖c r‖ ≤ 1) →
        ∀ x ∈ r5Window ((Q:ℝ)*r5WSize s R) ((H:ℝ)/((M:ℝ)*N)),
        r5PhysSquare s H N R e F (2*B)
          (fun j r => r16Xi d M ((R:ℝ)*r5WSize (!s) R) c x B (t*j) r) ≤ Z)
    (ht : t = 1 ∨ t = -1) :
    ‖r5BranchResidual s H M N R d e (r4_aux_pos he) (r4Band Q) A ell t‖ ≤
    r5PhysCost s H M N Q D R d e F k U V δ Z := by
  let S := r5PhysBranch s H N Q R d e t
  have h := r5_phys_admissible (s := s) (R := R) hn hd he hf t
  have hQ : 0 < (Q:ℝ)*r5WSize s R := by exact_mod_cast Nat.mul_pos hq (r5_wsize_pos s hr)
  have hR : 0 < (R:ℝ)*r5WSize (!s) R := by exact_mod_cast Nat.mul_pos hr (r5_wsize_pos (!s) hr)
  have hp (p : R3Outer) (h₁ : p ∈ S) : (Q:ℝ)*r5WSize s R / 2 ≤ (p.q:ℝ)*p.w :=
    (half_le_self hQ.le).trans (by exact_mod_cast (r5_phys_bounds h₁).2.2.1)
  have hp' (r : ℕ × ℕ) (h₁ : r ∈ r5PhysP s H R e) : (R:ℝ)*r5WSize (!s) R ≤ (r.1:ℝ)*r.2 :=
    by exact_mod_cast (r5_physP_bounds h₁).1
  have hslot (p : R3Outer) (h₁ : p ∈ S) : e = 1 ∨ p.w = 1 := by
    by_cases hx : s = true
    · exact Or.inl (hs hx)
    · have hw := (h _ h₁).hw
      exact Or.inr (by simpa [r5W,hx] using hw)
  have hvt (p : R3Outer) (h₁ : p ∈ S) : p.n*p.w ∈ r5PhysU s N R e ∧ p.b ∈ r5MS N := by
    obtain ⟨hv',hb',_⟩ := r5_phys_bounds h₁
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hb'
    exact ⟨hv',mem_Ioc.mpr ⟨by omega,by omega⟩⟩
  have hx (p : R3Outer) (h₁ : p ∈ S) : p.n*p.w ≤ 4*N*r5WSize s R :=
    (mem_Icc.mp (mem_filter.mp (r5_phys_bounds h₁).1).1).2
  have hα : 0 < U^2 * (if s then V else 1) := by split <;> positivity
  have hβ : 0 < V * (if s then 1 else V) := by split <;> positivity
  have h₀ : 0 ≤ r5LengthCap M Q D R := by unfold r5LengthCap; positivity
  refine (r16_paired_CS (a := r5PhysA s d A ell) (c := r5PhysC s d ell)
    (mem_filter.mp (mem_filter.mp hd).1).2.1.pos (r4_aux_pos he) ht h H B
    r5_test_closed r5_test_norm (by exact_mod_cast hm) hR hQ (by positivity) hp
    (fun _ h₁ => r5_shift_bound hm hn h₁) hp' (fun _ h₁ => (r5_physP_bounds h₁).2.2.2.1)
    hα hβ (fun _ h₁ => r5_physA_bound hu ha hc h₁) (fun _ h₁ => r5_physC_bound hv hc h₁)
    hslot _ _ hvt hx (fun v => r5Weight N v.2) (fun _ _ => r5_weight_nonneg _ _)
    (fun _ h₁ => r5_weight_one_Ioc hn (r5_phys_bounds h₁).2.1) hz
    (r5MS M) (r5_sample_support hm) k hk h₀ hb (fun _ h₁ _ h₂ => r5_length_cap hd h₁ h₂)).trans_eq ?_
  unfold r5PhysCost
  congr 1
  split <;> ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R16Reduction

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {H M N Q D R d e F B k J P : ℕ}
  {A A₀ : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}

theorem r16_good_cost_of_square {δ : ℝ} (j : ℕ) (Z : ℕ → ℝ)
    (hp : R4Physical (2^k) P M N A₀ A)
    (hsc : R4Scale (2^k) (r4X (2^k) N) Q D R)
    (hv : R4Lambda J D R (2^k) ell)
    (hf : 2*N ≤ Q*D*r4ZeroE (2^k) N*F)
    (hk : 0 < δ) (hb : δ * r5LengthCap M Q D R ≤ B) :
    let H : ℕ := 2^k
    let s := r5DispShort H N
    (∀ e ∈ r4Aux H N, ∀ d ∈ r4Ds H D, ∀ t : ℤ, (t = 1 ∨ t = -1) → ∀ (c : ℕ × ℕ → ℂ), (∀ r ∈ r5PhysP s H R e, ‖c r‖ ≤ 1) →
        ∀ x ∈ r5Window ((Q:ℝ)*r5WSize s R) ((H:ℝ)/((M:ℝ)*N)),
        r5PhysSquare s H N R e F (2*B)
          (fun j r => r16Xi d M ((R:ℝ)*r5WSize (!s) R) c x B (t*j) r) ≤ Z e) →
    r5GoodCost H M N Q D R A ell ≤
      ∑ d ∈ r4Ds H D, ∑ e ∈ r4Aux H N,
        2*r5PhysCost s H M N Q D R d e F j (r5DispU H N) (r5DispV J D R) δ (Z e) := by
  intro H s hz
  refine r5_good_cost_of_branch s k M N Q D R A ell
    (fun d e => r5PhysCost s H M N Q D R d e F j (r5DispU H N) (r5DispV J D R) δ (Z e)) ?_
  intro d hd e he t ht
  have hu : 0 < r5DispU H N := by unfold r5DispU; positivity
  have hv' : 0 < r5DispV J D R := by unfold r5DispV; positivity
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  exact r16_branch_estimate (hn.trans_le hp.order) hn hsc.qpos hsc.rpos hd he
    (r5_disp_short_aux he) hf hk hb hu hv' (r5_coefA hp) (r5_coefC hv hd) (hz _ he _ hd _ ht) ht

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R16Square

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r16Input (s : Bool) (H M N Q D R e F B : ℕ) (Z : ℝ) : Prop :=
  ∀ d ∈ r4Ds H D, ∀ t : ℤ, (t = 1 ∨ t = -1) → ∀ (c : ℕ × ℕ → ℂ),
    (∀ r ∈ r5PhysP s H R e, ‖c r‖ ≤ 1) →
    ∀ x ∈ r5Window ((Q:ℝ)*r5WSize s R) ((H:ℝ)/((M:ℝ)*N)),
      r5PhysSquare s H N R e F (2*B)
        (fun j r => r16Xi d M ((R:ℝ)*r5WSize (!s) R) c x B (t*j) r) ≤ Z

def R16SmoothSquare : Prop := ∀ J P : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
  ∀ [R6Large H], R6Slow H k J → ∀ (M N Q D R : ℕ) (A₀ A : ℕ → ℝ),
    R4Physical H P M N A₀ A → R4Scale H (r4X H N) Q D R →
    R6DispRanges H M N Q D R (r6BoxU H) →
    ∀ x : R6Axis, R6Fit H M N Q D R (r5DispShort H N) x → x.middle →
    ∀ e ∈ r4Aux H N, r16Input (r5DispShort H N) H M N Q D R e
      (r6DispF N Q D (r4ZeroE H N)) (r6DispB M Q D R (r6BoxU H)) ((H:ℝ)^(x.z-1591*r6ι))

set_option maxHeartbeats 900000 in
theorem r16_middle (hs : R16SmoothSquare) : R16Middle := by
  intro J P
  have hu : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨j,hj⟩ := r6_rapid 2 (show 0 < r6η by unfold r6η;norm_num)
  filter_upwards [hs J P,hu.eventually hj,hu.eventually_ge_atTop 64] with k hs' ht hH
  intro H hh hl M N Q D R A₀ A ell hp hsc hv h x hx hm'
  let s := r5DispShort H N
  let Z := (H:ℝ)^(x.z-1591*r6ι)
  have hδ : 0 < r6BoxU H := Real.rpow_pos_of_pos r6_pos _
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hm := hn.trans_le hp.order
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N hm).trans hp.upper
  have hR : R ≤ H := (Nat.le_mul_of_pos_left R (by decide : 0 < 2)).trans h.rmax
  have he' := r4_zero_e_pos (by positivity : 0 < (2^k:ℕ)) N
  have hqd : Q*D ≤ H := ((Nat.le_mul_of_pos_right _ he').trans h.qde).trans hN
  have hq := (Nat.le_mul_of_pos_right _ hsc.dpos).trans hqd
  have hd := (Nat.le_mul_of_pos_left _ hsc.qpos).trans hqd
  have hE : r4ZeroE H N ≤ H :=
    ((Nat.le_mul_of_pos_left _ (Nat.mul_pos hsc.qpos hsc.dpos)).trans h.qde).trans hN
  obtain ⟨hf,hb⟩ := r6_cut_pos hn hm hsc.qpos hsc.dpos hsc.rpos he' hδ
  obtain ⟨hF,hB⟩ := r6_cuts_upper hsc.rpos hf hb h.height

  have hZ : R6Up H Z (x.z-1591*r6ι) := r6_exact H _
  have h₀ := hs' hl M N Q D R A₀ A hp hsc h x hx hm'
  have h₁ := r16_good_cost_of_square j (fun _ => Z) hp hsc hv
    (r6_f_lower hsc.qpos hsc.dpos he' N) hδ (Nat.le_ceil _) h₀
  refine h₁.trans ?_
  have hD' := (r6_from_eq hx.d).of_le (Nat.cast_nonneg (α := ℝ) (r4Ds H D).card)
    (Nat.cast_le.mpr ((card_filter_le _ _).trans (r6_band_card D)))
  have hE' := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times hx.e').of_le
    (Nat.cast_nonneg (α := ℝ) (r4Aux H N).card) (by exact_mod_cast r5_bad_aux_card H N)
  have hz := r6_fit_F hx h
  apply le_trans (b := ∑ d ∈ r4Ds H D, ∑ _e ∈ r4Aux H N,
    2*r6PhysCost s H M N Q R d (r6DispF N Q D (r4ZeroE H N)) (r5DispU H N) (r5DispV J D R)
      (1/(H:ℝ)^2) Z)
  · exact sum_le_sum fun d _ => sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
      (r6_phys_reduced ht hH hm hsc.rpos hq hd hR hN hF d e _ _ le_rfl) (by norm_num)
  exact ((r6_sum_up hD' fun d hd' => r6_sum_up hE' fun _ _ =>
    r6_cost_phys hl hx hz hd' hZ).raise (b := x.v-740*r6ι) (by linarith only [r6_ιpos])).le

theorem frozen_of_smooth_square (hs : R16SmoothSquare) : Frozen :=
  frozen_of_middle (r16_middle hs)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R15GramKernel

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15Gram
open Filter Set MeasureTheory R13Mass
open scoped UpperHalfPlane MatrixGroups Pointwise Classical
noncomputable section

def shift (q : ℕ) (u : (ZMod q)ˣ) := ((u : ZMod q).val:ℝ)/q

def point (x y : ℝ) := upperFromCoordinates (x,y)

theorem point_re (x : ℝ) {y : ℝ} (hy : 0 < y) : (point x y).re = x := by
  rw [point,upperFromCoordinates,UpperHalfPlane.ofComplex_apply_of_im_pos (z:=⟨x,y⟩) hy]
  rfl

theorem point_im (x : ℝ) {y : ℝ} (hy : 0 < y) : (point x y).im = y := by
  rw [point,upperFromCoordinates,UpperHalfPlane.ofComplex_apply_of_im_pos (z:=⟨x,y⟩) hy]
  rfl

theorem point_cont {α : Type*} [TopologicalSpace α] {X Y : α → ℝ} {p : α}
    (hx : ContinuousAt X p) (hy : ContinuousAt Y p) (hp : 0 < Y p) :
    ContinuousAt (fun t => point (X t) (Y t)) p := by
  have h : ContinuousAt (fun t => (⟨X t,Y t⟩:ℂ)) p :=
    by
      have he : (fun t => (⟨X t,Y t⟩:ℂ)) = fun t => (X t:ℂ)+(Y t:ℂ)*Complex.I := by
        funext t; apply Complex.ext <;> simp
      rw [he]
      exact (Complex.continuous_ofReal.continuousAt.comp hx).add
        ((Complex.continuous_ofReal.continuousAt.comp hy).mul continuousAt_const)
  have hu : ContinuousAt (UpperHalfPlane.ofComplex : ℂ → ℍ) (⟨X p,Y p⟩:ℂ) :=
    UpperHalfPlane.ofComplex.continuousOn.continuousAt (UpperHalfPlane.ofComplex.open_source.mem_nhds
      ⟨⟨⟨X p,Y p⟩,hp⟩,mem_univ _,rfl⟩)
  exact hu.tendsto.comp h

def kernel (s : ℍ → ℂ) (q : ℕ) (u : (ZMod q)ˣ) (y x : ℝ) : ℝ :=
  let D := (q:ℝ)^2 * (x^2+y^2)
  ‖s (point (x-shift q u) y)‖ * ‖s (point (shift q u⁻¹-x/D) (y/D))‖

variable {N : ℕ} {a b : ℝ} {s : ℍ → ℂ}

private theorem fin_moduli (N : ℕ) (a : ℝ) :
    {q : EisensteinDenominator N | (q.val:ℝ) ≤ 1/a}.Finite := by
  refine ((Set.finite_Iic ⌊1/a⌋₊).preimage
    (show Set.InjOn (Subtype.val : EisensteinDenominator N → ℕ) _ from Subtype.val_injective.injOn)).subset ?_
  exact fun _ h => Nat.le_floor h

def moduli (N : ℕ) (a : ℝ) := (fin_moduli N a).toFinset

theorem mem_moduli (q : EisensteinDenominator N) : q ∈ moduli N a ↔ (q.val:ℝ) ≤ 1/a :=
  (fin_moduli N a).mem_toFinset

def Periodic (s : ℍ → ℂ) := ∀ (k : ℤ) (z : ℍ), ‖s (ModularGroup.T^k • z)‖ = ‖s z‖

def Supported (s : ℍ → ℂ) (a b : ℝ) := ∀ z, z.im ∉ Icc a b → s z = 0

theorem Periodic.point_add (ht : Periodic s) (x : ℝ) {y : ℝ} (hy : 0 < y) (k : ℤ) :
    ‖s (point (x+k) y)‖ = ‖s (point x y)‖ := by
  have he : point (x+k) y = ModularGroup.T^k • point x y := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change (point (x+k) y).re = (ModularGroup.T^k • point x y).re
      rw [ModularGroup.re_T_zpow_smul,point_re _ hy,point_re _ hy]
    · change (point (x+k) y).im = (ModularGroup.T^k • point x y).im
      rw [ModularGroup.im_T_zpow_smul,point_im _ hy,point_im _ hy]
  rw [he,ht k]

variable {q : ℕ} [NeZero q]

theorem kernel_cont (hs : Continuous s) (u : (ZMod q)ˣ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    ContinuousAt (fun r : ℝ × ℝ => kernel s q u r.1 r.2) p := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let D (r : ℝ × ℝ) := (q:ℝ)^2 * (r.2^2+r.1^2)
  have hc : Continuous D := by unfold D;fun_prop
  have hd : 0 < D p := by unfold D;positivity
  have h₁ := point_cont (X:=fun r : ℝ × ℝ => r.2-shift q u) (Y:=Prod.fst)
    (by fun_prop) continuous_fst.continuousAt hp
  have h₂ := point_cont (X:=fun r : ℝ × ℝ => shift q u⁻¹-r.2/D r)
    (Y:=fun r : ℝ × ℝ => r.1/D r)
    (continuousAt_const.sub (continuous_snd.continuousAt.div hc.continuousAt hd.ne'))
    (continuous_fst.continuousAt.div hc.continuousAt hd.ne') (div_pos hp hd)
  exact (hs.continuousAt.comp h₁).norm.mul (hs.continuousAt.comp h₂).norm

theorem kernel_zero (hb : Supported s a b) (u : (ZMod q)ˣ)
    (x : ℝ) {y : ℝ} (hy : 0 < y) (hl : y < a*((q:ℝ)^2*(x^2+y^2))) :
    kernel s q u y x = 0 := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hd : 0 < (q:ℝ)^2*(x^2+y^2) := by positivity
  unfold kernel
  dsimp only
  have hl₀ : y / ((q:ℝ)^2*(x^2+y^2)) < a := (div_lt_iff₀ hd).mpr hl
  have hz (t) : s (point t (y/((q:ℝ)^2*(x^2+y^2)))) = 0 :=
    hb _ (by rw [point_im _ (div_pos hy hd)]
             exact fun h => (not_lt.mpr h.1) hl₀)
  rw [hz,norm_zero,mul_zero]

end
end Goldbach.Dyadic2k.HighModulus.R15Gram
end

/- Source module R15GramIntegral

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15Gram
open Filter Set MeasureTheory R13Mass
open scoped UpperHalfPlane MatrixGroups Pointwise Classical
noncomputable section

variable {a b : ℝ} {s : ℍ → ℂ} {q : ℕ} [NeZero q]

theorem kernel_compact (ha : 0 < a) (hb : Supported s a b) (u : (ZMod q)ˣ)
    {y : ℝ} (hy : 0 < y) : ∀ x ∉ Icc (-(1/a)) (1/a), kernel s q u y x = 0 := by
  intro x hx
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (NeZero.pos q)
  have hx' : 1/a < |x| := not_le.mp fun h => hx (abs_le.mp h)
  have h := (div_lt_iff₀ ha).mp hx'
  apply kernel_zero hb u x hy
  calc
    y < |x| *a*y := by simpa using mul_lt_mul_of_pos_right h hy
    _ ≤ a*(x^2+y^2) := by
      rw [mul_comm |x| a,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs x,sq_nonneg (|x|-y)]) ha.le
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq)) ha.le

theorem kernel_modulus (ha : 0 < a) (hb : Supported s a b) (u : (ZMod q)ˣ)
    {y : ℝ} (hy : a ≤ y) (hq : 1/a < (q:ℝ)) (x : ℝ) : kernel s q u y x = 0 := by
  have hy' := ha.trans_le hy
  have h := (div_lt_iff₀ ha).mp hq
  have h' := h.trans_le (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg q))
  have h₁ : 1 < (q:ℝ)*a*(q*y) := one_lt_mul_of_lt_of_le h h'.le
  apply kernel_zero hb u x hy'
  have h₂ : y < a * ((q:ℝ)^2*y^2) := by
    convert mul_lt_mul_of_pos_right h₁ hy' using 1 <;> ring
  exact h₂.trans_le (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)) ha.le)

theorem kernel_integrable (ha : 0 < a) (hs : Continuous s) (hb : Supported s a b)
    (u : (ZMod q)ˣ) {y : ℝ} (hy : 0 < y) : Integrable (kernel s q u y) := by
  have hc : Continuous (kernel s q u y) := by
    have h : Continuous (fun x : ℝ => (y,x)) := continuous_const.prodMk continuous_id
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (kernel_cont hs u (y,x) hy).comp (f:=fun t : ℝ => (y,t)) h.continuousAt
  exact (hc.continuousOn.integrableOn_compact isCompact_Icc).integrable_of_forall_notMem_eq_zero
    (kernel_compact ha hb u hy)

theorem orbital_integrable (ha : 0 < a) (hs : Continuous s) (hb : Supported s a b)
    (u : (ZMod q)ˣ) : IntegrableOn (fun y : ℝ => (y^2)⁻¹ * ∫ x, kernel s q u y x) (Icc a b) := by
  let K (p : ℝ × ℝ) := (p.1^2)⁻¹ * kernel s q u p.1 p.2
  let B := Icc (-(1/a)) (1/a)
  have hc : ContinuousOn K (Icc a b ×ˢ B) := by
    intro p hp
    have hy : 0 < p.1 := ha.trans_le hp.1.1
    exact (((continuous_fst.continuousAt.pow 2).inv₀ (pow_ne_zero 2 hy.ne')).mul
      (kernel_cont hs u p hy)).continuousWithinAt
  have hi : Integrable K ((volume.restrict (Icc a b)).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine hi.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  simp only [K,integral_const_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (kernel_compact ha hb u (ha.trans_le hy.1))]

theorem periodized_real (f : ℝ → ℝ) (hf : Integrable f) (r : ℝ) :
    IntegrableOn (fun x => ∑' n : ℤ, f (x + (r + (n : ℝ)))) (Ico (0:ℝ) 1) ∧
    (∫ x in Ico (0:ℝ) 1, ∑' n : ℤ, f (x + (r + (n : ℝ)))) = ∫ x, f x := by
  obtain ⟨hi,he⟩ := periodized_shift_integrable_integral (fun x => (f x:ℂ)) hf.ofReal r
  simp_rw [← Complex.ofReal_tsum] at hi he
  constructor
  · exact hi.re
  · rw [integral_complex_ofReal,integral_complex_ofReal] at he
    exact Complex.ofReal_injective he

end
end Goldbach.Dyadic2k.HighModulus.R15Gram
end

/- Source module R15GramOrbit

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15Gram
open Filter Set MeasureTheory R13Mass
open BilateralLocal.Petersson (peterssonHighStrip peterssonHighStrip_overlap periodize
  periodize_summable unique_translate)
open scoped UpperHalfPlane MatrixGroups Pointwise Classical
noncomputable section

def orbit (N : ℕ) (s : ℍ → ℂ) (z : ℍ) :=
  ∑' g : Gamma0Perm N, ‖cuspStrip.indicator s (g • z)‖

def row (N : ℕ) (s : ℍ → ℂ) (z : ℍ) (r : Option (EisensteinPrimitiveRow N)) :=
  ‖s ((normalizedCuspRepresentative N r).val • z)‖

variable {s : ℍ → ℂ} {a b : ℝ} {N : ℕ} [NeZero N]

theorem Supported.strip (hb : Supported s a b) :
    ∀ z ∉ peterssonHighStrip a, cuspStrip.indicator s z = 0 := by
  intro z hz
  by_cases hs : z ∈ cuspStrip
  · rw [indicator_of_mem hs]
    exact hb z (fun h => hz ⟨hs,h.1⟩)
  exact indicator_of_notMem hs _

theorem orbit_bound (N : ℕ) [NeZero N] (ha : 0 < a) (hb : Supported s a b) (z : ℍ) :
    ‖periodize N (cuspStrip.indicator s) z‖ ≤ orbit N s z :=
  norm_tsum_le_tsum_norm (periodize_summable N ha hb.strip z).norm

omit [NeZero N] in
theorem orbit_invariant (g : Gamma0Perm N) (z : ℍ) :
    orbit N s (g • z) = orbit N s z := by
  simp only [orbit,←mul_smul]
  exact (Equiv.mulRight g).tsum_eq (fun k : Gamma0Perm N => ‖cuspStrip.indicator s (k • z)‖)

omit [NeZero N] in
theorem Periodic.invariant (ht : Periodic s) (h : gamma0Infinity N) (z : ℍ) :
    ‖s (h • z)‖ = ‖s z‖ := by
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp h.property
  change ‖s ((h:Gamma0Perm N) • z)‖ = _
  rw [←hk]
  change ‖s (((gamma0Translation N ^ k : Gamma0Perm N):ModularPermGroup) • z)‖ = _
  rw [Subgroup.coe_zpow]
  change ‖s ((modularPerm ModularGroup.T ^ k) • z)‖ = _
  rw [modularPerm_zpow,modularPerm_smul,ht k]

omit [NeZero N] in
theorem norm_rep (ht : Periodic s) (g : Gamma0Perm N) (z : ℍ) :
    ‖s (rightCosetRep (gamma0Infinity N) (Quotient.mk _ g) • z)‖ = ‖s (g • z)‖ := by
  let r := rightCosetRep (gamma0Infinity N) (Quotient.mk _ g)
  have he : Quotient.mk (QuotientGroup.rightRel (gamma0Infinity N)) r = Quotient.mk _ g :=
    Quotient.out_eq _
  let h : gamma0Infinity N := ⟨r*g⁻¹,QuotientGroup.rightRel_apply.mp (Quotient.exact he.symm)⟩
  have hu := ht.invariant h (g • z)
  change ‖s ((r*g⁻¹) • (g • z))‖ = _ at hu
  rwa [←mul_smul,inv_mul_cancel_right] at hu

theorem orbit_rows (N : ℕ) [NeZero N] (ha : 0 < a) (ht : Periodic s)
    (hb : Supported s a b) (z : ℍ) :
    Summable (row N s z) ∧ orbit N s z = ∑' r, row N s z r := by
  let Q := Quotient (QuotientGroup.rightRel (gamma0Infinity N))
  let e : Q × gamma0Infinity N ≃ Gamma0Perm N :=
    (Equiv.prodComm _ _).trans (Equiv.ofBijective _ (rightCosetRep_bijective _))
  let F := fun g : Gamma0Perm N => ‖cuspStrip.indicator s (g • z)‖
  have hf : Summable F := (periodize_summable N ha hb.strip z).norm
  have hcomp : Summable (fun q => F (e q)) := hf.comp_injective e.injective
  let G (q : Q) := ∑' g : gamma0Infinity N, F (e (q,g))
  let E := normalizedCuspClassEquiv N
  have heq (q : Q) : G q = ‖s (rightCosetRep (gamma0Infinity N) q • z)‖ := by
    let w := rightCosetRep (gamma0Infinity N) q • z
    have he (g : gamma0Infinity N) : F (e (q,g)) = ‖cuspStrip.indicator s (g • w)‖ := by
      change ‖cuspStrip.indicator s (((g:Gamma0Perm N) * rightCosetRep (gamma0Infinity N) q) • z)‖ = _
      rw [mul_smul]
      rfl
    have hex : ∃! g : gamma0Infinity N, g • w ∈ cuspStrip := unique_translate N w
    obtain ⟨g,hg,hu⟩ := hex
    rw [show G q = _ from tsum_eq_single g (f:=fun t => F (e (q,t))) (by
      intro t ht'
      rw [he t,indicator_of_notMem (show t • w ∉ cuspStrip from fun hm => ht' (hu t hm)),norm_zero])]
    rw [he g,indicator_of_mem (show g • w ∈ cuspStrip from hg),ht.invariant]
  have hw : row N s z = G ∘ E := by
    funext r
    rw [Function.comp_apply,heq]
    exact (norm_rep ht (gamma0PermHom N (normalizedCuspRepresentative N r)) z).symm
  rw [hw]
  refine ⟨hcomp.prod.comp_injective E.injective,?_⟩
  change (∑' g, F g) = ∑' r, G (E r)
  rw [E.tsum_eq G,←e.tsum_eq F,hcomp.tsum_prod]

private def optionUnitSum (A : Type*) : PUnit.{1} ⊕ A ≃ Option A where
  toFun := Sum.elim (fun _ => none) some
  invFun
    | none => Sum.inl PUnit.unit
    | some p => Sum.inr p
  left_inv x := by cases x with | inl i => cases i; rfl | inr _ => rfl
  right_inv x := by cases x <;> rfl

theorem tsum_option_split {A : Type*} (f : Option A → ℝ) (hSum : Summable (fun p => f (some p))) :
    (∑' p, f p) = f none + ∑' p, f (some p) := by
  let G (_ : PUnit.{1}) := f none
  let H (p : A) := f (some p)
  have hG : Summable G := (hasSum_fintype G).summable
  calc
    _ = ∑' v : PUnit.{1} ⊕ A, f (optionUnitSum A v) := ((optionUnitSum A).tsum_eq f).symm
    _ = ∑' v : PUnit.{1} ⊕ A, Sum.elim G H v := tsum_congr fun v => by cases v <;> rfl
    _ = (∑' v, G v) + ∑' p, H p := Summable.tsum_sum hG hSum
    _ = _ := by rw [tsum_fintype (f := G)]; simp [G, H]

end
end Goldbach.Dyadic2k.HighModulus.R15Gram
end

/- Source module R15GramBox

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15Gram
open Filter Set MeasureTheory R13Mass
open scoped UpperHalfPlane MatrixGroups Pointwise Classical
noncomputable section

def box (X Y : Set ℝ) : Set ℍ := {z | z.re ∈ X ∧ z.im ∈ Y}

variable {X Y : Set ℝ}

theorem box_meas (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    MeasurableSet (box X Y) :=
  (UpperHalfPlane.continuous_re.measurable hX).inter (UpperHalfPlane.continuous_im.measurable hY)

theorem box_image (hY : ∀ y ∈ Y, 0 < y) :
    upperCoordinates '' box X Y = X ×ˢ Y := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact hz
  · intro hp
    exact ⟨⟨⟨p.1,p.2⟩,hY _ hp.2⟩,hp,rfl⟩

theorem box_compact (hX : IsCompact X) (hY : IsCompact Y) (hy : ∀ y ∈ Y, 0 < y) :
    IsCompact (box X Y) := by
  have he : box X Y = (fun p : ℝ × ℝ => point p.1 p.2) '' (X ×ˢ Y) := by
    rw [←box_image hy,image_image]
    simp [point,upperFromCoordinates_upperCoordinates]
  rw [he]
  exact (hX.prod hY).image_of_continuousOn fun p hp =>
    (point_cont (X:=Prod.fst) (Y:=Prod.snd) continuous_fst.continuousAt
      continuous_snd.continuousAt (hy p.2 hp.2)).continuousWithinAt

theorem integrate_box (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hy : ∀ y ∈ Y, 0 < y) (F : ℍ → ℝ) (hF : IntegrableOn F (box X Y)) :
    IntegrableOn (fun y : ℝ => (y^2)⁻¹ * ∫ x in X, F (point x y)) Y ∧
    (∫ z in box X Y, F z) = ∫ y in Y, (y^2)⁻¹ * ∫ x in X, F (point x y) := by
  let G := fun z => (F z:ℂ)
  have hI : IntegrableOn G (box X Y) := hF.ofReal
  have hi := (integrableOn_hyperbolic_iff (box_meas hX hY) G).mp hI
  have he := hyperbolic_setIntegral_coordinates (box_meas hX hY) G
  rw [box_image hy,Measure.volume_eq_prod,←Measure.prod_restrict] at he
  rw [box_image hy,IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict] at hi
  rw [integral_prod_symm _ hi] at he
  have hv (y : ℝ) : (∫ x in X, coordinateIntegrand G (x,y)) =
      (((y^2)⁻¹ * ∫ x in X, F (point x y):ℝ):ℂ) := by
    simp only [coordinateIntegrand,G,point,integral_const_mul,Complex.real_smul,
      integral_complex_ofReal,Complex.ofReal_mul]
  have hm := hi.integral_prod_right
  simp_rw [hv] at he hm
  have hu : G = fun z => (F z:ℂ) := rfl
  rw [hu,integral_complex_ofReal,integral_complex_ofReal] at he
  exact ⟨hm.re,Complex.ofReal_injective he⟩

end
end Goldbach.Dyadic2k.HighModulus.R15Gram
end

/- Source module R15GramRows

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15Gram
open Filter Set MeasureTheory R13Mass
open scoped UpperHalfPlane MatrixGroups Pointwise Classical
noncomputable section

private theorem normalizedRepresentative_cast_top (N : ℕ) (q : EisensteinDenominator N)
    (u : (ZMod q.val)ˣ) (k : ℤ) :
    let g := (normalizedCuspRepresentative N (some (eisensteinRowOfFiber N ⟨q, u, k⟩))).val
    (g 0 0 : ZMod q.val) = (↑u⁻¹ : ZMod q.val) := by
  let p := eisensteinRowOfFiber N ⟨q, u, k⟩
  let g := (normalizedCuspRepresentative N (some p)).val
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = (1 : ℤ) :=
    (Matrix.det_fin_two g.val).symm.trans g.property
  obtain ⟨hc, hd⟩ := normalizedCuspRepresentative_bottom N p
  change g 1 0 = (q.val : ℤ) at hc
  change g 1 1 = eisensteinUnitRepresentative q.val u k at hd
  rw [hc, hd] at hdet
  have h : (g 0 0 : ZMod q.val) * (u : ZMod q.val) = 1 := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one,
      ZMod.natCast_self, mul_zero, sub_zero, cast_eisensteinUnitRepresentative] using
      congrArg (Int.cast : ℤ → ZMod q.val) hdet
  change (g 0 0 : ZMod q.val) = (↑u⁻¹ : ZMod q.val)
  simpa only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, one_mul] using
    congrArg (fun z : ZMod q.val => z * (↑u⁻¹ : ZMod q.val)) h

variable {s : ℍ → ℂ} {a b : ℝ} {N : ℕ}

theorem row_product (ht : Periodic s) (x : ℝ) {y : ℝ} (hy : 0 < y)
    (q : EisensteinDenominator N) (u : (ZMod q.val)ˣ) (k : ℤ) :
    ‖s (point x y)‖ * row N s (point x y) (some (eisensteinRowEquiv N ⟨q,u,k⟩)) =
      kernel s q.val u y (x + (shift q.val u + (k:ℝ))) := by
  let p := eisensteinRowOfFiber N ⟨q,u,k⟩
  let g := (normalizedCuspRepresentative N (some p)).val
  let z := point x y
  let X := x + (shift q.val u + (k:ℝ))
  let D := (q.val:ℝ)^2*(X^2+y^2)
  obtain ⟨hc,hd⟩ := normalizedCuspRepresentative_bottom N p
  change g 1 0 = (q.val:ℤ) at hc
  change g 1 1 = eisensteinUnitRepresentative q.val u k at hd
  have hq : 0 < (q.val:ℝ) := Nat.cast_pos.mpr q.property.1
  have hd' : 0 < D := by unfold D;positivity
  have hshift : (g 1 1:ℝ)/(g 1 0:ℝ) = shift q.val u + (k:ℝ) := by
    rw [hc,hd,eisensteinUnitRepresentative,shift]
    push_cast
    field_simp
  have ht₀ : (g 0 0:ZMod q.val) = (↑u⁻¹:ZMod q.val) := normalizedRepresentative_cast_top N q u k
  obtain ⟨l,hl⟩ := exists_eisensteinUnitRepresentative q.val u⁻¹ ht₀
  have htop : (g 0 0:ℝ)/q.val = shift q.val u⁻¹ + (l:ℝ) := by
    rw [←hl,eisensteinUnitRepresentative,shift]
    push_cast
    field_simp
  obtain ⟨hRe,hIm⟩ := sl_smul_cusp_coordinates g z (by rw [hc];exact_mod_cast q.property.1.ne')
  have hr : z.re = x := point_re _ hy
  have hi : z.im = y := point_im _ hy
  rw [hshift,hc,Int.cast_natCast,hr,hi,htop] at hRe
  rw [hshift,hc,Int.cast_natCast,hr,hi] at hIm
  have he : g • z = point ((shift q.val u⁻¹-X/D)+l) (y/D) := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change (g • z).re = (point _ _).re
      rw [point_re _ (div_pos hy hd'),hRe]
      unfold D X
      ring
    · change (g • z).im = (point _ _).im
      rw [point_im _ (div_pos hy hd'),hIm]
  change ‖s (point x y)‖ * ‖s (g • z)‖ =
    ‖s (point (X-shift q.val u) y)‖ * ‖s (point (shift q.val u⁻¹-X/D) (y/D))‖
  rw [he,ht.point_add _ (div_pos hy hd') l,
    show X-shift q.val u = x+k by unfold X;ring,ht.point_add x hy k]

def sectionTerm (s : ℍ → ℂ) (q : ℕ) (u : (ZMod q)ˣ) (y x : ℝ) :=
  ∑' k : ℤ, kernel s q u y (x + (shift q u + (k:ℝ)))

theorem orbit_identity (N : ℕ) [NeZero N] (ha : 0<a) (ht : Periodic s)
    (hb : Supported s a b) (x : ℝ) {y : ℝ} (hy : a ≤ y) :
    ‖s (point x y)‖ * orbit N s (point x y) =
      ‖s (point x y)‖^2 +
      ∑ q ∈ moduli N a, ∑ u : (ZMod q.val)ˣ, sectionTerm s q.val u y x := by
  let z := point x y
  let E := eisensteinRowEquiv N
  let G (p : Σ q : EisensteinDenominator N, (ZMod q.val)ˣ × ℤ) := row N s z (some (E p))
  obtain ⟨hR,he⟩ := orbit_rows N ha ht hb z
  have hi := hR.comp_injective (Option.some_injective _)
  have hg : Summable G := hi.comp_injective E.injective
  have h₀ : row N s z none = ‖s z‖ := by
    change ‖s ((1:SL(2,ℤ)) • z)‖ = _
    rw [one_smul]
  change ‖s z‖ * orbit N s z = ‖s z‖^2 + _
  rw [he,tsum_option_split _ hi,h₀,mul_add,sq,← E.tsum_eq (fun p => row N s z (some p))]
  congr 1
  change ‖s z‖ * (∑' p, G p) = _
  rw [hg.tsum_sigma,←tsum_mul_left]
  have hf (q : EisensteinDenominator N) :
      ‖s z‖ * (∑' p, G ⟨q,p⟩) = ∑ u : (ZMod q.val)ˣ, sectionTerm s q.val u y x := by
    rw [(hg.sigma_factor q).tsum_prod,tsum_fintype,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [←tsum_mul_left]
    exact tsum_congr fun k => row_product ht x (ha.trans_le hy) q u k
  simp_rw [hf]
  apply tsum_eq_sum
  intro q hq
  apply Finset.sum_eq_zero
  intro u _
  have hq' := lt_of_not_ge (mt (mem_moduli q).mpr hq)
  simp [sectionTerm,kernel_modulus ha hb u hy hq']

end
end Goldbach.Dyadic2k.HighModulus.R15Gram
end

/- Source module R15GramUnfold

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15Gram
open Filter Set MeasureTheory R13Mass
open BilateralLocal.Petersson (levelMeasure peterssonHighStrip peterssonHighStrip_overlap periodize)
open scoped UpperHalfPlane MatrixGroups Pointwise Classical ENNReal
noncomputable section

variable {s : ℍ → ℂ} {a b : ℝ}

theorem strip_meas : MeasurableSet cuspStrip :=
  UpperHalfPlane.continuous_re.measurable measurableSet_Ico

def slab (a b : ℝ) := box (Ico 0 1) (Icc a b)

theorem slab_meas (a b : ℝ) : MeasurableSet (slab a b) :=
  box_meas measurableSet_Ico measurableSet_Icc

theorem slab_finite (ha : 0<a) (b : ℝ) : volume (slab a b) < ∞ := by
  have hc : IsCompact (box (Icc 0 1) (Icc a b)) :=
    box_compact isCompact_Icc isCompact_Icc (fun _ hy => ha.trans_le hy.1)
  have hu : slab a b ⊆ box (Icc 0 1) (Icc a b) :=
    fun _ hz => ⟨Ico_subset_Icc_self hz.1,hz.2⟩
  exact (measure_mono hu).trans_lt hc.measure_lt_top

theorem strip_bounded (ha : 0<a) (hs : Continuous s) (hb : Supported s a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖cuspStrip.indicator s z‖ ≤ C := by
  have hc : IsCompact (box (Icc 0 1) (Icc a b)) :=
    box_compact isCompact_Icc isCompact_Icc (fun _ hy => ha.trans_le hy.1)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hs.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun z => ?_⟩
  by_cases hz : z ∈ cuspStrip
  · rw [indicator_of_mem hz]
    by_cases hy : z.im ∈ Icc a b
    · exact (hC z ⟨Ico_subset_Icc_self hz,hy⟩).trans (le_max_left _ _)
    · rw [hb z hy,norm_zero];exact le_max_right _ _
  · rw [indicator_of_notMem hz,norm_zero];exact le_max_right _ _

variable (N : ℕ) [NeZero N]

omit [NeZero N] in
theorem orbit_meas (hs : Continuous s) : Measurable (orbit N s) :=
  Measurable.tsum (fun g : Gamma0Perm N =>
    ((hs.measurable.indicator strip_meas).comp (continuous_const_smul g.val).measurable).norm)

theorem orbit_bounded (ha : 0<a) (hs : Continuous s) (hb : Supported s a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖orbit N s z‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := strip_bounded ha hs hb
  refine ⟨(2+4/((N:ℝ)*a))*C,by positivity,fun z => ?_⟩
  let J := {g : Gamma0Perm N | g • z ∈ peterssonHighStrip a}
  obtain ⟨hfin,hcard⟩ := peterssonHighStrip_overlap N ha z
  have hj : J.Finite := hfin
  let T := hj.toFinset
  have hz (g : Gamma0Perm N) (hg : g ∉ T) : ‖cuspStrip.indicator s (g • z)‖ = 0 :=
    by rw [hb.strip _ (fun h => hg (hj.mem_toFinset.mpr h)),norm_zero]
  have hc : (T.card:ℝ) ≤ 2 + 4 / ((N:ℝ)*a) := by
    rw [← Set.ncard_coe_finset,Set.Finite.coe_toFinset]
    exact hcard
  rw [orbit,tsum_eq_sum hz,Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
  refine (Finset.sum_le_sum (s:=T) (fun (g : Gamma0Perm N) _ => h (g • z))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hC

theorem orbit_integrable (ha : 0<a) (hs : Continuous s) (hb : Supported s a b) :
    Integrable (fun z => orbit N s z ^ 2) (levelMeasure N) := by
  let _ := r12_spec_level_finite N
  obtain ⟨C,_,h⟩ := orbit_bounded N ha hs hb
  refine Integrable.of_bound ((orbit_meas N hs).pow_const (2:ℕ)).aestronglyMeasurable (C^2) ?_
  filter_upwards with z
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h z) _

theorem slab_integrable (ha : 0<a) (hs : Continuous s) (hb : Supported s a b) :
    IntegrableOn (fun z => ‖s z‖ * orbit N s z) (slab a b) := by
  obtain ⟨C,_,hC⟩ := orbit_bounded N ha hs hb
  obtain ⟨D,_,hD⟩ := strip_bounded ha hs hb
  refine IntegrableOn.of_bound (slab_finite ha b)
    (hs.measurable.norm.mul (orbit_meas N hs)).aestronglyMeasurable (D*C) ?_
  filter_upwards [ae_restrict_mem (slab_meas a b)] with z hz
  have hz' : z ∈ cuspStrip := hz.1
  have hd := hD z
  rw [indicator_of_mem hz'] at hd
  rw [norm_mul,norm_norm]
  exact mul_le_mul hd (hC z) (norm_nonneg _) ((norm_nonneg _).trans hd)

theorem unfold_orbit (ha : 0<a) (hs : Continuous s) (hb : Supported s a b) :
    (∫ z, orbit N s z^2 ∂levelMeasure N) =
      ∫ z in slab a b, ‖s z‖ * orbit N s z := by
  let G := fun z => ‖cuspStrip.indicator s z‖ * orbit N s z
  have he : G = (slab a b).indicator (fun z => ‖s z‖ * orbit N s z) := by
    funext z
    by_cases hz : z ∈ cuspStrip
    · unfold G
      by_cases hy : z.im ∈ Icc a b
      · simp only [indicator_of_mem hz,indicator_of_mem (show z ∈ slab a b from ⟨hz,hy⟩)]
      · have hu : z ∉ slab a b := fun h => hy h.2
        simp [hz,hb z hy,hu]
    · have hu : z ∉ slab a b := fun h => hz h.1
      simp [G,hz,hu]
  have hi : Integrable G := he.symm ▸ (slab_integrable N ha hs hb).integrable_indicator (slab_meas a b)
  have hfin : (∑' g : Gamma0Perm N, ∫⁻ z, ‖G (g • z)‖ₑ ∂levelMeasure N) < ∞ := by
    erw [levelMeasure,←(gamma0_isFundamentalDomain N).lintegral_eq_tsum'' (fun z => ‖G z‖ₑ)]
    exact hi.hasFiniteIntegral
  have hm (g : Gamma0Perm N) : AEStronglyMeasurable (fun z => G (g • z)) (levelMeasure N) :=
    (hi.aestronglyMeasurable.comp_measurePreserving (measurePreserving_smul g volume)).restrict
  have hu : (∫ z, G z) = ∫ z in slab a b, ‖s z‖ * orbit N s z := by
    rw [he,integral_indicator (slab_meas _ _)]
  rw [←hu]
  unfold levelMeasure at hm hfin ⊢
  erw [(gamma0_isFundamentalDomain N).integral_eq_tsum'' G hi,←integral_tsum hm hfin.ne]
  apply integral_congr_ae
  filter_upwards with z
  simp only [G,orbit_invariant,tsum_mul_right,sq]
  rfl

end
end Goldbach.Dyadic2k.HighModulus.R15Gram
end

/- Source module R15GramWindow

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15Gram
open Filter Set MeasureTheory R13Mass
open scoped UpperHalfPlane MatrixGroups Pointwise Classical
noncomputable section

def window (q : ℕ) (a b w d y : ℝ) : Set ℝ :=
  {x : ℝ | let D := (q:ℝ)^2*(x^2+y^2)
           y/D ∈ Icc a b ∧ |x/D - w| ≤ d}

def rect (a b w d : ℝ) := box (Icc (w-d) (w+d)) (Icc a b)
def flag (a b w d : ℝ) := (rect a b w d).indicator (fun _ => (1:ℝ))

variable (q : ℕ) [NeZero q] {a b w d y : ℝ}

def inversion : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0:ℝ),(q:ℝ)⁻¹;(q:ℝ),0] (by
    have h : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    simp [Matrix.det_fin_two,h])

theorem inversion_value (x : ℝ) (hy : 0 < y) :
    let D := (q:ℝ)^2*(x^2+y^2)
    (inversion q • point x y).re = x/D ∧ (inversion q • point x y).im = y/D := by
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hD : |(inversion q).det.val| = 1 := by
    change |(!![(0:ℝ),(q:ℝ)⁻¹;(q:ℝ),0]).det| = 1
    simp [Matrix.det_fin_two,hq]
  have hn (z : ℍ) : UpperHalfPlane.num (inversion q) z = ((q:ℝ)⁻¹:ℝ) := by
    simp [UpperHalfPlane.num,inversion,Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hd (z : ℍ) : UpperHalfPlane.denom (inversion q) z = (q:ℂ)*z := by
    simp [UpperHalfPlane.denom,inversion,Matrix.GeneralLinearGroup.mkOfDetNeZero]
  rw [UpperHalfPlane.re_smul,UpperHalfPlane.im_smul_eq_div_normSq,hD,hn,hd]
  have hc : Complex.normSq ((q:ℂ)*(point x y:ℂ)) = (q:ℝ)^2*(x^2+y^2) := by
    rw [map_mul,←Complex.sq_norm,Complex.norm_natCast,Complex.normSq_apply]
    change (q:ℝ)^2*((point x y).re*(point x y).re+(point x y).im*(point x y).im) = _
    rw [point_re _ hy,point_im _ hy,sq x,sq y]
  rw [Complex.div_re,hc,one_mul,point_im _ hy,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    zero_div,add_zero,Complex.mul_re,Complex.natCast_im,zero_mul,sub_zero,Complex.natCast_re,
    inv_mul_cancel_left₀ hq]
  exact ⟨congrArg (fun z => z/((q:ℝ)^2*(x^2+y^2))) (point_re x hy),rfl⟩

theorem flag_eq (a b w d : ℝ) (hy : 0 < y) (x : ℝ) :
    flag a b w d (inversion q • point x y) =
      (window q a b w d y).indicator (fun _ => (1:ℝ)) x := by
  have he : inversion q • point x y ∈ rect a b w d ↔ x ∈ window q a b w d y := by
    simp only [rect,box,mem_ofPred_eq,window,(inversion_value q x hy).1,(inversion_value q x hy).2,
      mem_Icc,abs_le]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> constructor <;> constructor <;> linarith
  simp [flag,Set.indicator,he]

theorem flag_integrable (ha : 0<a) (b w d : ℝ) : Integrable (flag a b w d) := by
  have hc : IsCompact (rect a b w d) :=
    box_compact isCompact_Icc isCompact_Icc (fun y hy => ha.trans_le hy.1)
  exact (continuous_const.continuousOn.integrableOn_compact hc).integrable_indicator hc.measurableSet

theorem window_integrable (ha : 0<a) (b w d : ℝ) {y : ℝ} (hy : 0<y) :
    Integrable ((window q a b w d y).indicator (fun _ => (1:ℝ))) := by
  have hc : Continuous (fun x => inversion q • point x y) :=
    (continuous_iff_continuousAt.mpr (fun x => point_cont (X:=id) (Y:=fun _ => y)
      (p:=x) continuousAt_id continuousAt_const hy)).const_smul (inversion q)
  have hK : IsCompact (rect a b w d) :=
    box_compact isCompact_Icc isCompact_Icc (fun z hz => ha.trans_le hz.1)
  have hs : window q a b w d y = (fun x => inversion q • point x y) ⁻¹' rect a b w d := by
    ext x
    have hu := flag_eq q a b w d hy x
    simp only [flag,indicator] at hu
    simp only [mem_preimage]
    split_ifs at hu <;> simp_all only [not_false_eq_true,one_ne_zero,zero_ne_one,iff_self]
  have hw : IsClosed (window q a b w d y) := hs ▸ hK.isClosed.preimage hc
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (NeZero.pos q)
  have hb : window q a b w d y ⊆ Icc (-(1/a)) (1/a) := by
    intro x hx
    have he : a ≤ y / ((q:ℝ)^2*(x^2+y^2)) := hx.1.1
    have he' := (le_div_iff₀ (show 0 < (q:ℝ)^2*(x^2+y^2) by positivity)).mp he
    apply abs_le.mp
    rw [le_div_iff₀ ha]
    apply le_of_mul_le_mul_right _ hy
    calc
      |x| * a * y ≤ a*(x^2+y^2) := by
        rw [mul_comm |x| a,mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs x,sq_nonneg (|x|-y)]) ha.le
      _ ≤ a*((q:ℝ)^2*(x^2+y^2)) := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq)) ha.le
      _ ≤ _ := by rwa [one_mul]
  exact (continuous_const.continuousOn.integrableOn_compact
    (isCompact_Icc.of_isClosed_subset hw hb)).integrable_indicator hw.measurableSet

end
end Goldbach.Dyadic2k.HighModulus.R15Gram
end

/- Source module R15GramArea

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15Gram
open Filter Set MeasureTheory R13Mass
open scoped UpperHalfPlane MatrixGroups Pointwise Classical
noncomputable section
variable (q : ℕ) [NeZero q] {a b w d : ℝ}

theorem flag_mass (ha : 0<a) (hab : a≤b) (hd : 0≤d) (w : ℝ) :
    (∫ z, flag a b w d z) ≤ 2*d*b/a^2 := by
  let X := Icc (w-d) (w+d)
  let Y := Icc a b
  have hc : IsCompact (rect a b w d) :=
    box_compact isCompact_Icc isCompact_Icc (fun y hy => ha.trans_le hy.1)
  have h := integrate_box (X:=X) (Y:=Y) measurableSet_Icc measurableSet_Icc
    (fun y hy => ha.trans_le hy.1) (fun _ => (1:ℝ))
    (continuous_const.continuousOn.integrableOn_compact hc)
  rw [flag,integral_indicator hc.measurableSet]
  refine h.2.trans_le ?_
  have hu : volume.real X = 2*d := by
    rw [Measure.real,Real.volume_Icc,show w+d-(w-d) = 2*d by ring,
      ENNReal.toReal_ofReal (by positivity)]
  have hv : volume.real Y = b-a := by
    rw [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hi : IntegrableOn (fun _ : ℝ => 2*d/a^2) Y :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  refine (integral_mono_ae h.1 hi (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [setIntegral_const,smul_eq_mul,mul_one,hu]
    rw [←div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ ha.le hy.1 _))).trans ?_
  rw [setIntegral_const,smul_eq_mul,hv]
  exact (mul_le_mul_of_nonneg_right (sub_le_self b ha.le) (by positivity)).trans_eq (by ring)

theorem area_formula (ha : 0<a) (b w d : ℝ) :
    IntegrableOn (fun y : ℝ => (y^2)⁻¹ * ∫ x, (window q a b w d y).indicator
      (fun _ => (1:ℝ)) x) (Icc a b) ∧
    (∫ z in box univ (Icc a b), flag a b w d (inversion q • z)) =
      ∫ y in Icc a b, (y^2)⁻¹ * ∫ x, (window q a b w d y).indicator (fun _ => (1:ℝ)) x := by
  have hi : Integrable (fun z : ℍ => flag a b w d (inversion q • z)) :=
    ((measurePreserving_smul (inversion q) volume).integrable_comp_emb
      (measurableEmbedding_const_smul _)).mpr (flag_integrable ha b w d)
  have h := integrate_box MeasurableSet.univ (Y:=Icc a b) measurableSet_Icc
    (fun y hy => ha.trans_le hy.1) _ hi.integrableOn
  have he : (fun y : ℝ => (y^2)⁻¹ * ∫ x in (univ : Set ℝ), flag a b w d (inversion q • point x y))
      =ᵐ[volume.restrict (Icc a b)] fun y : ℝ => (y^2)⁻¹ * ∫ x,
      (window q a b w d y).indicator (fun _ => (1:ℝ)) x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    simp only [setIntegral_univ,flag_eq q a b w d (ha.trans_le hy.1)]
  exact ⟨h.1.congr he,h.2.trans (integral_congr_ae he)⟩

theorem area_integrable (ha : 0<a) (b w d : ℝ) :
    IntegrableOn (fun y : ℝ => (y^2)⁻¹ * ∫ x, (window q a b w d y).indicator
      (fun _ => (1:ℝ)) x) (Icc a b) := (area_formula q ha b w d).1

theorem area (ha : 0<a) (hab : a≤b) (hd : 0≤d) (w : ℝ) :
    (∫ y in Icc a b, (y^2)⁻¹ * ∫ x, (window q a b w d y).indicator (fun _ => (1:ℝ)) x)
      ≤ 2*d*b/a^2 := by
  have hi : Integrable (fun z : ℍ => flag a b w d (inversion q • z)) :=
    ((measurePreserving_smul (inversion q) volume).integrable_comp_emb
      (measurableEmbedding_const_smul _)).mpr (flag_integrable ha b w d)
  rw [←(area_formula q ha b w d).2]
  have hn (z : ℍ) : 0 ≤ flag a b w d (inversion q • z) :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  refine (setIntegral_le_integral hi (Eventually.of_forall hn)).trans ?_
  exact ((measurePreserving_smul (inversion q) volume).integral_comp
    (measurableEmbedding_const_smul _) (flag a b w d)).trans_le (flag_mass ha hab hd w)

end
end Goldbach.Dyadic2k.HighModulus.R15Gram
end

/- Source module R15Gram

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15Gram
open Filter Set MeasureTheory R13Mass
open BilateralLocal.Petersson (levelMeasure periodize)
open scoped UpperHalfPlane MatrixGroups Pointwise Classical
noncomputable section

variable {s : ℍ → ℂ} {a b : ℝ} (N : ℕ) [NeZero N]

theorem slice_identity (ha : 0<a) (hs : Continuous s) (ht : Periodic s)
    (hb : Supported s a b) {y : ℝ} (hy : a ≤ y) :
    (∫ x in Ico (0:ℝ) 1, ‖s (point x y)‖ * orbit N s (point x y)) =
    (∫ x in Ico (0:ℝ) 1, ‖s (point x y)‖^2) +
      ∑ q ∈ moduli N a, ∑ u : (ZMod q.val)ˣ, ∫ x, kernel s q.val u y x := by
  have hy' := ha.trans_le hy
  have hc : Continuous (fun x => ‖s (point x y)‖^2) := by
    have hp : Continuous (fun x => point x y) :=
      continuous_iff_continuousAt.mpr fun x =>
        point_cont (X:=id) (Y:=fun _ => y) (p:=x) continuousAt_id continuousAt_const hy'
    exact (hs.comp hp).norm.pow 2
  have hi (q : EisensteinDenominator N) (u : (ZMod q.val)ˣ) :=
    periodized_real _ (kernel_integrable ha hs hb u hy') (shift q.val u)
  have hu (q : EisensteinDenominator N) :
      IntegrableOn (fun x => ∑ u : (ZMod q.val)ˣ, sectionTerm s q.val u y x) (Ico (0:ℝ) 1) :=
    integrable_finsetSum _ fun u _ => (hi q u).1
  simp_rw [fun x => orbit_identity N ha ht hb x hy]
  rw [integral_add (hc.integrableOn_Icc.mono_set Ico_subset_Icc_self)
    (integrable_finsetSum _ (fun q _ => hu q)),integral_finsetSum _ (fun q _ => hu q)]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  unfold sectionTerm
  rw [integral_finsetSum _ (fun u _ => (hi q u).1)]
  exact Finset.sum_congr rfl (fun u _ => (hi q u).2)

theorem strip_diagonal (ha : 0<a) (hs : Continuous s) (hb : Supported s a b) :
    IntegrableOn (fun y : ℝ => (y^2)⁻¹ * ∫ x in Ico (0:ℝ) 1, ‖s (point x y)‖^2) (Icc a b) ∧
    (∫ z in cuspStrip, ‖s z‖^2) =
      ∫ y in Icc a b, (y^2)⁻¹ * ∫ x in Ico (0:ℝ) 1, ‖s (point x y)‖^2 := by
  have hc : IsCompact (box (Icc 0 1) (Icc a b)) :=
    box_compact isCompact_Icc isCompact_Icc (fun _ hy => ha.trans_le hy.1)
  have hi : IntegrableOn (fun z => ‖s z‖^2) (slab a b) :=
    ((hs.norm.pow 2).continuousOn.integrableOn_compact hc).mono_set
      (fun _ hz => ⟨Ico_subset_Icc_self hz.1,hz.2⟩)
  have h := integrate_box (X:=Ico 0 1) (Y:=Icc a b) measurableSet_Ico measurableSet_Icc
    (fun _ hy => ha.trans_le hy.1) _ hi
  refine ⟨h.1,Eq.trans ?_ h.2⟩
  erw [←integral_indicator strip_meas,←integral_indicator (slab_meas _ _)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ cuspStrip
  · by_cases hy : z.im ∈ Icc a b
    · simp only [indicator_of_mem hz,indicator_of_mem (show z ∈ slab a b from ⟨hz,hy⟩)]
    · have h' : z ∉ slab a b := fun h => hy h.2
      simp [hz,h',hb z hy]
  · have h' : z ∉ slab a b := fun h => hz h.1
    simp [hz,h']

theorem gram_eq (ha : 0<a) (hs : Continuous s) (ht : Periodic s)
    (hb : Supported s a b) :
    (∫ z, orbit N s z^2 ∂levelMeasure N) = (∫ z in cuspStrip, ‖s z‖^2) +
      ∑ q ∈ moduli N a, ∑ u : (ZMod q.val)ˣ,
        ∫ y in Icc a b, (y^2)⁻¹ * ∫ x, kernel s q.val u y x := by
  obtain ⟨hi,he⟩ := strip_diagonal ha hs hb
  have hg := integrate_box (X:=Ico 0 1) (Y:=Icc a b) measurableSet_Ico measurableSet_Icc
    (fun _ hy => ha.trans_le hy.1) _ (slab_integrable N ha hs hb)
  rw [unfold_orbit N ha hs hb,he]
  refine hg.2.trans ?_
  have hq (q : EisensteinDenominator N) :
      IntegrableOn (fun y : ℝ => ∑ u : (ZMod q.val)ˣ,
        (y^2)⁻¹ * ∫ x, kernel s q.val u y x) (Icc a b) :=
    integrable_finsetSum _ fun u _ => orbital_integrable ha hs hb u
  have hu (q : EisensteinDenominator N) :
      (∑ u : (ZMod q.val)ˣ, ∫ y in Icc a b, (y^2)⁻¹ * ∫ x, kernel s q.val u y x) =
      ∫ y in Icc a b, ∑ u : (ZMod q.val)ˣ, (y^2)⁻¹ * ∫ x, kernel s q.val u y x :=
    (integral_finsetSum _ (fun u _ => orbital_integrable ha hs hb u)).symm
  simp_rw [hu]
  rw [←integral_finsetSum _ (fun q _ => hq q),
    ←integral_add hi (integrable_finsetSum _ (fun q _ => hq q))]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  dsimp only
  rw [slice_identity N ha hs ht hb hy.1,mul_add]
  simp only [Finset.mul_sum]

theorem gram (ha : 0<a) (hs : Continuous s) (ht : Periodic s)
    (hb : Supported s a b) :
    (∫ z, ‖periodize N (cuspStrip.indicator s) z‖^2 ∂levelMeasure N) ≤
      (∫ z in cuspStrip, ‖s z‖^2) +
      ∑ q ∈ moduli N a, ∑ u : (ZMod q.val)ˣ,
        ∫ y in Icc a b, (y^2)⁻¹ * ∫ x, kernel s q.val u y x := by
  rw [←gram_eq N ha hs ht hb]
  exact integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _))
    (orbit_integrable N ha hs hb)
    (Eventually.of_forall fun z => pow_le_pow_left₀ (norm_nonneg _) (orbit_bound N ha hb z) 2)

end
end Goldbach.Dyadic2k.HighModulus.R15Gram
end

/- Source module R15GramMixed

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15Gram
open Filter Set MeasureTheory R13Mass
open scoped UpperHalfPlane MatrixGroups Pointwise Classical
noncomputable section

def mixedKernel (s t : ℍ → ℂ) (q : ℕ) (u : (ZMod q)ˣ) (y x : ℝ) : ℝ :=
  let D := (q:ℝ)^2 * (x^2+y^2)
  ‖s (point (x-shift q u) y)‖ * ‖t (point (shift q u⁻¹-x/D) (y/D))‖

def IsPeriodic (s : ℍ → ℂ) := ∀ (k : ℤ) (z : ℍ), s (ModularGroup.T^k • z) = s z

theorem IsPeriodic.periodic {s : ℍ → ℂ} (h : IsPeriodic s) : Periodic s :=
  fun k z => congrArg norm (h k z)

variable {s t : ℍ → ℂ} {a b : ℝ} {q : ℕ} [NeZero q]

def envelope (s t : ℍ → ℂ) (z : ℍ) := ((‖s z‖+‖t z‖:ℝ) : ℂ)

theorem envelope_cont (hs : Continuous s) (ht : Continuous t) : Continuous (envelope s t) :=
  Complex.continuous_ofReal.comp (hs.norm.add ht.norm)

theorem envelope_supported (hs : Supported s a b) (ht : Supported t a b) :
    Supported (envelope s t) a b := by
  intro z hz
  simp [envelope,hs z hz,ht z hz]

theorem mixed_nonneg (s t : ℍ → ℂ) (q : ℕ) (u : (ZMod q)ˣ) (y x : ℝ) :
    0 ≤ mixedKernel s t q u y x := mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem mixed_dom (s t : ℍ → ℂ) (q : ℕ) (u : (ZMod q)ˣ) (y x : ℝ) :
    mixedKernel s t q u y x ≤ kernel (envelope s t) q u y x := by
  have hu (z : ℍ) : ‖envelope s t z‖ = ‖s z‖ + ‖t z‖ :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (by positivity))
  simp only [mixedKernel,kernel,hu]
  gcongr <;> simp

omit [NeZero q] in
theorem mixed_meas (hs : Continuous s) (ht : Continuous t) (u : (ZMod q)ˣ) :
    Measurable (Function.uncurry (mixedKernel s t q u)) := by
  have hp {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun p => point (f p) (g p)) :=
    measurable_upperFromCoordinates.comp (hf.prodMk hg)
  let D (p : ℝ × ℝ) := (q:ℝ)^2*(p.2^2+p.1^2)
  have hd : Measurable D := by unfold D;fun_prop
  exact (hs.measurable.comp (hp (measurable_snd.sub measurable_const) measurable_fst)).norm.mul
    (ht.measurable.comp (hp (measurable_const.sub (measurable_snd.div hd))
      (measurable_fst.div hd))).norm

theorem mixed_integrable (ha : 0<a) (hs : Continuous s) (ht : Continuous t)
    (hb : Supported s a b) (hc : Supported t a b)
    (u : (ZMod q)ˣ) {y : ℝ} (hy : 0 < y) : Integrable (mixedKernel s t q u y) := by
  have hm := (mixed_meas hs ht u).comp ((measurable_const (a:=y)).prodMk measurable_id)
  apply (kernel_integrable ha (envelope_cont hs ht) (envelope_supported hb hc) u hy).mono'
    hm.aestronglyMeasurable
  filter_upwards with x
  change ‖mixedKernel s t q u y x‖ ≤ _
  rw [Real.norm_of_nonneg (mixed_nonneg _ _ _ _ _ _)]
  exact mixed_dom _ _ _ _ _ _

theorem mixed_orbital_integrable (ha : 0<a) (hs : Continuous s) (ht : Continuous t)
    (hb : Supported s a b) (hc : Supported t a b) (u : (ZMod q)ˣ) :
    IntegrableOn (fun y : ℝ => (y^2)⁻¹ * ∫ x, mixedKernel s t q u y x) (Icc a b) := by
  have hm := (mixed_meas hs ht u).stronglyMeasurable.integral_prod_right (ν:=volume)
  apply (orbital_integrable ha (envelope_cont hs ht) (envelope_supported hb hc) u).mono'
    (((measurable_id.pow_const (2:ℕ)).inv.mul hm.measurable).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  change ‖(y^2)⁻¹ * ∫ x, mixedKernel s t q u y x‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg y))
    (integral_nonneg (mixed_nonneg s t q u y)))]
  exact mul_le_mul_of_nonneg_left (integral_mono (mixed_integrable ha hs ht hb hc u (ha.trans_le hy.1))
    (kernel_integrable ha (envelope_cont hs ht) (envelope_supported hb hc) u (ha.trans_le hy.1))
    (mixed_dom s t q u y)) (by positivity)

end
end Goldbach.Dyadic2k.HighModulus.R15Gram
end

/- Source module R15SpecHigh

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

open Complex

def envK (t : ℝ) := Real.exp (-(Real.pi*t)/2) / Real.sqrt t

theorem envK_pos {t : ℝ} (ht : 1 ≤ t) : 0 < envK t := by
  have := zero_lt_one.trans_le ht
  unfold envK
  positivity

theorem gamma_upper {t : ℝ} (ht : 1 ≤ t) : ‖Gamma ((t : ℂ)*I)‖ ≤ 4 * envK t := by
  have ht' := zero_lt_one.trans_le ht
  have hp : 1 ≤ Real.pi*t := ht.trans (le_mul_of_one_le_left ht'.le (by linarith [Real.pi_gt_three]))
  have hs : 0 < Real.sinh (Real.pi*t) := Real.sinh_pos_iff.mpr (by positivity)
  have he : Real.exp (Real.pi*t) ≤ 4 * Real.sinh (Real.pi*t) := by
    rw [Real.sinh_eq]
    have hh : Real.exp (-(Real.pi*t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith [Real.add_one_le_exp (Real.pi*t)]
  have heq : Real.exp (-(Real.pi*t)/2)^2 = (Real.exp (Real.pi*t))⁻¹ := by
    rw [pow_two,← Real.exp_add,← Real.exp_neg]
    congr 1
    ring
  apply nonneg_le_nonneg_of_sq_le_sq (by have := envK_pos ht; positivity)
  rw [← pow_two,← pow_two,norm_Gamma_imaginary_sq ht',mul_pow,envK,div_pow,Real.sq_sqrt ht'.le,heq]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Real.exp_pos (Real.pi*t)).le]

theorem gamma_pair_upper {t a : ℝ} (ht : 1 ≤ t) (ha : 0 < a) :
    ‖kBesselGammaPair t a‖ ≤ 4 * envK t := by
  have hn : ‖Gamma (-((t:ℂ)*I))‖ = ‖Gamma ((t:ℂ)*I)‖ := by
    rw [show -((t:ℂ)*I) = conj ((t:ℂ)*I) by simp,Gamma_conj,Complex.norm_conj]
  rw [kBesselGammaPair,norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_mul,norm_mul,hn,Complex.norm_cpow_eq_rpow_re_of_pos ha,Complex.norm_cpow_eq_rpow_re_of_pos ha]
  simp [Complex.mul_re]
  linarith [gamma_upper ht]

theorem smooth_price {d U t : ℝ} (hd : 0 < d) (ht : 1 ≤ t)
    (hb : ∀ s ∈ Icc (-8:ℝ) 8, ‖eisensteinBesselK ((t:ℂ)*I) (d*Real.exp s)‖ ≤ 5 * envK t)
    (hl : envK t ≤ ‖ordinaryPoincareTransform t (ordinaryWindowProfile U d)‖) :
    envK t ≤ 2 * ‖ordinaryPoincareTransform t (profile U d)‖ := by
  let K s := eisensteinBesselK ((t:ℂ)*I) (d*Real.exp s)
  let G (w : ℝ → ℝ) s := (w s : ℂ) * spectralPhase U s * K s
  have hI (w : ℝ → ℝ) (hw : Continuous w) : IntervalIntegrable (G w) volume (-8) 8 := by
    have hk : Continuous K := continuous_iff_continuousAt.mpr fun s =>
      ContinuousAt.comp (f := fun s : ℝ => d*Real.exp s) (x:=s)
        (eisensteinBesselK_continuousAt_argument t (by positivity)) (by fun_prop)
    exact (((Complex.continuous_ofReal.comp hw).mul (continuous_spectralPhase U)).mul hk).intervalIntegrable _ _
  have hr : ordinaryPoincareTransform t (profile U d) = ∫ s in (-8:ℝ)..8, G hat s := by
    unfold ordinaryPoincareTransform
    rw [integral_log_height_change hd]
    simp_rw [profile_eq U hd]
    apply integral_eq_log_box
    intro s hs
    simp [hat_zero hs]
  have hh : ‖ordinaryPoincareTransform t (ordinaryWindowProfile U d) -
      ordinaryPoincareTransform t (profile U d)‖ ≤ envK t / 2 := by
    rw [hr,ordinaryPoincareTransform_window_eq_log U t hd,
      ← intervalIntegral.integral_sub (hI logHat continuous_logHat) (hI hat hat_smooth.continuous)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1/256*(5*envK t)) ?_).trans ?_
    · intro s hs
      rw [uIoc_of_le (by norm_num)] at hs
      have hs : s ∈ Icc (-8:ℝ) 8 := Ioc_subset_Icc_self hs
      dsimp only [G]
      rw [← sub_mul,← sub_mul,← Complex.ofReal_sub,norm_mul,norm_mul,norm_spectralPhase,mul_one,
        Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (hat_close hs).2.1)]
      exact mul_le_mul (hat_close hs).2.2 (hb s hs) (norm_nonneg _) (by positivity)
    · norm_num
      linarith [envK_pos ht]
  linarith [norm_sub_norm_le (ordinaryPoincareTransform t (ordinaryWindowProfile U d))
    (ordinaryPoincareTransform t (profile U d))]

theorem high_exists : ∃ d : ℝ, 0 < d ∧ d*Real.exp 8 ≤ 1 ∧
    ∀ U t : ℝ, 1 ≤ U → 1 ≤ |t| → abs (U - |t|) ≤ 1/64 →
    1 ≤ 8 * |t| * ‖transform (profile U d) (ordinaryK t)‖^2 := by
  obtain ⟨δ,hδ,h⟩ := exists_ordinaryWindowProfile_transform_lower
  obtain ⟨C,hC,hE⟩ := exists_kBesselSmallGammaPair_relative_error
  let M := min 1 (min δ C⁻¹)
  let d := M / Real.exp 8
  have hM : 0 < M := by unfold M; positivity
  have hd : 0 < d := by unfold d; positivity
  have hd' : d * Real.exp 8 = M := div_mul_cancel₀ _ (Real.exp_pos _).ne'
  have h₁ : M ≤ 1 := min_le_left _ _
  have h₂ : M ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : M ≤ C⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d,hd,hd'.le.trans h₁,?_⟩
  intro U t hu ht hUt
  have hb (s : ℝ) (hs : s ∈ Icc (-8:ℝ) 8) :
      ‖eisensteinBesselK (((|t|:ℝ):ℂ)*I) (d*Real.exp s)‖ ≤ 5 * envK |t| := by
    let a := d*Real.exp s/2
    have ha : 0 < a := by unfold a; positivity
    have ham : a ≤ M := by
      have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.2) hd.le
      unfold a
      linarith
    have hca := (mul_le_mul_of_nonneg_left (ham.trans h₃) hC.le).trans_eq (mul_inv_cancel₀ hC.ne')
    have he := hE |t| a (by simpa) ha (ham.trans h₁)
    rw [abs_abs,show 2*a = d*Real.exp s by unfold a;ring] at he
    have hε : ‖eisensteinBesselK (((|t|:ℝ):ℂ)*I) (d*Real.exp s) - kBesselGammaPair |t| a‖ ≤
        envK |t| := he.trans (mul_le_of_le_one_left (envK_pos ht).le hca)
    linarith [gamma_pair_upper ht ha,norm_sub_norm_le
      (eisensteinBesselK (((|t|:ℝ):ℂ)*I) (d*Real.exp s)) (kBesselGammaPair |t| a)]
  have hlow := smooth_price hd ht hb (h U |t| d hu ht hUt hd (by linarith))
  rw [ordinaryPoincareTransform_abs] at hlow
  have hi := inv_cosh_le_twice_t_gamma_envelope_sq (zero_lt_one.trans_le ht)
  have hcos : Real.cosh (Real.pi * |t|) = Real.cosh (Real.pi * t) := by
    rw [← abs_of_pos Real.pi_pos,← abs_mul,Real.cosh_abs,abs_of_pos Real.pi_pos]
  rw [hcos] at hi
  have hfinal := hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (envK_pos ht).le hlow 2)
    (by positivity))
  have hp := Real.cosh_pos (Real.pi*t)
  rw [transform_ordinary, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg
    (Real.sqrt_nonneg _), Real.sq_sqrt hp.le]
  have hr := mul_le_mul_of_nonneg_left hfinal hp.le
  rw [mul_inv_cancel₀ hp.ne'] at hr
  exact hr.trans_eq (by ring)

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R15SpecLow

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

def small := high_exists.choose
theorem small_pos : 0 < small := high_exists.choose_spec.1
theorem small_bound : small * Real.exp 8 ≤ 1 := high_exists.choose_spec.2.1

theorem hat_mass : 1 ≤ ∫ s in logBox, hat s := by
  have hi := logBox_integrable hat_smooth.continuous
  have hh : ∀ᵐ s ∂volume.restrict logBox, 0 ≤ hat s := ae_restrict_of_forall_mem measurableSet_Ioc
    (fun _ hs => (hat_close (Ioc_subset_Icc_self hs)).1)
  have hm : ∫ s in Ioc (-1:ℝ) 1, hat s ≤ ∫ s in logBox, hat s :=
    setIntegral_mono_set hi hh (Eventually.of_forall fun _ hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have h : (∫ _ in Ioc (-1:ℝ) 1, (1/2 : ℝ)) ≤ ∫ s in Ioc (-1:ℝ) 1, hat s := by
    refine integral_mono_ae (integrableOn_const (measure_Ioc_lt_top (μ:=volume)).ne)
      (hi.mono_set (fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hc := (hat_close (s:=s) ⟨by linarith [hs.1],by linarith [hs.2]⟩).2.2
    unfold logHat at hc
    nlinarith [hs.1,hs.2,le_max_right (0:ℝ) (1-s^2/64)]
  norm_num [Real.volume_real_Ioc] at h
  exact h.trans hm

theorem positive_transform {d L : ℝ} (hd : 0 < d) (hL : 0 ≤ L) {K : ℝ → ℝ}
    (hc : Continuous (fun s => K (d * Real.exp s)))
    (hb : ∀ s ∈ logBox, L ≤ K (d*Real.exp s)) :
    L ≤ ‖transform (profile 0 d) K‖ := by
  let g := fun s => hat s * K (d * Real.exp s)
  have hg : Continuous g := hat_smooth.continuous.mul hc
  have he : transform (profile 0 d) K = ((∫ s in logBox, g s : ℝ) : ℂ) := by
    rw [transform_profile 0 hd,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with s
    simp [g,spectralPhase]
  have h : (∫ s in logBox, hat s * L) ≤ ∫ s in logBox, g s :=
    integral_mono_ae (logBox_integrable (hat_smooth.continuous.mul continuous_const))
      (logBox_integrable hg) (ae_restrict_of_forall_mem measurableSet_Ioc
        (fun s hs => mul_le_mul_of_nonneg_left (hb s hs) (hat_close (Ioc_subset_Icc_self hs)).1))
  rw [integral_mul_const] at h
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  exact (le_mul_of_one_le_left hL hat_mass).trans (h.trans (le_abs_self _))

theorem ordinary_low {t : ℝ} (ht : |t| ≤ 1) :
    lowResponse ≤ ‖transform (profile 0 lowCenter) (ordinaryK t)‖ :=
  positive_transform lowCenter_pos lowResponse_pos.le (continuous_ordinaryK_log _ lowCenter_pos)
    (fun _ hs => low_kernel ht hs)

theorem exceptional_low {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1/3) :
    exceptionalMinimum ≤ ‖transform (profile 0 small) (exceptionalK σ)‖ := by
  have hsm := small_pos
  refine positive_transform hsm exceptionalMinimum_pos.le ?_ ?_
  · refine continuous_iff_continuousAt.mpr fun s => ?_
    have hsq : |σ| ≤ 1 := by rw [abs_of_nonneg hσ]; linarith
    have hp : 0 < small * Real.exp s := by positivity
    exact continuousAt_const.mul ((R13Mass.realOrderBesselKDerivative_hasDerivAt hsq 0 hp).continuousAt.comp
      (f:=fun x => small*Real.exp x) (by fun_prop))
  intro s hs
  have hx : 0 < small * Real.exp s := by positivity
  have hx' := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.2) hsm.le).trans small_bound
  have hcos : 1/2 ≤ Real.cos (Real.pi*σ) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith [mul_le_mul_of_nonneg_left hσ' Real.pi_pos.le])
  have hsqrt : 1/2 ≤ Real.sqrt (Real.cos (Real.pi*σ)) := by
    have h := Real.sq_sqrt (by linarith : 0 ≤ Real.cos (Real.pi*σ))
    nlinarith [Real.sqrt_nonneg (Real.cos (Real.pi*σ))]
  have hk := realOrderBesselK_lower_rpow hσ (by linarith) le_rfl hx hx'
  have hp := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx' (neg_nonpos.mpr hσ)
  have hc := (le_mul_of_one_le_right (by positivity) hp).trans hk
  rw [one_mul] at hc
  unfold exceptionalK exceptionalMinimum
  refine le_trans (le_of_eq ?_) (mul_le_mul hsqrt hc (by positivity) (Real.sqrt_nonneg _))
  ring

def probe (l : ℕ) := profile (testSpeed l) (if l < 64 then lowCenter else small)

theorem selected {T : ℕ} (hT : 1 ≤ T) {t : ℝ} (ht : |t| ≤ 4*T) :
    ∃ l ∈ Finset.range (256*T+1),
      1 ≤ (4*testLoss) * T * ‖transform (probe l) (ordinaryK t)‖^2 := by
  let l := ⌊64 * |t|⌋₊
  have h₁ : (l:ℝ) ≤ 64 * |t| := Nat.floor_le (by positivity)
  have h₂ : 64 * |t| < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hTr : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have hp := lowResponse_pos
  have hm : l ∈ Finset.range (256*T+1) := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    push_cast
    linarith
  refine ⟨l,hm,?_⟩
  have hloss : (8:ℝ) ≤ testLoss := le_add_of_nonneg_right (by positivity)
  unfold probe
  by_cases hl : l < 64
  · have hl' : (l:ℝ)+1 ≤ 64 := by exact_mod_cast show l+1 ≤ 64 by omega
    rw [testSpeed,ite_eq_left hl,ite_eq_left hl]
    have hc : 1/lowResponse^2 ≤ (4*testLoss) * T :=
      le_trans (show 1/lowResponse^2 ≤ 4*testLoss by unfold testLoss; linarith [show 0 ≤ 1/lowResponse^2 by positivity])
        (le_mul_of_one_le_right (by linarith) hTr)
    have hk := ordinary_low (t := t) (by linarith)
    exact (le_of_eq (one_div_mul_cancel (pow_ne_zero 2 hp.ne')).symm).trans
      (mul_le_mul hc (pow_le_pow_left₀ hp.le hk 2) (sq_nonneg _)
        (by have := testLoss_pos; positivity))
  rw [testSpeed,ite_eq_right hl,ite_eq_right hl]
  have hl' : (64:ℝ) ≤ l := by exact_mod_cast le_of_not_gt hl
  have hK := high_exists.choose_spec.2.2 ((l:ℝ)/64) t
    (by linarith) (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
  exact hK.trans (mul_le_mul_of_nonneg_right
    (le_trans (by linarith : 8*|t| ≤ 4*8*T)
      (mul_le_mul_of_nonneg_right (by linarith : 4*8 ≤ 4*testLoss) (by positivity))) (sq_nonneg _))

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R15GramPacket

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15Gram
open Filter Set MeasureTheory BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
open scoped UpperHalfPlane MatrixGroups Pointwise Classical
noncomputable section

def packet (ε : ℤ) (F : ℝ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ) (z : ℍ) :=
  ∑ n ∈ S, c n * cuspPoincareSeed (ε*n) (scaledPoincareProfile (2*Real.pi*n) F) z

variable {F : ℝ → ℂ} {a b : ℝ}

theorem packet_continuous (ε : ℤ) (hF : Continuous F) (S : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (packet ε F S c) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (seed_cont _ (scale_continuous _ hF))

theorem packet_periodic (ε : ℤ) (F : ℝ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ) :
    IsPeriodic (packet ε F S c) := by
  intro k z
  unfold packet
  apply Finset.sum_congr rfl
  intro n _
  apply congrArg (c n * ·)
  unfold cuspPoincareSeed
  rw [ModularGroup.im_T_zpow_smul, ModularGroup.re_T_zpow_smul]
  congr 2
  rw [AddCircle.coe_add]
  simp

def ScaledSupport (F : ℝ → ℂ) (S : Finset ℕ) (a b : ℝ) : Prop :=
  ∀ n ∈ S, ∀ y ∉ Icc a b, scaledPoincareProfile (2*Real.pi*n) F y = 0

theorem packet_supported (ε : ℤ) {S : Finset ℕ} (h : ScaledSupport F S a b) (c : ℕ → ℂ) :
    Supported (packet ε F S c) a b := by
  intro z hz
  apply Finset.sum_eq_zero
  intro n hn
  simp [cuspPoincareSeed,h n hn z.im hz]

theorem packet_eq (N : ℕ) [NeZero N] (ε : ℤ) {S : Finset ℕ} (ha : 0<a)
    (h : ScaledSupport F S a b) (c : ℕ → ℂ) (z : ℍ) :
    ∑ n ∈ S, c n * R15Spec.seed N ε F n z =
      periodize N (cuspStrip.indicator (packet ε F S c)) z := by
  let V n := cutSeed (ε*(n:ℕ)) (scaledPoincareProfile (2*Real.pi*n) F)
  have hi : (fun w => ∑ n ∈ S, c n * V n w) = cuspStrip.indicator (packet ε F S c) := by
    funext w
    by_cases hw : w ∈ cuspStrip <;> simp [V,cutSeed,packet,hw]
  rw [←hi,←periodize_packet N ha S (fun n hn => cutSeed_strip (ε*n) (h n hn)) c z]
  apply Finset.sum_congr rfl
  intro n hn
  rw [cutSeed_series N _ ha (h n hn)]
  rfl

theorem cost_eq (N : ℕ) [NeZero N] (ε : ℤ) {S : Finset ℕ} (ha : 0<a)
    (h : ScaledSupport F S a b) (c : ℕ → ℂ) :
    R15Spec.cost N ε F S c =
      ∫ z, ‖periodize N (cuspStrip.indicator (packet ε F S c)) z‖^2 ∂levelMeasure N := by
  unfold R15Spec.cost
  simp_rw [packet_eq N ε ha h c]

theorem cost_gram (N : ℕ) [NeZero N] (ε : ℤ) {S : Finset ℕ} (ha : 0<a)
    (hF : Continuous F) (h : ScaledSupport F S a b) (c : ℕ → ℂ) :
    R15Spec.cost N ε F S c ≤
      (∫ z in cuspStrip, ‖packet ε F S c z‖^2) +
      ∑ q ∈ moduli N a, ∑ u : (ZMod q.val)ˣ,
        ∫ y in Icc a b, (y^2)⁻¹ * ∫ x, kernel (packet ε F S c) q.val u y x := by
  rw [cost_eq N ε ha h c]
  exact gram N ha (packet_continuous ε hF S c) (packet_periodic ε F S c).periodic
    (packet_supported ε h c)

end
end Goldbach.Dyadic2k.HighModulus.R15Gram
end

/- Source module R15GramFamily

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15Gram
open Filter Set MeasureTheory R13Mass
open BilateralLocal.Petersson (levelMeasure periodize)
open scoped UpperHalfPlane MatrixGroups Pointwise Classical
noncomputable section

variable {ι : Type*} (T : Finset ι) (s : ι → ℍ → ℂ)
    {a b : ℝ} {q : ℕ} [NeZero q]

theorem sum_continuous (hs : ∀ i∈T, Continuous (s i)) :
    Continuous (fun z => ∑ i∈T,s i z) := continuous_finsetSum _ hs

theorem sum_supported (hb : ∀ i∈T, Supported (s i) a b) :
    Supported (fun z => ∑ i∈T,s i z) a b :=
  fun z hz => Finset.sum_eq_zero fun i hi => hb i hi z hz

theorem sum_periodic (ht : ∀ i∈T, IsPeriodic (s i)) :
    IsPeriodic (fun z => ∑ i∈T,s i z) :=
  fun k z => Finset.sum_congr rfl fun i hi => ht i hi k z

omit [NeZero q] in
theorem kernel_sum (u : (ZMod q)ˣ) (y x : ℝ) :
    kernel (fun z => ∑ i∈T,s i z) q u y x ≤
      ∑ i∈T, ∑ j∈T, mixedKernel (s i) (s j) q u y x := by
  have h (z w : ℍ) : ‖∑ i∈T, s i z‖ * ‖∑ j∈T, s j w‖ ≤
      ∑ i∈T, ∑ j∈T, ‖s i z‖ * ‖s j w‖ := by
    rw [←Finset.sum_mul_sum]
    exact mul_le_mul (norm_sum_le _ _) (norm_sum_le _ _) (norm_nonneg _)
      (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  exact h _ _

private theorem integral_two {μ : Measure ℝ} {f : ℝ → ℝ} (g : ι → ι → ℝ → ℝ)
    (hf : Integrable f μ) (hg : ∀ i∈T, ∀ j∈T, Integrable (g i j) μ)
    (h : ∀ᵐ x ∂μ, f x ≤ ∑ i∈T, ∑ j∈T, g i j x) :
    (∫ x, f x ∂μ) ≤ ∑ i∈T, ∑ j∈T, ∫ x, g i j x ∂μ := by
  have hi (i : ι) (h : i∈T) := integrable_finsetSum T (hg i h)
  refine (integral_mono_ae hf (integrable_finsetSum T hi) h).trans_eq ?_
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i h => integral_finsetSum _ (hg i h)

theorem kernel_sum_x (ha : 0<a) (hs : ∀ i∈T, Continuous (s i))
    (hb : ∀ i∈T, Supported (s i) a b) (u : (ZMod q)ˣ) {y : ℝ} (hy : 0<y) :
    (∫ x, kernel (fun z => ∑ i∈T,s i z) q u y x) ≤
      ∑ i∈T, ∑ j∈T, ∫ x, mixedKernel (s i) (s j) q u y x :=
  integral_two T (fun i j => mixedKernel (s i) (s j) q u y)
    (kernel_integrable ha (sum_continuous T s hs) (sum_supported T s hb) u hy)
    (fun i hi j hj => mixed_integrable ha (hs i hi) (hs j hj) (hb i hi) (hb j hj) u hy)
    (Eventually.of_forall (kernel_sum T s u y))

theorem kernel_sum_y (ha : 0<a) (hs : ∀ i∈T, Continuous (s i))
    (hb : ∀ i∈T, Supported (s i) a b) (u : (ZMod q)ˣ) :
    (∫ y in Icc a b, (y^2)⁻¹ * ∫ x, kernel (fun z => ∑ i∈T,s i z) q u y x) ≤
      ∑ i∈T, ∑ j∈T, ∫ y in Icc a b, (y^2)⁻¹ * ∫ x, mixedKernel (s i) (s j) q u y x := by
  refine integral_two T (fun i j y => (y^2)⁻¹ * ∫ x, mixedKernel (s i) (s j) q u y x)
    (orbital_integrable ha (sum_continuous T s hs) (sum_supported T s hb) u)
    (fun i hi j hj => mixed_orbital_integrable ha (hs i hi) (hs j hj) (hb i hi) (hb j hj) u) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  simpa only [Finset.mul_sum] using mul_le_mul_of_nonneg_left
    (kernel_sum_x T s ha hs hb u (ha.trans_le hy.1)) (inv_nonneg.mpr (sq_nonneg y))

theorem orbit_family (N : ℕ) [NeZero N] (ha : 0<a) (hs : ∀ i∈T, Continuous (s i))
    (ht : ∀ i∈T, IsPeriodic (s i)) (hb : ∀ i∈T, Supported (s i) a b) :
    (∫ z, orbit N (fun z => ∑ i∈T,s i z) z^2 ∂levelMeasure N) ≤
    (∫ z in cuspStrip, ‖∑ i∈T,s i z‖^2) +
      ∑ i∈T,∑ j∈T,∑ q∈moduli N a, ∑ u : (ZMod q.val)ˣ,
        ∫ y in Icc a b, (y^2)⁻¹ * ∫ x, mixedKernel (s i) (s j) q.val u y x := by
  rw [gram_eq N ha (sum_continuous T s hs) (sum_periodic T s ht).periodic (sum_supported T s hb)]
  apply add_le_add_right
  let A (q : EisensteinDenominator N) (u : (ZMod q.val)ˣ) (i j : ι) :=
    ∫ y in Icc a b, (y^2)⁻¹ * ∫ x, mixedKernel (s i) (s j) q.val u y x
  calc
    _ ≤ ∑ q∈moduli N a,∑ u : (ZMod q.val)ˣ,∑ i∈T,∑ j∈T,A q u i j :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ => kernel_sum_y T s ha hs hb u
    _ = ∑ q∈moduli N a,∑ i∈T,∑ j∈T,∑ u : (ZMod q.val)ˣ,A q u i j := by
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem gram_family (N : ℕ) [NeZero N] (ha : 0<a) (hs : ∀ i∈T, Continuous (s i))
    (ht : ∀ i∈T, IsPeriodic (s i)) (hb : ∀ i∈T, Supported (s i) a b) :
    (∫ z, ‖periodize N (cuspStrip.indicator (fun z => ∑ i∈T,s i z)) z‖^2 ∂levelMeasure N) ≤
    (∫ z in cuspStrip, ‖∑ i∈T,s i z‖^2) +
      ∑ i∈T,∑ j∈T,∑ q∈moduli N a, ∑ u : (ZMod q.val)ˣ,
        ∫ y in Icc a b, (y^2)⁻¹ * ∫ x, mixedKernel (s i) (s j) q.val u y x := by
  refine le_trans ?_ (orbit_family T s N ha hs ht hb)
  exact integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _))
    (orbit_integrable N ha (sum_continuous T s hs) (sum_supported T s hb))
    (Eventually.of_forall fun z => pow_le_pow_left₀ (norm_nonneg _)
      (orbit_bound N ha (sum_supported T s hb) z) 2)

end
end Goldbach.Dyadic2k.HighModulus.R15Gram
end

/- Source module R15GramProfile

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15Gram
open Filter Set MeasureTheory BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
open scoped UpperHalfPlane MatrixGroups Pointwise Classical
noncomputable section

variable {F : ℝ → ℂ} {d J a b : ℝ} {S : Finset ℕ} {ε : ℤ}

theorem profile_scaled (T : ℝ) (hd : 0<d) (h : freqBox S J) :
    ScaledSupport (R15Spec.profile T d) S (lowHeight d J) (highHeight d J) := by
  intro n hn y hy
  have hJ : 0 < J := by linarith [h.1]
  have hn' := h.2 n hn
  have hm : 0 < 2*Real.pi*n := mul_pos (by positivity) (hJ.trans hn'.1)
  apply scale_support hm (R15Spec.profile_support T hd) y
  intro hp
  apply hy
  constructor
  · refine le_trans ?_ hp.1
    apply div_le_div_of_nonneg_left (by positivity) hm
    nlinarith [mul_le_mul_of_nonneg_right hn'.2 Real.pi_pos.le]
  · refine le_trans hp.2 ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr
    exact hn'.1.le

theorem profile_bound (T d x : ℝ) : ‖R15Spec.profile T d x‖ ≤ 1 := by
  have h (u : ℝ) : |R15Spec.hat u| ≤ 1 := by
    by_cases hu : u ∈ Icc (-8:ℝ) 8
    · obtain ⟨hp,hm,_⟩ := R15Spec.hat_close hu
      rw [abs_of_nonneg hp]
      apply hm.trans
      exact max_le zero_le_one (by nlinarith [sq_nonneg u])
    · simp [R15Spec.hat_zero hu]
  unfold R15Spec.profile
  split
  · rw [norm_mul,norm_spectralPhase,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact h _
  · simp

theorem packet_point (ε : ℤ) (F : ℝ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ) (x : ℝ)
    {y : ℝ} (hy : 0<y) :
    packet ε F S c (point x y) =
      ∑ n∈S, c n * ((Real.sqrt y : ℂ) * F (2*Real.pi*n*y)) * cuspPhase (ε*n) x := by
  apply Finset.sum_congr rfl
  intro n _
  simp only [cuspPoincareSeed,scaledPoincareProfile,point_re _ hy,point_im _ hy]
  simp [mul_assoc,cuspPhase]

theorem packet_horizontal (hε : ε ≠ 0) (hF : ∀ x, ‖F x‖ ≤ 1)
    (S : Finset ℕ) (c : ℕ → ℂ) {y : ℝ} (hy : 0<y) :
    (y^2)⁻¹ * (∫ x in Ico (0:ℝ) 1, ‖packet ε F S c (point x y)‖^2) ≤
      coeffSq S c * y⁻¹ := by
  let m := fun n : ℕ => ε*n
  have hm : Function.Injective m := fun _ _ h => by exact_mod_cast mul_left_cancel₀ hε h
  let b := fun n : ℕ => c n * ((Real.sqrt y : ℂ) * F (2*Real.pi*n*y))
  simp_rw [fun x => packet_point ε F S c x hy]
  rw [wave_parseval S b m hm,coeffSq,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n _
  have hb := hF (2*Real.pi*n*y)
  unfold b
  rw [norm_mul,norm_mul,mul_pow,mul_pow,Complex.norm_real,Real.norm_of_nonneg
    (Real.sqrt_nonneg _),Real.sq_sqrt hy.le]
  calc
    _ ≤ (y^2)⁻¹ * (‖c n‖^2 * (y * 1^2)) := by gcongr
    _ = _ := by field_simp

theorem packet_diagonal (hε : ε ≠ 0) (ha : 0<a) (hab : a≤b) (hF : Continuous F)
    (h : ScaledSupport F S a b) (hB : ∀ x, ‖F x‖ ≤ 1) (c : ℕ → ℂ) :
    (∫ z in cuspStrip, ‖packet ε F S c z‖^2) ≤ Real.log (b/a) * coeffSq S c := by
  obtain ⟨hi,he⟩ := strip_diagonal ha (packet_continuous ε hF S c) (packet_supported ε h c)
  have hc : ContinuousOn (fun y => coeffSq S c * y⁻¹) (Icc a b) :=
    continuousOn_const.mul (continuousOn_id.inv₀ (fun _ hy => (ha.trans_le hy.1).ne'))
  have hstep := integral_mono_ae hi (hc.integrableOn_compact isCompact_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc
      (fun _ hy => packet_horizontal hε hB S c (ha.trans_le hy.1)))
  refine he.trans_le (hstep.trans_eq ?_)
  rw [integral_const_mul,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le hab,integral_inv_of_pos ha (ha.trans_le hab),mul_comm]

theorem heights (hd : 0<d) (hJ : 0<J) : 0<lowHeight d J ∧ lowHeight d J ≤ highHeight d J ∧
    Real.log (highHeight d J / lowHeight d J) ≤ 17 := by
  have hp : 0 < lowHeight d J := by unfold lowHeight;positivity
  have he : highHeight d J / lowHeight d J = 2*Real.exp 16 := by
    unfold highHeight lowHeight
    rw [show (16:ℝ)=8-(-8) by norm_num,Real.exp_sub]
    field_simp
    <;> ring
  refine ⟨hp,?_,?_⟩
  · rw [←one_le_div hp,he]
    linarith [Real.add_one_le_exp 16]
  · rw [he,Real.log_mul (by norm_num) (by positivity),Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem profile_diagonal (hε : ε ≠ 0) (T : ℝ) (hd : 0<d)
    (h : freqBox S J) (c : ℕ → ℂ) :
    (∫ z in cuspStrip, ‖packet ε (R15Spec.profile T d) S c z‖^2) ≤ 17 * coeffSq S c := by
  obtain ⟨ha,hab,hlog⟩ := heights hd (show 0<J by linarith [h.1])
  exact (packet_diagonal hε ha hab (R15Spec.profile_smooth T hd).continuous (profile_scaled T hd h)
    (profile_bound T d) c).trans (mul_le_mul_of_nonneg_right hlog (coeffSq_nonneg S c))

end
end Goldbach.Dyadic2k.HighModulus.R15Gram
end

/- Source module R15Peak

-/
section
open Set MeasureTheory
namespace Goldbach.Dyadic2k.HighModulus.R15
noncomputable section

 
 
theorem return_identity {q x y : ℝ} (hq : q ≠ 0) (hy : 0 < y) :
    (q*x) * (q*(x / (q^2*(x^2+y^2)))) +
    (q*y) * (q*(y / (q^2*(x^2+y^2)))) = 1 := by
  have h : 0 < x^2+y^2 := by positivity
  field_simp

theorem return_bounds {X T Y W K : ℝ} (hK : 0 < K) (hY : 0 < Y) (hW : 0 < W)
    (h₁ : X*T+Y*W=1) (h₂ : X*W=T*Y) (h₃ : Y ≤ K^2*W) (h₄ : W ≤ K^2*Y) :
    |X| ≤ K ∧ |T| ≤ K ∧ Y ≤ K ∧ W ≤ K := by
  have a : (X^2+Y^2)*W=Y := by linear_combination Y*h₁ + X*h₂
  have b : (T^2+W^2)*Y=W := by linear_combination W*h₁ - T*h₂
  have ha : X^2+Y^2 ≤ K^2 := (mul_le_mul_iff_left₀ hW).mp (a.le.trans h₃)
  have hb : T^2+W^2 ≤ K^2 := (mul_le_mul_iff_left₀ hY).mp (b.le.trans h₄)
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg Y]) hK.le,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg W]) hK.le,by nlinarith [sq_nonneg X],
    by nlinarith [sq_nonneg T]⟩

 
 
theorem near_product {r s X T Y W A K d : ℝ}
    (ha : 0 ≤ A) (hk : 1 ≤ K) (hd : 0 ≤ d) (hd' : d ≤ K*A)
    (hx : |X| ≤ K) (ht : |T| ≤ K) (hy : 0 ≤ Y) (hw : 0 ≤ W)
    (h : X*T+Y*W=1) (hb : A*Y ≤ d) (hb' : W ≤ K)
    (hr : |r-A*X| ≤ d) (hs : |s-A*T| ≤ d) :
    |r| ≤ 2*K*A ∧ |s| ≤ 2*K*A ∧ |r*s-A^2| ≤ 4*K*A*d := by
  have hr' : |r| ≤ 2*K*A := by
    have h' := mul_le_mul_of_nonneg_left hx ha
    rw [← abs_of_nonneg ha,← abs_mul,abs_of_nonneg ha] at h'
    linarith [abs_sub_abs_le_abs_sub r (A*X),abs_of_nonneg ha]
  have hs' : |s| ≤ 2*K*A := by
    have h' := mul_le_mul_of_nonneg_left ht ha
    rw [← abs_of_nonneg ha,← abs_mul,abs_of_nonneg ha] at h'
    linarith [abs_sub_abs_le_abs_sub s (A*T),abs_of_nonneg ha]
  refine ⟨hr',hs',?_⟩
  have ht' : |A*T| ≤ A*K := by rw [abs_mul,abs_of_nonneg ha];gcongr
  have e : r*s-A^2 = r*(s-A*T)+(r-A*X)*(A*T) - (A*Y)*(A*W) := by
    linear_combination A^2*h
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  simp only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hy,abs_of_nonneg hw]
  calc
    _ ≤ (2*K*A)*d+d*(A*K)+d*(A*K) := by gcongr
    _ = _ := by ring

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R4SpecHyperbola

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

 
 
theorem ablRectangle_shifted_product_card_le
    (S : Finset (ℤ × ℤ)) {A a b : ℤ} (hA : A ≠ 0)
    (hS : ∀ p ∈ S, (p.1 + a) * (p.2 + b) = A) :
    S.card ≤ 2 * A.natAbs.divisors.card := by
  let key (p : ℤ × ℤ) : Bool × ℕ := (decide (p.1 + a < 0), (p.1 + a).natAbs)
  let T := (univ : Finset Bool) ×ˢ A.natAbs.divisors
  have hMap (p : ℤ × ℤ) (hp : p ∈ S) : key p ∈ T := by
    apply mem_product.mpr
    refine ⟨mem_univ _, Nat.mem_divisors.mpr ⟨?_, Int.natAbs_ne_zero.mpr hA⟩⟩
    rw [← hS p hp, Int.natAbs_mul]
    exact dvd_mul_right _ _
  have hInj : Set.InjOn key (↑S : Set (ℤ × ℤ)) := by
    intro p hp q hq he
    have hs := congrArg Prod.fst he
    change decide (p.1 + a < 0) = decide (q.1 + a < 0) at hs
    have hr := congrArg Prod.snd he
    change (p.1 + a).natAbs = (q.1 + a).natAbs at hr
    have hNZ : p.1 + a ≠ 0 := fun hz => hA (by simp only [← hS p hp, hz, zero_mul])
    have hx : p.1 + a = q.1 + a := by
      rcases Int.natAbs_eq_natAbs_iff.mp hr with h | h
      · exact h
      · by_cases hNeg : p.1 + a < 0
        · have hq₀ : 0 ≤ q.1 + a := by omega
          simp only [decide_eq_true_eq.mpr hNeg, decide_eq_false_iff_not.mpr (not_lt.mpr hq₀),
            Bool.true_eq_false] at hs
        · have hp₀ : 0 < p.1 + a := lt_of_le_of_ne (not_lt.mp hNeg) hNZ.symm
          have hq₀ : q.1 + a < 0 := by omega
          simp only [decide_eq_false_iff_not.mpr hNeg, decide_eq_true_eq.mpr hq₀,
            Bool.false_eq_true] at hs
    have hy : p.2 + b = q.2 + b :=
      mul_left_cancel₀ hNZ ((hS p hp).trans (by rw [hx]; exact (hS q hq).symm))
    exact Prod.ext (add_right_cancel hx) (add_right_cancel hy)
  simpa only [T, card_product, card_univ, Fintype.card_bool] using card_le_card_of_injOn key hMap hInj

 
 
theorem hyperbola_card (S : Finset (ℤ × ℤ)) {M N A : ℤ} {D : ℕ}
    (hM : 0 < M) (hN : 0 ≤ N) (hA : ∀ p ∈ S, p.1*p.2 ≠ 0)
    (hmod : ∀ p ∈ S, p.1 * p.2 ≡ A [ZMOD M])
    (hosc : ∀ p ∈ S, ∀ q ∈ S, |p.1*p.2 - q.1*q.2| ≤ N)
    (htau : ∀ p ∈ S, (p.1*p.2).natAbs.divisors.card ≤ D) :
    S.card ≤ ((N/M).toNat+1)*(2*D) := by
  rcases S.eq_empty_or_nonempty with he | hs
  · simp [he]
  obtain ⟨r,hr,hmin⟩ := exists_min_image S (fun p => p.1*p.2) hs
  let key := fun p : ℤ × ℤ => (p.1*p.2 - r.1*r.2) / M
  let I := Icc (0:ℤ) (N/M)
  have hkey : ∀ p ∈ S, key p ∈ I := by
    intro p hp
    refine mem_Icc.mpr ⟨Int.ediv_nonneg (sub_nonneg.mpr (hmin p hp)) hM.le, ?_⟩
    exact Int.ediv_le_ediv hM ((le_abs_self _).trans (hosc p hp r hr))
  have hf (j : ℤ) : (S.filter (fun p => key p = j)).card ≤ 2*D := by
    let T := S.filter (fun p => key p = j)
    have he (p : ℤ × ℤ) (hp : p ∈ T) : p.1*p.2 + 0 = r.1*r.2 + M*j := by
      obtain ⟨hp,hj⟩ := mem_filter.mp hp
      have hd := Int.modEq_iff_dvd.mp ((hmod r hr).trans (hmod p hp).symm)
      unfold key at hj
      rw [← hj,Int.mul_ediv_cancel' hd]
      ring
    rcases T.eq_empty_or_nonempty with ht | ⟨p,hp⟩
    · change T.card ≤ _
      simp [ht]
    have hn : r.1*r.2 + M*j ≠ 0 := by
      rw [← he p hp,add_zero]
      exact hA p (mem_filter.mp hp).1
    have h := ablRectangle_shifted_product_card_le (a := 0) (b := 0) T hn
      (fun q hq => by simpa using he q hq)
    rw [← he p hp,add_zero] at h
    exact h.trans (Nat.mul_le_mul_left _ (htau p (mem_filter.mp hp).1))
  rw [card_eq_sum_card_fiberwise hkey]
  refine (sum_le_sum (s := I) (fun j _ => hf j)).trans_eq ?_
  have hq := Int.ediv_nonneg hN hM.le
  rw [sum_const,smul_eq_mul,show I.card = (N/M).toNat+1 by unfold I;rw [Int.card_Icc];omega]

theorem product_oscillation {J T x y x' y' : ℤ}
    (hx : |x| ≤ J) (hy : |y'| ≤ J) (hu : |x-x'| ≤ T) (hv : |y-y'| ≤ T) :
    |x*y - x'*y'| ≤ 2*J*T := by
  rw [show x*y-x'*y' = x*(y-y')+y'*(x-x') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,show 2*J*T = J*T+J*T by ring]
  exact add_le_add (mul_le_mul hx hv (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hy hu (abs_nonneg _) ((abs_nonneg _).trans hx))

 
 
theorem double_hyperbola_card (S : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    {M N A B J K T : ℤ} {D : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hA : ∀ p ∈ S, p.1.1*p.1.2 ≠ 0) (hB : ∀ p ∈ S, p.2.1*p.2.2 ≠ 0) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hmod : ∀ p ∈ S, p.1.1*p.1.2 ≡ A [ZMOD M] ∧ p.2.1*p.2.2 ≡ B [ZMOD N])
    (hbox : ∀ p ∈ S, |p.1.1| ≤ J ∧ |p.1.2| ≤ J ∧ |p.2.1| ≤ K ∧ |p.2.2| ≤ K)
    (htan : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → |p.2.1-q.2.1| ≤ T ∧ |p.2.2-q.2.2| ≤ T)
    (htau : ∀ p ∈ S, (p.1.1*p.1.2).natAbs.divisors.card ≤ D ∧
      (p.2.1*p.2.2).natAbs.divisors.card ≤ D) :
    S.card ≤ (((2*J*(2*J)/M).toNat+1)*(2*D)) * (((2*K*T/N).toNat+1)*(2*D)) := by
  have hu := hyperbola_card (S.image Prod.fst) (D := D) (A := A) hM (by positivity : 0 ≤ 2*J*(2*J))
    (by intro p hp; obtain ⟨q,hq,rfl⟩ := mem_image.mp hp; exact hA q hq)
    (by rintro p hp; obtain ⟨q,hq,rfl⟩ := mem_image.mp hp; exact (hmod q hq).1)
    (by
      intro x hx y hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
      obtain ⟨h₁,h₂,_⟩ := hbox p hp
      obtain ⟨h₃,h₄,_⟩ := hbox q hq
      exact product_oscillation h₁ h₄
        ((abs_sub _ _).trans (by linarith)) ((abs_sub _ _).trans (by linarith)))
    (by intro p hp; obtain ⟨q,hq,rfl⟩ := mem_image.mp hp; exact (htau q hq).1)
  have hv (p : ℤ × ℤ) :
      (S.filter (fun q => q.1 = p)).card ≤ ((2*K*T/N).toNat+1)*(2*D) := by
    let F := S.filter (fun q => q.1 = p)
    have hi : Set.InjOn Prod.snd (↑F : Set ((ℤ × ℤ) × (ℤ × ℤ))) := by
      intro x hx y hy he
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
    rw [← card_image_of_injOn hi]
    apply hyperbola_card _ hN (by positivity) (A := B)
    · intro x hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      exact hB q (mem_filter.mp hq).1
    · intro x hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      exact (hmod q (mem_filter.mp hq).1).2
    · intro x hx y hy
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
      obtain ⟨hq,hqp⟩ := mem_filter.mp hq
      obtain ⟨hr,hrp⟩ := mem_filter.mp hr
      obtain ⟨h₁,h₂⟩ := htan q hq r hr (hqp.trans hrp.symm)
      exact product_oscillation (hbox q hq).2.2.1 (hbox r hr).2.2.2 h₁ h₂
    · intro x hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      exact (htau q (mem_filter.mp hq).1).2
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := S.image Prod.fst) (fun p hp => mem_image_of_mem _ hp)]
  refine (sum_le_sum (fun p _ => hv p)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hu

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

