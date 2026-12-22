import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.Separate
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.DualAmplitude

/- ProfileTailWord -/
section

/-! A differentiation-stable algebra on the positive half-line.
In the oscillatory Schwartz factor both the argument and the phase
can be large. Differentiation preserves their pairing. -/
open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap Topology
noncomputable section
namespace BB.Profile.Tail

variable {ι : Type}

def Small (v : ι → ℝ) : Prop := ∃ C : ℝ, ∀ i, |v i| ≤ C

theorem Small.mul {v u : ι → ℝ} (hv : Small v) (hu : Small u) :
    Small (fun i => v i * u i) := by
  obtain ⟨C,hC⟩ := hv
  obtain ⟨D,hD⟩ := hu
  refine ⟨C*D,fun i => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC i) (hD i) (abs_nonneg _) ((abs_nonneg _).trans (hC i))

theorem Small.neg {v : ι → ℝ} (hv : Small v) : Small (fun i => -v i) := by
  obtain ⟨C,hC⟩ := hv
  exact ⟨C, fun i => by rw [abs_neg]; exact hC i⟩

inductive Word (R : ι → ℝ) : (ι → ℝ → ℂ) → Prop where
  | const (c : ℂ) : Word R (fun _ _ => c)
  | coeff (v : ι → ℝ) (hv : Small v) : Word R (fun i _ => (v i:ℂ))
  | recip : Word R (fun _ x => (x:ℂ)⁻¹)
  | basic (w : 𝓢(ℝ,ℂ)) : Word R (fun _ x => w x)
  | shifted (g : 𝓢(ℝ,ℂ)) (a b : ι → ℝ) (ha : Small a) :
      Word R (fun i x => g (a i / x - b i))
  | chirp (a b u : ι → ℝ) (ha : Small a) (hu : Small (fun i => u i / R i)) :
      Word R (fun i x => crossCuspExp (u i * (a i / x - b i)))
  | twist (g : 𝓢(ℝ,ℂ)) (m k : ι → ℝ) (hk : Small k) :
      Word R (fun i x => g (m i / x) * crossCuspExp (k i * (m i / x)))
  | add {f g} (hf : Word R f) (hg : Word R g) : Word R (fun i x => f i x + g i x)
  | mul {f g} (hf : Word R f) (hg : Word R g) : Word R (fun i x => f i x * g i x)
  | conj {f} (hf : Word R f) : Word R (fun i x => star (f i x))

variable {R : ι → ℝ} {f : ι → ℝ → ℂ}

private theorem wave_one (x : ℝ) : ‖crossCuspExp x‖ = 1 := by
  simp [crossCuspExp, Complex.norm_exp]

theorem Word.bdd (hf : Word R f) :
    ∃ C : ℝ, ∀ i, ∀ x ∈ Set.Icc (1/2:ℝ) 8, ‖f i x‖ ≤ C := by
  induction hf with
  | const c => exact ⟨‖c‖, fun _ _ _ => le_rfl⟩
  | coeff v hv =>
    obtain ⟨C,hC⟩ := hv
    exact ⟨C, fun i _ _ => by simpa using hC i⟩
  | recip =>
    refine ⟨2, fun _ x hx => ?_⟩
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hx.1] : 0 < x)]
    exact (inv_le_comm₀ (by linarith [hx.1]) (by norm_num)).mpr (by linarith [hx.1])
  | basic w => exact ⟨_, fun _ x _ => w.norm_le_seminorm ℝ x⟩
  | shifted g a b ha => exact ⟨_, fun _ _ _ => g.norm_le_seminorm ℝ _⟩
  | chirp a b u ha hu => exact ⟨1, fun _ _ _ => (wave_one _).le⟩
  | twist g m k hk =>
    refine ⟨SchwartzMap.seminorm ℝ 0 0 g, fun i x _ => ?_⟩
    rw [norm_mul,wave_one,mul_one]
    exact g.norm_le_seminorm ℝ _
  | add hf hg ih ig =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := ig
    exact ⟨C+D,fun i x hx => (norm_add_le _ _).trans (add_le_add (hC i x hx) (hD i x hx))⟩
  | mul hf hg ih ig =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := ig
    refine ⟨C*D, fun i x hx => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hC i x hx) (hD i x hx) (norm_nonneg _)
      ((norm_nonneg _).trans (hC i x hx))
  | conj hf ih =>
    obtain ⟨C,hC⟩ := ih
    exact ⟨C, fun i x hx => by rw [norm_star]; exact hC i x hx⟩

private def timesX := SchwartzMap.smulLeftCLM ℂ (id : ℝ → ℝ)

private lemma timesX_apply (g : 𝓢(ℝ,ℂ)) (x : ℝ) : timesX g x = (x:ℂ) * g x := by
  rw [timesX,SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id, Complex.real_smul]
  rfl

private def df := SchwartzMap.derivCLM ℝ ℂ

private lemma has_df (g : 𝓢(ℝ,ℂ)) (x : ℝ) : HasDerivAt (fun t => g t) (df g x) x := by
  rw [df,SchwartzMap.derivCLM_apply]
  exact (g.differentiable x).hasDerivAt

private def twopi : ℂ := 2 * (Real.pi:ℂ) * Complex.I

private lemma phase_d {a : ℝ → ℝ} {v x : ℝ} (h : HasDerivAt a v x) :
    HasDerivAt (fun t => crossCuspExp (a t)) (crossCuspExp (a x) * (twopi * (v:ℂ))) x :=
  (h.ofReal_comp.const_mul twopi).cexp

private lemma scale_d (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => a/t) (-a/x^2) x := by
  convert (hasDerivAt_const x a).div (hasDerivAt_id' x) hx using 1
  ring

theorem Word.step (hf : Word R f) (hr : ∀ i, 1 ≤ R i) :
    ∃ g, Word R g ∧ ∀ i, ∀ x : ℝ, x ≠ 0 → HasDerivAt (f i) ((R i:ℂ)*g i x) x := by
  have hb : Small (fun i => (R i)⁻¹) := by
    refine ⟨1,fun i => ?_⟩
    rw [abs_inv,abs_of_pos (zero_lt_one.trans_le (hr i))]
    exact inv_le_one_of_one_le₀ (hr i)
  have hR (i : ι) : (R i:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le (hr i)).ne'
  induction hf with
  | const c =>
    exact ⟨_,.const 0, fun i x _ => by simpa using hasDerivAt_const x c⟩
  | coeff v hv =>
    exact ⟨_,.const 0, fun i x _ => by simpa using hasDerivAt_const x (v i:ℂ)⟩
  | recip =>
    refine ⟨_, (Word.coeff _ hb.neg).mul (.mul .recip .recip), ?_⟩
    intro i x hx
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx
    convert ((hasDerivAt_id' x).ofReal_comp.inv hx') using 1
    push_cast
    field_simp [hR i]
  | basic w =>
    refine ⟨_, (Word.coeff _ hb).mul (.basic (df w)), ?_⟩
    intro i x hx
    rw [Complex.ofReal_inv,← mul_assoc, mul_inv_cancel₀ (hR i), one_mul]
    exact has_df w x
  | shifted g a b ha =>
    refine ⟨_, (Word.coeff _ (ha.neg.mul hb)).mul
      (.mul (.mul .recip .recip) (.shifted (df g) a b ha)), ?_⟩
    intro i x hx
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx
    convert (has_df g _).scomp x ((scale_d (a i) hx).sub_const (b i)) using 1 <;> try rfl
    rw [Complex.real_smul]
    push_cast
    field_simp [hR i]
  | chirp a b u ha hu =>
    refine ⟨_, (Word.coeff _ (ha.neg.mul hu)).mul
      (.mul (.mul .recip .recip) (.mul (.const twopi) (.chirp a b u ha hu))), ?_⟩
    intro i x hx
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx
    convert phase_d (((scale_d (a i) hx).sub_const (b i)).const_mul (u i)) using 1
    push_cast
    field_simp [hR i]
  | twist g m k hk =>
    refine ⟨_, (Word.coeff _ hb.neg).mul (.mul .recip
      (.add (.twist (timesX (df g)) m k hk)
        (.mul (.mul (.const twopi) (Word.coeff _ hk)) (.twist (timesX g) m k hk)))), ?_⟩
    intro i x hx
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx
    have hm := scale_d (m i) hx
    convert ((has_df g _).scomp x hm).mul (phase_d (hm.const_mul (k i))) using 1 <;> try rfl
    dsimp only [Function.comp_apply]
    rw [Complex.real_smul,timesX_apply,timesX_apply]
    push_cast
    field_simp [hR i]
    ring
  | add hf hg ih ig =>
    obtain ⟨_,hf',hd⟩ := ih
    obtain ⟨_,hg',he⟩ := ig
    exact ⟨_,hf'.add hg',fun i x hx => by rw [mul_add]; exact (hd i x hx).add (he i x hx)⟩
  | mul hf hg ih ig =>
    obtain ⟨_,hf',hd⟩ := ih
    obtain ⟨_,hg',he⟩ := ig
    refine ⟨_,(hf'.mul hg).add (hf.mul hg'), fun i x hx => ?_⟩
    convert (hd i x hx).mul (he i x hx) using 1
    ring
  | conj hf ih =>
    obtain ⟨_,hf',hd⟩ := ih
    refine ⟨_,hf'.conj, fun i x hx => ?_⟩
    simpa using (hd i x hx).star

theorem Word.iter_bound (hf : Word R f) (hr : ∀ i, 1 ≤ R i) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ x ∈ Set.Icc (1/2:ℝ) 8,
      ‖iteratedDeriv n (f i) x‖ ≤ C * (R i)^n := by
  have aux (k : ℕ) : ∃ g, Word R g ∧ ∀ i, ∀ x : ℝ, x ≠ 0 →
      iteratedDeriv k (f i) x = (R i:ℂ)^k * g i x := by
    induction k with
    | zero => exact ⟨f,hf,fun _ _ _ => by simp⟩
    | succ k ih =>
      obtain ⟨g,hg,he⟩ := ih
      obtain ⟨g',hg',hg'₀⟩ := hg.step hr
      refine ⟨g',hg',fun i x hx => ?_⟩
      have eq : iteratedDeriv k (f i) =ᶠ[𝓝 x] fun t => (R i:ℂ)^k * g i t := by
        filter_upwards [eventually_ne_nhds hx] with t ht using he i t ht
      rw [iteratedDeriv_succ,eq.deriv_eq,((hg'₀ i x hx).const_mul ((R i:ℂ)^k)).deriv,
        pow_succ,mul_assoc]
  obtain ⟨g,hg,he⟩ := aux n
  obtain ⟨D,hD⟩ := hg.bdd
  refine ⟨1+|D|,by positivity,fun i x hx => ?_⟩
  have hp := zero_lt_one.trans_le (hr i)
  rw [he i x (by linarith [hx.1]),norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,mul_comm]
  exact mul_le_mul_of_nonneg_right ((hD i x hx).trans (by linarith [le_abs_self D]))
    (by positivity)

end BB.Profile.Tail
end

end

/- ProfileTail -/
section

/-! Uniform decay in the second frequency. The Schwartz factor at
μ/ζ absorbs the full cost of differentiating its accompanying phase. -/
open MeasureTheory Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap ContDiff FourierTransform
noncomputable section
namespace BB.Profile
open BB.Second Tail

private structure Datum where
  U : ℝ
  V : ℝ
  p : ℝ
  z : ℝ
  η : ℝ
  ξ : ℝ
  μ : ℝ
  ν : ℝ
  hp : p ∈ Set.Icc (1/2:ℝ) 2
  hz : |z| ≤ 10^7
  hl : 1/10^8 ≤ |η|
  hu : |η| ≤ 10^11
  hn : |ν| ≤ 2

private def R (d : Datum) := 1+|d.U|+|d.V|

private theorem R_one (d : Datum) : 1 ≤ R d := by
  unfold R
  linarith [abs_nonneg d.U,abs_nonneg d.V]

private def integrand (w g : 𝓢(ℝ,ℂ)) (d : Datum) : ℝ → ℂ :=
  amplitude w g (Separate.test d.U) (Separate.test d.V) d.p d.z d.η d.ξ d.μ d.ν

private theorem amp_word (w g : 𝓢(ℝ,ℂ)) : Word R (integrand w g) := by
  have hU : Small (fun d => d.U/R d) := by
    refine ⟨1,fun d => ?_⟩
    have hr := zero_lt_one.trans_le (R_one d)
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
    unfold R
    linarith [abs_nonneg d.V]
  have hV : Small (fun d => d.V/R d) := by
    refine ⟨1,fun d => ?_⟩
    have hr := zero_lt_one.trans_le (R_one d)
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
    unfold R
    linarith [abs_nonneg d.U]
  have he : Small Datum.η := ⟨10^11, Datum.hu⟩
  have hp : Small Datum.p := ⟨2,fun d => abs_le.mpr ⟨by linarith [d.hp.1], d.hp.2⟩⟩
  have hi : Small (fun d : Datum => (d.η)⁻¹) := by
    refine ⟨10^8,fun d => ?_⟩
    rw [abs_inv,inv_le_comm₀ (by linarith [d.hl]) (by positivity)]
    simpa only [one_div] using d.hl
  have hk := ((show Small Datum.z from ⟨10^7,Datum.hz⟩).mul
    (show Small Datum.ν from ⟨2,Datum.hn⟩)).mul hi
  have hw : Word R _ := Word.basic w
  have hg : Word R _ := Word.twist g Datum.μ _ hk
  have h₁ : Word R _ := (Word.shifted Separate.ψ _ Datum.ξ (hp.mul he)).mul
    (Word.chirp _ Datum.ξ Datum.U (hp.mul he) hU)
  have h₂ : Word R _ := (Word.shifted Separate.ψ _ (fun _ => 0) he).mul
    (Word.chirp _ (fun _ => 0) Datum.V he hV)
  convert (((hw.mul hg).mul h₁).mul h₂.conj).mul .recip using 1
  funext d x
  simp only [integrand,amplitude,Separate.test_apply,sub_zero]
  rw [show d.z * d.μ * d.ν / (x * d.η) =
    d.z * d.ν * d.η⁻¹ * (d.μ/x) by simp only [div_eq_mul_inv, mul_inv]; ring]
  ring

private theorem fourier_decay {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hs : Function.support f ⊆ Set.Icc (1/2:ℝ) 8)
    {D : ℝ} {n : ℕ} (hd : ∀ x ∈ Set.Icc (1/2:ℝ) 8, ‖iteratedDeriv n f x‖ ≤ D)
    (t : ℝ) : (2*Real.pi*|t|)^n * ‖𝓕 f t‖ ≤ (15/2) * D := by
  have supp (k : ℕ) : Function.support (iteratedDeriv k f) ⊆ Set.Icc (1/2:ℝ) 8 := by
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact support_deriv_subset.trans (closure_minimal ih isClosed_Icc)
  have hi (k : ℕ) : Integrable (iteratedDeriv k f) :=
    (hf.continuous_iteratedDeriv k (by simp)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (supp k))
  calc
    _ = ‖𝓕 (iteratedDeriv n f) t‖ := by
      rw [Real.fourier_iteratedDeriv hf (fun k _ => hi k) (by simp),norm_smul,norm_pow]
      simp [abs_of_nonneg Real.pi_nonneg]
    _ ≤ ∫ x : ℝ, ‖iteratedDeriv n f x‖ := Real.norm_fourier_le_integral_norm _ _
    _ ≤ _ := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (1/2:ℝ) 8)
        (fun x hx => by rw [Function.notMem_support.mp (mt (@supp n x) hx), norm_zero])]
      refine (setIntegral_mono_on (hi n).norm.integrableOn
        (integrableOn_const (hs := by simp [Real.volume_Icc])) measurableSet_Icc hd).trans_eq ?_
      rw [setIntegral_const,smul_eq_mul]
      simp only [Measure.real,Real.volume_Icc]
      norm_num

theorem profile_tail (w g : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) 8)
    (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ U V p z η ξ κ μ ν : ℝ, p ∈ Set.Icc (1/2:ℝ) 2 → |z| ≤ 10^7 →
      1/10^8 ≤ |η| → |η| ≤ 10^11 → |ν| ≤ 2 → κ ≠ 0 →
      ‖profile w g (Separate.test U) (Separate.test V) p z η ξ κ μ ν‖ ≤
        C * (1 + |U| + |V|)^n / |κ|^n := by
  obtain ⟨D,hD,hb⟩ := (amp_word w g).iter_bound R_one n
  refine ⟨((10:ℝ)^11 / (2 * Real.pi))^n * (15/2 * D), by positivity, ?_⟩
  intro U V p z η ξ κ μ ν hp hz hl hu hn hk
  let d : Datum := ⟨U,V,p,z,η,ξ,μ,ν,hp,hz,hl,hu,hn⟩
  have hf := amplitude_smooth w g (Separate.test U) (Separate.test V) hw p z η ξ μ ν
  have hs := amplitude_support w g (Separate.test U) (Separate.test V) hw p z η ξ μ ν
  have h := fourier_decay hf hs (hb d) (κ/|η|)
  rw [amplitude_fourier] at h
  have he : 0 < |η| := by linarith
  have ht : |κ| ≤ (10:ℝ)^11 / (2 * Real.pi) * (2 * Real.pi * |κ / (|η|)|) := by
    rw [abs_div,abs_abs,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    rw [← mul_div_assoc,le_div_iff₀ he,mul_comm]
    gcongr
  rw [le_div_iff₀ (by positivity),mul_comm]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht n) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by
        change _ * (_ * (D * (1 + |U| + |V|)^n)) = _
        ring)

end BB.Profile
end

end
