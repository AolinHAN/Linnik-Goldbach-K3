import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MixDefs
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileBlock
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SelAbel
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileArray
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MCutWeight
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileArrayDefs
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SelSlow

/- MixGeom -/
section

/-! Convert a single signed modulus sum to the spectral normalization.
The support of w makes the upper cutoff automatic. -/

open Finset BB.Second BB.Spectrum BB.Profile
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped FourierTransform
noncomputable section
namespace BB.First

def MixKloId : Prop :=
  ∀ {d s y : ℕ}, 0 < d → 0 < s → 0 < y →
    ∀ {τ : ℤ}, |τ| = 1 → ∀ (ε : ℤ) (m n : ℕ),
    (if (s*y).Coprime d then
       mixKlo d (s*y) (τ*m) (ε*n) / ((s*y:ℕ):ℂ) else 0) =
      (Real.sqrt d : ℂ) * geomTerm d s y (τ*ε) (fun _ => 1) m n

def mixTest (K : ℕ) (τ : ℤ) (M N : ℝ) (a : ℕ → ℂ) (m n : ℕ) (x : ℝ) :=
  a n * mixWeight (logRatio 1 m n M N) (((τ*m:ℤ):ℝ)/K) x

variable {C K d s L m n : ℕ} {τ ε : ℤ} {M N : ℝ}

private lemma mix_term (hkl : MixKloId) (hC : 0 < C) (hK : 0 < K)
    (hd : 0 < d) (hs : 0 < s) (hL : 0 < L) (hm : 0 < m) (hn : 0 < n)
    (hM : 0 < M) (hN : 0 < N) (hτ : |τ| = 1) (ε : ℤ)
    (a : ℕ → ℂ) {y : ℕ} (hy : 0 < y) :
    (Real.sqrt d:ℂ) * geomTerm d s y (τ*ε)
      (logTest (scaleD d s L M N ((C:ℝ)/s)) (mixTest K τ M N a m n)) m (L*n) =
      a n * (if (s*y).Coprime d then
        Wc C K (s*y) (τ*m) * mixKlo d (s*y) (τ*m) (ε*((L*n:ℕ):ℤ)) else 0) := by
  have hY : 0 < (C:ℝ)/s := by positivity
  have ht := ratio_exp hd hs hL hm hn hM hN hY hy 1
  rw [Int.cast_one,one_mul,div_div_eq_mul_div, mul_comm (y:ℝ), ← Nat.cast_mul] at ht
  rw [geomTerm_split,logTest,
    ite_eq_left (show 0 < argument d s y m (L*n) by unfold argument; positivity)]
  dsimp only [mixTest, mixWeight]
  rw [ht, mul_left_comm (Real.sqrt d:ℂ), ← hkl hd hs hy hτ]
  have hh : (((τ*m:ℤ):ℝ)/K)/(((s*y:ℕ):ℝ)/C) =
      ((τ*m:ℤ):ℝ)*C/(K*((s*y:ℕ):ℝ)) := by field_simp
  rw [hh]
  unfold Wc
  split <;> ring

lemma mix_geom (hkl : MixKloId) (hC : 0 < C) (hK : 0 < K)
    (hd : 0 < d) (hs : 0 < s) (hL : 0 < L) (hm : 0 < m) (hn : 0 < n)
    (hM : 0 < M) (hN : 0 < N) (hτ : |τ| = 1) (t σ : ℤ)
    (a : ℕ → ℂ) :
    a n * mixLine C K d s (τ*m) ((L:ℤ)*t*σ*n) =
      (Real.sqrt d:ℂ) * geom d s (τ*(t*σ))
        (logTest (scaleD d s L M N ((C:ℝ)/s)) (mixTest K τ M N a m n)) m (L*n) := by
  let Φ := logTest (scaleD d s L M N ((C:ℝ)/s)) (mixTest K τ M N a m n)
  have hx {y : ℕ} (hy : 0 < y) := mix_term hkl hC hK hd hs hL hm hn hM hN hτ (t*σ) a hy
  have he (y : ℕ) (hy : y ∉ Icc 1 (8*C)) :
      geomTerm d s y (τ*(t*σ)) Φ m (L*n) = 0 := by
    rcases y.eq_zero_or_pos with rfl | hy'
    · simp [geomTerm]
    have hys : 8*C < s*y :=
      (lt_of_not_ge fun h => hy (mem_Icc.mpr ⟨hy',h⟩)).trans_le (Nat.le_mul_of_pos_left _ hs)
    have hw : w (((s*y:ℕ):ℝ)/C) = 0 := by
      by_contra hh
      apply hys.not_ge
      exact_mod_cast (div_le_iff₀ (by positivity : 0 < (C:ℝ))).mp (w_support hh).2
    have hd' : (Real.sqrt d : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (show 0 < (d:ℝ) by positivity)).ne'
    exact (mul_eq_zero.mp (show (Real.sqrt d:ℂ) * geomTerm d s y (τ*(t*σ)) Φ m (L*n) = 0
      from (hx hy').trans (by simp only [Wc,hw,zero_mul,zero_div,ite_self,mul_zero]))).resolve_left hd'
  rw [geom,tsum_eq_sum he,mul_sum,mixLine,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [hx (mem_Icc.mp hy).1,show (L:ℤ)*t*σ*n = t*σ*((L*n:ℕ):ℤ) by push_cast; ring]

end BB.First

end

end

/- MixArray -/
section

/-! Weighted arrays on the two nonzero frequency axes. -/

open Finset BB.Second BB.Spectrum BB.Profile
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped FourierTransform ContDiff
noncomputable section
namespace BB.First

def MixRegular (R : ℝ) : Prop :=
  ∀ x μ : ℝ, 1/100 ≤ |x| → |x| ≤ 100 → Regular (mixWeight x μ) R

variable {C K H F Y d s L m n : ℕ} {t τ σ : ℤ} {M N δ R Z : ℝ} {S T : Finset ℕ}

lemma mix_coeff_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (F K Y d : ℕ) (v B : ℝ) (σ : ℤ) (n : ℕ), 0 < K → K ≤ d → d ≤ 2*K → 0 < n →
    ‖mixCoeff F K Y d v B σ n‖ ≤ C * (n.divisors.card:ℝ) := by
  obtain ⟨A,hA,h⟩ := test_decay 0
  refine ⟨A,hA,?_⟩
  intro F K Y d v B σ n hK h₁ h₂ hn
  let I := ((Icc 1 F) ×ˢ (Icc 1 Y)).filter (fun z => z.1*z.2 = n)
  have hc := fiber_card hn I (fun _ hx => (mem_filter.mp hx).2)
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  unfold mixCoeff
  refine (norm_sum_le ..).trans ?_
  refine le_trans (b:=∑ _ ∈ I, A) (sum_le_sum ?_) ?_
  · intro z _
    simpa only [mixHat,pow_zero,mul_one] using h v ((d:ℝ)/K)
      ((one_le_div hk).mpr (by exact_mod_cast h₁))
      ((div_le_iff₀ hk).mpr (by exact_mod_cast h₂)) (((σ*z.2:ℤ):ℝ)/B)
  · rw [sum_const,nsmul_eq_mul,mul_comm]
    gcongr

private lemma mix_regular (h : MixRegular R) (hS : freqBox S M) (hT : freqBox T N)
    {a : ℕ → ℂ} (ha : ∀ n ∈ T, ‖a n‖ ≤ Z) (hZ : 0 ≤ Z)
    (K : ℕ) (τ : ℤ) (hm : m ∈ S) (hn : n ∈ T) :
    Regular (mixTest K τ M N a m n) (Z*R) := by
  obtain ⟨hl,hu⟩ := ratio_bounds (by norm_num : |(1:ℤ)| = 1) hS hT hm hn
  have hx := h _ (((τ*m:ℤ):ℝ)/K) hl hu
  unfold mixTest
  refine ⟨contDiff_const.mul hx.smooth,?_,mul_nonneg hZ hx.nn,?_⟩
  · intro x he
    apply hx.supp
    exact fun h => he (by dsimp only; rw [show mixWeight _ _ x = 0 from h,mul_zero])
  · intro x k hk
    rw [iteratedDeriv_const_mul_field, norm_mul]
    exact mul_le_mul (ha n hn) (hx.bound _ _ hk) (norm_nonneg _) hZ

private lemma mix_card (hS : freqBox S M) : coeffSq S (fun _ => 1) ≤ 2*M := by
  have hM : 0 < M := by linarith [hS.1]
  have hs : S ⊆ Icc 1 ⌊2*M⌋₊ := by
    intro m hm
    exact mem_Icc.mpr ⟨by exact_mod_cast hM.trans (hS.2 m hm).1,
      Nat.le_floor (hS.2 m hm).2⟩
  have hc := card_le_card hs
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at hc
  simpa [coeffSq] using (Nat.cast_le (α:=ℝ)).mpr hc |>.trans (Nat.floor_le (by positivity))

def mixD (L C d : ℕ) (M N : ℝ) := 4*Real.pi*Real.sqrt (M*L*N)/(C*Real.sqrt d)

lemma mix_array (hkl : MixKloId) (hreg : MixRegular R) (hR : 0 ≤ R)
    (hsp : ArrayAt H δ) (hC : 0 < C) (hK : 0 < K)
    (hd : Odd d) (hs : Odd s) (hds : d.Coprime s)
    (hL : 0 < L) (hLH : L ≤ H) (hp : ((d*s:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ))
    (hc : L.Coprime (d*s)) (ht : |t| = 1) (hτ : |τ| = 1) (hσ : |σ| = 1)
    (hD : (H:ℝ)^(-(9:ℝ)) ≤ mixD L C d M N)
    (hD' : mixD L C d M N ≤ (H:ℝ)^(δ/80:ℝ))
    (hM : M ≤ (H:ℝ)^10) (hN : N ≤ (H:ℝ)^10) (hS : freqBox S M) (hT : freqBox T N)
    (a : ℕ → ℂ) (ha : ∀ n ∈ T, ‖a n‖ ≤ Z) (hZ : 0 ≤ Z) :
    ‖∑ m ∈ S, ∑ n ∈ T, a n * mixLine C K d s (τ*m) ((L:ℤ)*t*σ*n)‖ ≤
      Z * R * (H:ℝ)^(1/4+δ:ℝ) * (Real.sqrt d *
        (max 1 (mixD L C d M N)⁻¹ * Real.sqrt (M*N/((d:ℝ)*s)) *
          (1 + Real.sqrt (N/((d:ℝ)*s)) * Real.sqrt (2*M)))) := by
  have hm : 0 < M := by linarith [hS.1]
  have hn : 0 < N := by linarith [hT.1]
  have heps : |τ*(t*σ)| = 1 := by rw [abs_mul,abs_mul,hτ,ht,hσ,mul_one,mul_one]
  let G := mixTest K τ M N a
  have he : scaleD d s L M N ((C:ℝ)/s) = mixD L C d M N := by
    have hh := hs.pos
    rw [scaleD,mixD,mul_div_cancel₀ _ (by positivity)]
  have hi : (∑ m ∈ S, ∑ n ∈ T, a n * mixLine C K d s (τ*m) ((L:ℤ)*t*σ*n)) =
      (Real.sqrt d:ℂ) * ∑ m ∈ S, ∑ n ∈ T, (1:ℂ) *
        geom d s (τ*(t*σ)) (logTest (mixD L C d M N) (G m n)) m (L*n) := by
    simp only [mul_sum,one_mul]
    refine sum_congr rfl fun m h₁ => sum_congr rfl fun n h₂ => ?_
    rw [← he]
    exact mix_geom hkl hC hK hd.pos hs.pos hL
      (by exact_mod_cast hm.trans (hS.2 m h₁).1) (by exact_mod_cast hn.trans (hT.2 n h₂).1)
      hm hn hτ t σ a
  have h := hsp d s L hd hs hds hL hLH hp hc _ heps _ M N hD hD' hM hN S T hS hT
    G _ (mul_nonneg hZ hR) (fun _ h₁ _ h₂ => mix_regular hreg hS hT ha hZ _ _ h₁ h₂)
    (fun _ => 1) 1 one_pos.le (by simp)
  rw [hi,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans ?_
  rw [Nat.cast_mul]
  refine le_trans (b:=Real.sqrt d * (Z * R * max 1 (mixD L C d M N)⁻¹ *
    (H:ℝ)^(1/4+δ:ℝ) * Real.sqrt (M*N/((d:ℝ)*s)) *
    (1 + Real.sqrt (N/((d:ℝ)*s)) * Real.sqrt (2*M)))) ?_ (by exact le_of_eq (by ring))
  gcongr
  exact mix_card hS

end BB.First

end

end

/- MixWeight -/
section

/-! Uniform regularity of the mixed-term weight `mixWeight x μ` in the
logarithmic coordinate, independent of `μ`. -/

open scoped ContDiff FourierTransform SchwartzMap
noncomputable section
namespace BB.First

private def euler (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (id : ℝ → ℝ) (SchwartzMap.derivCLM ℝ ℂ f)

private theorem euler_apply (f : 𝓢(ℝ, ℂ)) (z : ℝ) :
    euler f z = z • deriv f z := by
  have hid : Function.HasTemperateGrowth (id : ℝ → ℝ) := by fun_prop
  rw [euler, SchwartzMap.smulLeftCLM_apply_apply hid, SchwartzMap.derivCLM_apply]
  rfl

private def prodExp (f g : 𝓢(ℝ, ℂ)) (a b h : ℝ) : ℂ :=
  f (a * Real.exp (-h)) * g (b * Real.exp h)

private theorem prodExp_contDiff (f g : 𝓢(ℝ, ℂ)) (a b : ℝ) :
    ContDiff ℝ ∞ (prodExp f g a b) := by
  unfold prodExp
  have hf : ContDiff ℝ ∞ (fun h : ℝ => f (a * Real.exp (-h))) :=
    (f.smooth ⊤).comp (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg))
  have hg : ContDiff ℝ ∞ (fun h : ℝ => g (b * Real.exp h)) :=
    (g.smooth ⊤).comp (contDiff_const.mul Real.contDiff_exp)
  exact hf.mul hg

private theorem deriv_prodExp (f g : 𝓢(ℝ, ℂ)) (a b : ℝ) :
    deriv (prodExp f g a b) =
      fun h => prodExp f (euler g) a b h - prodExp (euler f) g a b h := by
  funext h
  have hu : HasDerivAt (fun t : ℝ => a * Real.exp (-t)) (-(a * Real.exp (-h))) h := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-h) * (-1)) h :=
      (Real.hasDerivAt_exp (-h)).comp h (hasDerivAt_id h).neg
    convert h1.const_mul a using 1
    ring
  have hv : HasDerivAt (fun t : ℝ => b * Real.exp t) (b * Real.exp h) h :=
    (Real.hasDerivAt_exp h).const_mul b
  have hf : HasDerivAt (fun t : ℝ => f (a * Real.exp (-t))) (-(euler f (a * Real.exp (-h)))) h := by
    have h1 := (f.hasDerivAt (a * Real.exp (-h))).scomp h hu
    simpa only [Function.comp_def, euler_apply, neg_smul] using h1
  have hg : HasDerivAt (fun t : ℝ => g (b * Real.exp t)) (euler g (b * Real.exp h)) h := by
    have h1 := (g.hasDerivAt (b * Real.exp h)).scomp h hv
    simpa only [Function.comp_def, euler_apply] using h1
  have hmul : HasDerivAt (prodExp f g a b)
      (-(euler f (a * Real.exp (-h))) * g (b * Real.exp h) +
        f (a * Real.exp (-h)) * euler g (b * Real.exp h)) h :=
    hf.mul hg
  rw [hmul.deriv]
  unfold prodExp
  ring

private theorem prodExp_iteratedDeriv_bound :
    ∀ n : ℕ, ∀ f g : 𝓢(ℝ, ℂ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ a b h : ℝ, ‖iteratedDeriv n (prodExp f g a b) h‖ ≤ C := by
  intro n
  induction n with
  | zero =>
    intro f g
    let cf := SchwartzMap.seminorm ℝ 0 0 f
    let cg := SchwartzMap.seminorm ℝ 0 0 g
    have hcf : 0 ≤ cf := (norm_nonneg _).trans (f.norm_le_seminorm ℝ 0)
    have hcg : 0 ≤ cg := (norm_nonneg _).trans (g.norm_le_seminorm ℝ 0)
    refine ⟨cf * cg, mul_nonneg hcf hcg, fun a b h => ?_⟩
    rw [iteratedDeriv_zero, prodExp, norm_mul]
    exact mul_le_mul (f.norm_le_seminorm ℝ _) (g.norm_le_seminorm ℝ _) (norm_nonneg _) hcf
  | succ n ih =>
    intro f g
    obtain ⟨C₁, hC₁, h₁⟩ := ih f (euler g)
    obtain ⟨C₂, hC₂, h₂⟩ := ih (euler f) g
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun a b h => ?_⟩
    rw [iteratedDeriv_succ', deriv_prodExp]
    have hsub :
        iteratedDeriv n (fun t => prodExp f (euler g) a b t - prodExp (euler f) g a b t) h =
          iteratedDeriv n (prodExp f (euler g) a b) h -
            iteratedDeriv n (prodExp (euler f) g a b) h := by
      have hcd₁ : ContDiffAt ℝ n (prodExp f (euler g) a b) h :=
        ((prodExp_contDiff f (euler g) a b).of_le (by exact_mod_cast le_top)).contDiffAt
      have hcd₂ : ContDiffAt ℝ n (prodExp (euler f) g a b) h :=
        ((prodExp_contDiff (euler f) g a b).of_le (by exact_mod_cast le_top)).contDiffAt
      exact iteratedDeriv_sub hcd₁ hcd₂
    rw [hsub]
    exact (norm_sub_le _ _).trans (add_le_add (h₁ a b h) (h₂ a b h))

private theorem mixWeight_eq_prodExp (x μ : ℝ) :
    mixWeight x μ = prodExp w (𝓕 g₀) x (μ / x) := by
  funext h
  simp only [mixWeight, prodExp, SchwartzMap.fourier_coe]
  rw [div_mul_eq_div_div, Real.exp_neg, div_inv_eq_mul]

private theorem exp_sixty : (10 : ℝ) ^ 6 ≤ Real.exp 60 := by
  calc
    (10 : ℝ) ^ 6 ≤ (2 : ℝ) ^ 60 := by norm_num
    _ ≤ Real.exp 1 ^ 60 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
    _ = Real.exp 60 := by rw [← Real.exp_nat_mul]; norm_num

private theorem mixWeight_supp {x μ : ℝ} (hx₁ : 1 / 100 ≤ |x|) (hx₂ : |x| ≤ 100) :
    Function.support (mixWeight x μ) ⊆ Set.Icc (-60 : ℝ) 60 := by
  intro h hh
  have hw : w (x * Real.exp (-h)) ≠ 0 := by
    intro h0
    apply hh
    simp [mixWeight, h0]
  obtain ⟨hl, hu⟩ := w_support hw
  have hexp : 0 < Real.exp (-h) := Real.exp_pos (-h)
  have hxpos : 0 < x := by
    by_contra! hxle
    have : x * Real.exp (-h) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hxle hexp.le
    linarith
  rw [abs_of_pos hxpos] at hx₁ hx₂
  constructor
  · have h1 : Real.exp (-h) ≤ 10 ^ 6 := by
      have : (1 / 100 : ℝ) * Real.exp (-h) ≤ x * Real.exp (-h) :=
        mul_le_mul_of_nonneg_right hx₁ hexp.le
      linarith
    exact neg_le.mp (Real.exp_le_exp.mp (h1.trans exp_sixty))
  · have h2 : Real.exp h ≤ 10 ^ 6 := by
      have hpos : 0 < Real.exp h := Real.exp_pos h
      have hle : 1 / 2 ≤ 100 / Real.exp h := by
        calc
          (1 / 2 : ℝ) ≤ x * Real.exp (-h) := hl
          _ ≤ 100 * Real.exp (-h) := mul_le_mul_of_nonneg_right hx₂ hexp.le
          _ = 100 / Real.exp h := by rw [Real.exp_neg, div_eq_mul_inv]
      have hmul : (1 / 2 : ℝ) * Real.exp h ≤ 100 := (le_div_iff₀ hpos).mp hle
      linarith
    exact Real.exp_le_exp.mp (h2.trans exp_sixty)

theorem mix_weight_regular :
    ∃ C : ℝ, 0 < C ∧ ∀ x μ : ℝ, 1/100 ≤ |x| → |x| ≤ 100 →
      BB.Profile.Regular (mixWeight x μ) C := by
  have hbound : ∀ n : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ a b h : ℝ,
      ‖iteratedDeriv n (prodExp w (𝓕 g₀) a b) h‖ ≤ c :=
    fun n => prodExp_iteratedDeriv_bound n w (𝓕 g₀)
  choose c hc_nn hc using hbound
  let C : ℝ := 1 + ∑ n ∈ Finset.range 7, c n
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.range 7, c n :=
    Finset.sum_nonneg fun n _ => hc_nn n
  have hC : 0 < C := by
    dsimp only [C]
    linarith
  refine ⟨C, hC, fun x μ hx₁ hx₂ => ?_⟩
  refine ⟨?_, mixWeight_supp hx₁ hx₂, hC.le, ?_⟩
  · rw [mixWeight_eq_prodExp]
    exact prodExp_contDiff w (𝓕 g₀) x (μ / x)
  · intro h n hn
    rw [mixWeight_eq_prodExp]
    have hmem : n ∈ Finset.range 7 := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    have hle : c n ≤ ∑ k ∈ Finset.range 7, c k :=
      Finset.single_le_sum (fun k _ => hc_nn k) hmem
    calc
      ‖iteratedDeriv n (prodExp w (𝓕 g₀) x (μ / x)) h‖ ≤ c n := hc n x (μ / x) h
      _ ≤ C := by dsimp only [C]; linarith

end BB.First
end

end

/- MixRange -/
section

/-! Rounding the two frequency intervals and absorbing the divisor counts. -/

open Finset Filter BB.Second BB.Spectrum BB.Profile
noncomputable section
namespace BB.First

def mixE (H : ℕ) : ℝ := (H:ℝ)^(1/10^9:ℝ)

structure MixAmbient (H : ℕ) : Prop where
  big : 2 ≤ H
  large : 10^20 ≤ mixE H
  small : mixE H ≤ H
  budget : Sel.Budget (H^10) (mixE H)
  reg : MixRegular (mixE H)
  coeff : ∀ (F K Y d : ℕ) (v B : ℝ) (σ : ℤ) (n : ℕ), 0 < K → K ≤ d → d ≤ 2*K →
    0 < n → n ≤ H^10 → ‖mixCoeff F K Y d v B σ n‖ ≤ mixE H ^ 2

variable {H L F C K d d' M₀ Y₀ : ℕ} {B : ℝ}

lemma MixAmbient.one (h : MixAmbient H) : 1 ≤ mixE H :=
  le_trans (by norm_num) h.large

lemma MixAmbient.pos (h : MixAmbient H) : 0 < mixE H :=
  zero_lt_one.trans_le h.one

lemma MixAmbient.divisors (h : MixAmbient H) (hk : K ≤ H^2) (hd' : d' ≤ 2*K) :
    (d'.divisors.card:ℝ) ≤ mixE H := by
  apply h.budget.tau
  rw [← pow_mul]
  exact hd'.trans (Nat.mul_le_mul (by decide) (hk.trans
    (Nat.pow_le_pow_right (by have := h.big; omega) (by decide))))

lemma mix_ambient : ∀ᶠ H : ℕ in atTop, MixAmbient H := by
  obtain ⟨R,hR,hr⟩ := mix_weight_regular
  obtain ⟨A,hA,ha⟩ := mix_coeff_bound
  have ht : Tendsto mixE atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ) < 1/10^9 by positivity)).comp tendsto_natCast_atTop_atTop
  have hb : ∀ᶠ H : ℕ in atTop, Sel.Budget (H^10) (mixE H) := by
    simp only [mixE,show (1/10^9:ℝ) = (1/10^8:ℝ)/10 by norm_num]
    exact Sel.budget_eventually _ (by positivity)
  filter_upwards [eventually_ge_atTop 2,ht.eventually_ge_atTop (10^20),
    ht.eventually_ge_atTop A,ht.eventually_ge_atTop R,hb] with H hH hE h₁ h₂ h
  refine ⟨hH,hE,?_,h,?_,?_⟩
  · exact Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ H by omega))
      (by norm_num)
  · intro x μ hl hu
    have hx := hr x μ hl hu
    exact ⟨hx.smooth,hx.supp,hR.le.trans h₂,fun z k hk => (hx.bound z k hk).trans h₂⟩
  · intro F K Y d v B σ n hK hd hd' hn hu
    have h' : n ≤ 4*(H^10)^2 := hu.trans (by nlinarith [h.big])
    rw [sq]
    exact (ha F K Y d v B σ n hK hd hd' hn).trans
      (mul_le_mul h₁ (h.tau _ h') (by positivity) (hA.le.trans h₁))

lemma mixB_one (hH : 0 < H) (hB : (H:ℝ)^(-(1/10000000:ℝ)) ≤ B) :
    1 ≤ mixE H ^ 100 * B := by
  have hp : (0:ℝ) < H := by exact_mod_cast hH
  rw [mixE,← Real.rpow_mul_natCast hp.le,show (1/10^9:ℝ)*(100:ℕ) = 1/10000000 by norm_num]
  rw [Real.rpow_neg hp.le] at hB
  rw [mul_comm]
  exact (inv_le_iff_one_le_mul₀ (by positivity)).mp hB

lemma mixD_le (hH : 0 < H) :
    mixE H ^ 125 ≤ (H:ℝ)^((1/100000:ℝ)/80) := by
  rw [mixE,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ H)]
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ H by omega)) (by norm_num)

structure MixRange (H L F C K d M₀ Y₀ : ℕ) (B : ℝ) : Prop where
  HL : H ≤ 2*L
  LH : L ≤ H
  Fp : 0 < F
  Cp : 0 < C
  Ch : C ≤ H^2
  Kp : 0 < K
  Kh : K ≤ H^2
  Bp : 0 < B
  Bo : 1 ≤ mixE H ^ 100 * B
  lo : (C:ℝ)^2 ≤ 10^9*(L:ℝ)*F*B
  hi : (L:ℝ)*F*B ≤ 10^9*(C:ℝ)^2
  lev : 4*(K:ℝ)^2 ≤ (H:ℝ)^(1/2:ℝ)
  kl : K ≤ d
  ku : d ≤ 2*K
  odd : Odd d
  cop : L.Coprime d
  m : M₀ ≤ H^10
  n : F*Y₀ ≤ H^10
  m' : (M₀:ℝ) ≤ 2*mixE H*K
  n' : ((F*Y₀:ℕ):ℝ) ≤ 2*mixE H^100*F*B

lemma mix_range (h : MixAmbient H)
    (hHL : H ≤ 2*L) (hLH : L ≤ H) (hF : 0 < F) (hf : F ≤ H^2)
    (hC : 0 < C) (hc : C ≤ H^2) (hK : 0 < K) (hk : K ≤ H^2)
    (hl : (H:ℝ)^(-(1/10000000:ℝ)) ≤ B) (hu : B ≤ (H:ℝ)^2)
    (hlo : (C:ℝ)^2 ≤ 10^9*(L:ℝ)*F*B) (hhi : (L:ℝ)*F*B ≤ 10^9*(C:ℝ)^2)
    (hlev : 4*(K:ℝ)^2 ≤ (H:ℝ)^(1/2:ℝ))
    (hd : K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) :
    MixRange H L F C K d ⌈mixE H*K⌉₊ ⌈mixE H*B⌉₊ B := by
  have hH : 0 < H := by have := h.big; omega
  have hb : 0 < B := lt_of_lt_of_le (by positivity) hl
  have hB := mixB_one hH hl
  have he := h.pos
  have round {t : ℝ} (hp : 0 ≤ t) (ht : t ≤ (H:ℝ)^2) : ⌈mixE H*t⌉₊ ≤ H^3 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_pow,pow_succ']
    exact mul_le_mul h.small ht hp (by positivity)
  refine ⟨hHL,hLH,hF,hC,hc,hK,hk,hb,hB,hlo,hhi,hlev,hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,
    ?_,?_,?_,?_⟩
  · exact (round (by positivity) (by exact_mod_cast hk)).trans
      (Nat.pow_le_pow_right hH (by decide))
  · refine (Nat.mul_le_mul hf (round hb.le hu)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right hH (by decide)
  · have hk' : 1 ≤ mixE H * K :=
      one_le_mul_of_one_le_of_one_le h.one (by exact_mod_cast hK)
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ mixE H*K)).le.trans (by linarith)
  · have hh : mixE H * B ≤ mixE H^100 * B := by
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ h.one (by decide)) hb.le
    have h' : (⌈mixE H * B⌉₊:ℝ) ≤ 2*mixE H^100 * B :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ mixE H*B)).le.trans (by linarith)
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ) ≤ F)).trans_eq (by ring)

end BB.First

end

end
