import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileReg
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileArray
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SelAbel

/- ProfileChange -/
section

/-! Scaling the arguments in the second completion to the logarithmic window. -/
open Finset
open BB.Spectrum
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped SchwartzMap
noncomputable section
namespace BB.Profile

def scaleD (r s L : ℕ) (M N Y : ℝ) : ℝ :=
  4*Real.pi*Real.sqrt (M*L*N)/(s*Y*Real.sqrt r)

def logRatio (σ : ℤ) (k n : ℕ) (M N : ℝ) : ℝ :=
  (σ:ℝ)*Real.sqrt ((k:ℝ)*n)/Real.sqrt (M*N)

variable {r s L k n y : ℕ} {S T : Finset ℕ} {M N Y : ℝ} {σ : ℤ}

theorem ratio_bounds (hσ : |σ| = 1) (hS : freqBox S M) (hT : freqBox T N)
    (hk : k ∈ S) (hn : n ∈ T) :
    1/100 ≤ |logRatio σ k n M N| ∧ |logRatio σ k n M N| ≤ 100 := by
  have hm : 0 < M := by linarith [hS.1]
  have ht : 0 < N := by linarith [hT.1]
  have hden : 0 < Real.sqrt (M*N) := by positivity
  have ha : |(σ:ℝ)| = 1 := by exact_mod_cast hσ
  rw [logRatio,abs_div,abs_mul,ha,one_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg hden.le]
  obtain ⟨h₁,h₂⟩ := hS.2 k hk
  obtain ⟨h₃,h₄⟩ := hT.2 n hn
  constructor
  · rw [le_div_iff₀ hden]
    have h := Real.sqrt_le_sqrt (mul_le_mul h₁.le h₃.le ht.le (by positivity))
    linarith
  · rw [div_le_iff₀ hden]
    have h := Real.sqrt_le_sqrt (mul_le_mul h₂ h₄ (by positivity) (by positivity))
    rw [show 2*M*(2*N) = 2^2*(M*N) by ring,Real.sqrt_mul (show 0 ≤ (2:ℝ)^2 by norm_num),
      Real.sqrt_sq (by norm_num)] at h
    linarith

theorem ratio_exp (hr : 0 < r) (hs : 0 < s) (hL : 0 < L) (hk : 0 < k) (hn : 0 < n)
    (hM : 0 < M) (hN : 0 < N) (hY : 0 < Y) (hy : 0 < y) (σ : ℤ) :
    logRatio σ k n M N * Real.exp (-Real.log (argument r s y k (L*n)/scaleD r s L M N Y)) =
      (σ:ℝ)*y/Y := by
  rw [Real.exp_neg,Real.exp_log (by unfold argument scaleD; positivity)]
  unfold logRatio argument scaleD
  rw [show (k:ℝ)*↑(L*n) = k*n*L by push_cast; ring,
    show M*↑L*N = M*N*↑L by ring, Real.sqrt_mul (show 0 ≤ (k:ℝ)*n by positivity),
    Real.sqrt_mul (show 0 ≤ M*N by positivity)]
  push_cast
  field_simp

theorem profile_geom {Ymax : ℕ} (hr : 0 < r) (hs : 0 < s) (hL : 0 < L) (hk : 0 < k)
    (hn : 0 < n) (hM : 0 < M) (hN : 0 < N) (hY : 0 < Y) (hmax : 10^10*Y ≤ (Ymax:ℝ))
    (hσ : |σ| = 1) (w g : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Reg.band)
    (U V p z ξ κ μ ν : ℝ) (hp : |p| ≤ 2) (ε : ℤ) :
    (∑ y ∈ Icc 1 Ymax, profile w g (Separate.test U) (Separate.test V)
      p z ((σ:ℝ)*y/Y) ξ κ μ ν * geomTerm r s y ε (fun _ => 1) k (L*n)) =
    geom r s ε (logTest (scaleD r s L M N Y) (fun h =>
      profile w g (Separate.test U) (Separate.test V)
        p z (logRatio σ k n M N * Real.exp (-h)) ξ κ μ ν)) k (L*n) := by
  let Φ := logTest (scaleD r s L M N Y) (fun h =>
    profile w g (Separate.test U) (Separate.test V)
      p z (logRatio σ k n M N * Real.exp (-h)) ξ κ μ ν)
  have ht (y : ℕ) (hy : 0 < y) :
      geomTerm r s y ε Φ k (L*n) = profile w g (Separate.test U) (Separate.test V)
        p z ((σ:ℝ)*y/Y) ξ κ μ ν * geomTerm r s y ε (fun _ => 1) k (L*n) := by
    rw [geomTerm_split]
    unfold Φ logTest
    rw [ite_eq_left (show 0 < argument r s y k (L*n) by unfold argument; positivity)]
    dsimp only
    rw [ratio_exp hr hs hL hk hn hM hN hY hy]
  have he (y : ℕ) (hy : y ∉ Icc 1 Ymax) : geomTerm r s y ε Φ k (L*n) = 0 := by
    rcases y.eq_zero_or_pos with rfl|hy'
    · simp [geomTerm]
    have hy₁ : Ymax < y := by simp only [mem_Icc] at hy; omega
    have hy₂ : 10^10 < |(σ:ℝ)*y/Y| := by
      rw [abs_div,abs_mul,show |(σ:ℝ)| = 1 by exact_mod_cast hσ,one_mul,
        abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos hY,lt_div_iff₀ hY]
      exact hmax.trans_lt (by exact_mod_cast hy₁)
    rw [ht y hy',Reg.profile_vanish w g hw _ _ _ _ _ _ _ _ _ hp (Or.inr (Or.inl hy₂)),zero_mul]
  unfold geom
  rw [tsum_eq_sum he]
  exact sum_congr rfl fun y hy => (ht y (mem_Icc.mp hy).1).symm

end BB.Profile
end

end

/- ProfileBlockDefs -/
section

/-! A positive dyadic pair of frequencies in the second completion. -/

open Finset BB.Second
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped SchwartzMap
noncomputable section
namespace BB.Profile

def block (w g : 𝓢(ℝ,ℂ)) (r s L J Ymax : ℕ) (ε τ d σ : ℤ)
    (U V p z Y T₀ : ℝ) (κ : ℕ → ℝ) (μ ν : ℕ × ℕ → ℝ)
    (S T : Finset ℕ) (I : ℕ → Finset (ℕ × ℕ)) : ℂ :=
  ∑ k ∈ S, ∑ n ∈ T, ∑ a ∈ I n,
    ∑ j ∈ (Icc (-(J:ℤ)) J).filter (fun j => r.Coprime j.natAbs),
      phase r (τ*k) (d*j) *
        ∑ y ∈ Icc 1 Ymax,
          profile w g (Separate.test U) (Separate.test V) p z
            ((σ:ℝ)*y/Y) (j*T₀) (κ k) (μ a) (ν a) *
              geomTerm r s y ε (fun _ => 1) k (L*n)

def BlockAt (w g : 𝓢(ℝ,ℂ)) (H : ℕ) (δ C : ℝ) : Prop :=
  ∀ {r s L J Ymax : ℕ} [NeZero r] {ε τ d σ : ℤ}
    {M N U V p z Y T₀ Q Z : ℝ} {κ : ℕ → ℝ} {μ ν : ℕ × ℕ → ℝ}
    {S T : Finset ℕ} {I : ℕ → Finset (ℕ × ℕ)},
    Odd r → Odd s → r.Coprime s → 0 < L → L ≤ H →
    ((r*s : ℕ) : ℝ) ≤ (H:ℝ)^(1/2:ℝ) → L.Coprime (r*s) →
    |ε| = 1 → |τ| = 1 → r.Coprime d.natAbs → |σ| = 1 →
    (H:ℝ)^(-(9:ℝ)) ≤ scaleD r s L M N Y →
    scaleD r s L M N Y ≤ (H:ℝ)^(δ/80:ℝ) →
    M ≤ (H:ℝ)^10 → N ≤ (H:ℝ)^10 → freqBox S M → freqBox T N →
    0 < Y → 10^10*Y ≤ (Ymax:ℝ) → 0 ≤ T₀ → (J:ℝ)*T₀ ≤ 10^12 →
    |p| ≤ 2 → |z| ≤ 10^7 → 0 ≤ Q → 0 ≤ Z →
    (∀ n ∈ T, ((I n).card:ℝ) ≤ Z) →
    (∀ k ∈ S, |κ k| ≤ Q) →
    (∀ n ∈ T, ∀ a ∈ I n, |μ a| ≤ Q ∧ |ν a| ≤ 100) →
    ‖block w g r s L J Ymax ε τ d σ U V p z Y T₀ κ μ ν S T I‖ ≤
      C * (1 + |U| + |V| + Q + Q)^7 * Z * max 1 (scaleD r s L M N Y)⁻¹ *
        (H:ℝ)^(1/4+δ:ℝ) * Real.sqrt (M*N/((r*s:ℕ):ℝ)) *
        ((2*J+1) + Real.sqrt (N/((r*s:ℕ):ℝ)) *
          Real.sqrt ((2*M+r)*(2*(J:ℝ)/r+1)*(2*J+1)))

end BB.Profile
end

end

/- ProfileDifference -/
section

/-! First-order control in the progression label, including the six logarithmic derivatives. -/
open Finset
open scoped ContDiff
noncomputable section
namespace BB.Profile

theorem Regular.mono {f : ℝ → ℂ} {R R' : ℝ} (hf : Regular f R) (h : R ≤ R') :
    Regular f R' :=
  ⟨hf.smooth,hf.supp,hf.nn.trans h,fun x n hn => (hf.bound x n hn).trans h⟩

theorem adjacent {f : ℝ → ℝ → ℂ} {R T : ℝ} {J : ℕ}
    (hT : 0 ≤ T) (hJ : (J:ℝ)*T ≤ 10^12)
    (hf : ∀ ξ : ℝ, |ξ| ≤ 10^12 → Regular (f ξ) R ∧
      ∀ n : ℕ, n ≤ 6 → ∀ h : ℝ, DifferentiableAt ℝ (fun x => iteratedDeriv n (f x) h) ξ ∧
        ‖deriv (fun x => iteratedDeriv n (f x) h) ξ‖ ≤ R)
    (j : ℤ) (hj : j ∈ Icc (-(J:ℤ)) J) :
    Regular (f (j*T)) R ∧
      (j < J → Regular (fun h => f (j*T) h - f (((j+1:ℤ):ℝ)*T) h) (R*T)) := by
  have bound (a : ℤ) (ha : -(J:ℤ) ≤ a) (ha' : a ≤ J) :
      |(a:ℝ)*T| ≤ 10^12 := by
    rw [abs_mul,abs_of_nonneg hT]
    exact (mul_le_mul_of_nonneg_right (show |(a:ℝ)| ≤ (J:ℝ) by
      exact_mod_cast (abs_le.mpr ⟨ha,ha'⟩)) hT).trans hJ
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  have hb := bound j hj₁ hj₂
  have h := (hf _ hb).1
  refine ⟨h,fun hj' => ?_⟩
  have hb' := bound (j+1) (by omega) (by omega)
  have h' := (hf _ hb').1
  refine ⟨h.smooth.sub h'.smooth,
    (Function.support_sub _ _).trans (Set.union_subset h.supp h'.supp),
    mul_nonneg h.nn hT,fun x n hn => ?_⟩
  rw [iteratedDeriv_fun_sub (h.smooth.contDiffAt.of_le (by simp))
    (h'.smooth.contDiffAt.of_le (by simp))]
  have hmean := (convex_Icc (-(10^12):ℝ) (10^12)).norm_image_sub_le_of_norm_deriv_le
    (f:=fun y : ℝ => iteratedDeriv n (f y) x) (C:=R)
    (fun y hy => ((hf y (abs_le.mpr hy)).2 n hn x).1)
    (fun y hy => ((hf y (abs_le.mpr hy)).2 n hn x).2)
    (abs_le.mp hb') (abs_le.mp hb)
  rw [show (j:ℝ)*T - ((j+1:ℤ):ℝ)*T = -T by push_cast; ring,
    norm_neg, Real.norm_of_nonneg hT] at hmean
  exact hmean

end BB.Profile
end

end

/- ProfileBlock -/
section

/-! Nonzero frequencies in two dyadic windows, with arbitrary factorization fibres. -/
open Finset Filter BB.Second BB.Spectrum
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped SchwartzMap
noncomputable section
namespace BB.Profile

theorem block_input (w g : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Reg.band)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, BlockAt w g H δ C := by
  obtain ⟨C,hC,hreg⟩ := profile_reg w g hw
  refine ⟨10^14*C,by positivity, ?_⟩
  filter_upwards [array_input δ hδ] with H hH
  intro r s L J Ymax _ ε τ d σ M N U V p z Y T₀ Q Z κ μ ν S T I
    hr hs hrs hL hLH hP hcop hε hτ hd hσ hD hD' hM hN hS hT hY hmax hT₀ hJ hp hz hQ hZ hI hκ hμ
  let R := C * (1 + |U| + |V| + Q + Q)^7
  let F : ℕ → ℕ → ℕ × ℕ → ℤ → ℝ → ℂ := fun k n a j h =>
    profile w g (Separate.test U) (Separate.test V) p z
      (logRatio σ k n M N * Real.exp (-h)) (j*T₀) (κ k) (μ a) (ν a)
  have hF (k : ℕ) (hk : k ∈ S) (n : ℕ) (hn : n ∈ T) (a : ℕ × ℕ) (ha : a ∈ I n)
      (j : ℤ) (hj : j ∈ Icc (-(J:ℤ)) J) :
      Regular (F k n a j) R ∧
        (j < J → Regular (fun x => F k n a j x - F k n a (j+1) x) (R*T₀)) := by
    have ⟨ht,ht'⟩ := ratio_bounds hσ hS hT hk hn
    have hg := hreg p z (logRatio σ k n M N) U V (κ k) (μ a) (ν a)
      (by linarith) hz ht ht' (hμ n hn a ha).2
    obtain ⟨hb,hb'⟩ := adjacent hT₀ hJ hg j hj
    have hle : C*(1+|U|+|V|+|κ k|+|μ a|)^7 ≤ R := by
      dsimp only [R]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith [hκ k hk,(hμ n hn a ha).1]) 7) hC.le
    exact ⟨hb.mono hle,fun hlt => (hb' hlt).mono (mul_le_mul_of_nonneg_right hle hT₀)⟩
  have he : block w g r s L J Ymax ε τ d σ U V p z Y T₀ κ μ ν S T I =
      ∑ k ∈ S, ∑ n ∈ T, ∑ a ∈ I n,
        ∑ j ∈ (Icc (-(J:ℤ)) J).filter (fun j => r.Coprime j.natAbs),
          phase r (τ*k) (d*j) * geom r s ε (logTest (scaleD r s L M N Y) (F k n a j)) k (L*n) := by
    refine sum_congr rfl fun k hk => sum_congr rfl fun n hn => sum_congr rfl fun a _ =>
      sum_congr rfl fun j _ => congrArg (_ * ·) ?_
    have hMp : 0 < M := by linarith [hS.1]
    have hNp : 0 < N := by linarith [hT.1]
    have hk' : 0 < k := by exact_mod_cast hMp.trans (hS.2 k hk).1
    have hn' : 0 < n := by exact_mod_cast hNp.trans (hT.2 n hn).1
    exact profile_geom hr.pos hs.pos hL hk' hn' hMp hNp hY hmax hσ w g hw U V p z
      (j*T₀) (κ k) (μ a) (ν a) hp ε
  rw [he, mul_assoc (10^14:ℝ) C]
  exact hH.abel hr hs hrs hL hLH hP hcop hε hτ hd hD hD' hM hN hS hT I F
    (show 0 ≤ R by unfold R; positivity) hZ hI hT₀ hJ hF

end BB.Profile
end

end
