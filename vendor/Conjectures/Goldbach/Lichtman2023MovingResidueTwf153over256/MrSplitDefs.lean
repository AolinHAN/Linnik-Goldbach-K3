import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrWindowDefs

/-!
Smooth signed windows for a moving translate of the physical weight.
The compact-support construction follows BB.SeparateDefs and BB.MoveDefs,
Goldbach-Proofs, Apache-2.0 (original dispersion estimates by logtrusoul).
-/

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset
open scoped ContDiff SchwartzMap
namespace MR

def rising (t : ℝ) := Real.smoothTransition (t - 1)

theorem rising_smooth : ContDiff ℝ ∞ rising :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem rising_zero {t : ℝ} (ht : t ≤ 1) : rising t = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)

theorem rising_one {t : ℝ} (ht : 2 ≤ t) : rising t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

def maskR (top : Bool) (t : ℝ) :=
  rising t - rising (t / (if top then 10^8 else 2))

theorem maskR_support (top : Bool) :
    Function.support (maskR top) ⊆ Set.Icc (1 : ℝ) (if top then 2*10^8 else 4) := by
  intro t ht
  change maskR top t ≠ 0 at ht
  constructor
  · by_contra! h
    apply ht
    rw [maskR, rising_zero h.le, rising_zero (by split <;> linarith), sub_zero]
  · by_contra! h
    apply ht
    cases top <;> simp only [maskR, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;>
      rw [rising_one (by linarith), rising_one (by linarith), sub_self]

theorem maskR_smooth (top : Bool) : ContDiff ℝ ∞ (maskR top) :=
  rising_smooth.sub (rising_smooth.comp (by fun_prop))

def mask (top : Bool) : 𝓢(ℝ, ℂ) :=
  (show HasCompactSupport (fun t => (maskR top t : ℂ)) from
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun _ ht => maskR_support top (fun h => ht (by simp [h])))).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp (maskR_smooth top))

theorem mask_apply (top : Bool) (t : ℝ) : mask top t = (maskR top t : ℂ) := rfl

def wind (τ T : ℝ) (σ : ℤ) (top : Bool) : 𝓢(ℝ, ℂ) :=
  (show HasCompactSupport (fun y => BB.Move.G y * mask top ((σ:ℝ)*(y-τ)/T)) from
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun _ hy => BB.Move.G_support (fun h => hy (by simp [h])))).toSchwartzMap
        ((BB.Move.G.smooth ⊤).mul (((mask top).smooth ⊤).comp (by fun_prop)))

theorem wind_apply (τ T : ℝ) (σ : ℤ) (top : Bool) (y : ℝ) :
    wind τ T σ top y = BB.Move.G y * mask top ((σ:ℝ)*(y-τ)/T) := rfl

def tau (x : Shell) (M n : ℕ) := (x.a:ℝ)/((M:ℝ)*n)

def layer (H M : ℕ) (x : Shell) (T : ℝ) (σ : ℤ) (top : Bool) : Windows :=
  fun n => if x.L ≤ 16*H then wind (tau x M n) T σ top else BB.Move.G

structure ScaleOK (H : ℕ) (x : Shell) (T : ℝ) (σ : ℤ) (top : Bool) : Prop where
  pos : 0 < T
  sign : σ = 1 ∨ σ = -1
  small : x.L ≤ 16*H → rho H ≤ T ∧ T ≤ 16 ∧ (top = true → T = 16)
  large : 16*H < x.L → T = (x.L:ℝ)/H ∧ σ = -x.a.sign

def FarLayer : Admits := fun H M _N x F =>
  ∃ (T : ℝ) (σ : ℤ) (top : Bool), ScaleOK H x T σ top ∧ F = layer H M x T σ top

theorem layer_sample_support {H M : ℕ} {x : Shell} {T : ℝ} {σ : ℤ} {top : Bool} {n : ℕ}
    (hM : 0 < M) (m : ℤ) (h : layer H M x T σ top n ((m:ℝ)/M) ≠ 0) :
    ∃ b ∈ r5MS M, m = b := by
  apply BB.Move.sample_support hM
  intro he
  apply h
  unfold layer
  split <;> simp [wind_apply, he]

end MR
end
