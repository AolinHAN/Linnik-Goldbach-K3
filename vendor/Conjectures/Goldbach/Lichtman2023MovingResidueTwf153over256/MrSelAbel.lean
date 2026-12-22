import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrJOrth
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSelDefs

/- Adapted from Goldbach-Proofs, PortWangSieveSbbSameBandPairLowerPremise,
   SelAbel.lean (Apache-2.0). Keep the unit phase on the progression index
   inside the coefficients while taking differences of the test functions. -/
open Finset BB.Second BB.Spectrum BB.Profile BB.Profile.Parts
open Goldbach.Dyadic2k.HighModulus.BilateralLocal

noncomputable section
namespace MR.Profile

private def abelPrice (H L r s J : ℕ) (δ D M N : ℝ) : ℝ :=
  MR.Spectrum.gain H L D * (H:ℝ)^(1/4+δ:ℝ) * Real.sqrt (M*N/((r*s:ℕ):ℝ)) *
    ((2*(J:ℝ)+1) + Real.sqrt (N/((r*s:ℕ):ℝ)) *
      Real.sqrt ((2*M+r)*(2*(J:ℝ)/r+1)*(2*(J:ℝ)+1)))

private theorem weighted_charge {H r s L J : ℕ} [NeZero r] {δ D M N R : ℝ} {ε τ d : ℤ}
    {S T : Finset ℕ} (h : MR.Profile.ArrayAt H δ)
    (ω : ℤ → ℂ) (hω : ∀ j, ‖ω j‖ = 1)
    (hr : Odd r) (hs : Odd s) (hrs : r.Coprime s)
    (hL : 0 < L) (hLH : L ≤ H) (hP : ((r*s : ℕ) : ℝ) ≤ (H:ℝ)^(1/2:ℝ))
    (hcop : L.Coprime (r*s)) (hε : |ε| = 1) (hτ : |τ| = 1) (hd : r.Coprime d.natAbs)
    (hD : (H:ℝ)^(-(9:ℝ)) ≤ D) (hD' : D ≤ (H:ℝ)^(δ/80:ℝ))
    (hM : M ≤ (H:ℝ)^10) (hN : N ≤ (H:ℝ)^10) (hS : freqBox S M) (hT : freqBox T N)
    {Y : Finset ℤ} (hY : Y ⊆ labelSet r J) (G : ℕ → ℕ → ℝ → ℂ)
    (hR : 0 ≤ R) (hG : ∀ m ∈ S, ∀ n ∈ T, Regular (G m n) R) :
    ‖packet S T Y (fun m j => ω j * phaseRow r τ d m j) (fun m n => geom r s ε (logTest D (G m n)) m (L*n))‖ ≤
      R * abelPrice H L r s J δ D M N := by
  have hk (j : ℤ) (hj : j ∈ Y) : r.Coprime j.natAbs ∧ |(j:ℝ)| ≤ J := by
    obtain ⟨hp,hc⟩ := mem_filter.mp (hY hj)
    exact ⟨hc, abs_le.mpr (by exact_mod_cast mem_Icc.mp hp)⟩
  have hm : 0 ≤ M := by linarith [hS.1]
  let b := fun m => ∑ j ∈ Y, ω j * phaseRow r τ d m j
  have hsng : ∀ m ∈ S, ‖b m‖ ≤ 2*(J:ℝ)+1 :=
    fun m _ => MR.Second.jSingle hk (Nat.cast_nonneg _) m ω hω
  have hor := MR.Second.jOrth (S:=S) hτ hd hk (fun m h => (hS.2 m h).2) (Nat.cast_nonneg _) hm ω hω
  apply (h r s L hr hs hrs hL hLH hP hcop ε hε D M N hD hD' hM hN S T hS hT
    G R hR hG b _ (by positivity) hsng).trans
  have hgain := MR.Spectrum.gain_pos H L D
  unfold abelPrice
  simp only [←mul_assoc]
  gcongr
  exact hor

theorem ArrayAt.abel {H r s L J : ℕ} [NeZero r] {δ D M N R Z T₀ : ℝ} {ε τ d : ℤ}
    {S T : Finset ℕ} (h : MR.Profile.ArrayAt H δ)
    (ω : ℤ → ℂ) (hω : ∀ j, ‖ω j‖ = 1)
    (hr : Odd r) (hs : Odd s) (hrs : r.Coprime s)
    (hL : 0 < L) (hLH : L ≤ H) (hP : ((r*s : ℕ) : ℝ) ≤ (H:ℝ)^(1/2:ℝ))
    (hcop : L.Coprime (r*s)) (hε : |ε| = 1) (hτ : |τ| = 1) (hd : r.Coprime d.natAbs)
    (hD : (H:ℝ)^(-(9:ℝ)) ≤ D) (hD' : D ≤ (H:ℝ)^(δ/80:ℝ))
    (hM : M ≤ (H:ℝ)^10) (hN : N ≤ (H:ℝ)^10) (hS : freqBox S M) (hT : freqBox T N)
    (I : ℕ → Finset (ℕ × ℕ)) (F : ℕ → ℕ → ℕ × ℕ → ℤ → ℝ → ℂ)
    (hR : 0 ≤ R) (hZ : 0 ≤ Z) (hI : ∀ n ∈ T, ((I n).card:ℝ) ≤ Z)
    (hT₀ : 0 ≤ T₀) (hJ : (J:ℝ)*T₀ ≤ 10^12)
    (hF : ∀ m ∈ S, ∀ n ∈ T, ∀ a ∈ I n, ∀ j ∈ Icc (-(J:ℤ)) J,
      Regular (F m n a j) R ∧
      (j < J → Regular (fun x => F m n a j x - F m n a (j+1) x) (R*T₀))) :
    ‖∑ m ∈ S, ∑ n ∈ T, ∑ a ∈ I n,
        ∑ j ∈ (Icc (-(J:ℤ)) J).filter (fun j => r.Coprime j.natAbs),
          (ω j * phase r (τ*m) (d*j)) * geom r s ε (logTest D (F m n a j)) m (L*n)‖ ≤
      10^14 * R * Z * MR.Spectrum.gain H L D * (H:ℝ)^(1/4+δ:ℝ) * Real.sqrt (M*N/((r*s:ℕ):ℝ)) *
        ((2*J+1) + Real.sqrt (N/((r*s:ℕ):ℝ)) *
          Real.sqrt ((2*M+r)*(2*(J:ℝ)/r+1)*(2*J+1)))
    := by
  have hp : 0 < H := hL.trans_le hLH
  have hd₀ : 0 < D := lt_of_lt_of_le (by positivity) hD
  let Y := labelSet r J
  let z := fun m j => ω j * phaseRow r τ d m j
  let G := fun (j : ℤ) (m n : ℕ) (x : ℝ) => ∑ a ∈ I n, F m n a j x
  let W := fun (j : ℤ) (m n : ℕ) => geom r s ε (logTest D (G j m n)) m (L*n)
  have hy : Y ⊆ Icc (-(J:ℤ)) J := filter_subset _ _
  have hG (j : ℤ) (hj : j ∈ Icc (-(J:ℤ)) J) (m : ℕ) (hm : m ∈ S)
      (n : ℕ) (hn : n ∈ T) : Regular (G j m n) (R*Z) :=
    regular_sum hR hZ (hI n hn) (fun a ha => (hF m hm n hn a ha j hj).1)
  have hre :
      (∑ m ∈ S, ∑ n ∈ T, ∑ a ∈ I n, ∑ j ∈ Y,
        z m j * geom r s ε (logTest D (F m n a j)) m (L*n)) =
      ∑ m ∈ S, ∑ n ∈ T, ∑ j ∈ Y, z m j * W j m n := by
    refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [←mul_sum]
    exact congrArg (z m j * ·) (BB.Profile.Parts.geom_sum hr.pos hs.pos hd₀
      (f:=fun a => F m n a j) (fun a ha => (hF m hm n hn a ha j (hy hj)).1) ε _ _)
  let c := abelPrice H L r s J δ D M N
  have hc : 0 ≤ c := by unfold c abelPrice MR.Spectrum.gain; positivity
  have hb : ‖packet S T Y z (W J)‖ ≤ R*Z*c :=
    weighted_charge h ω hω hr hs hrs hL hLH hP hcop hε hτ hd hD hD' hM hN hS hT
      (Subset.refl _) (G J) (by positivity) (hG J (mem_Icc.mpr ⟨by omega, le_rfl⟩))
  have hu (i : ℤ) (hi : i ∈ Ico (-(J:ℤ)) J) :
      ‖packet S T (Y.filter (fun j => j ≤ i)) z (fun m n => W i m n - W (i+1) m n)‖ ≤
        R*T₀*Z*c := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    have h₃ := mem_Icc.mpr (show -(J:ℤ) ≤ i ∧ i ≤ J from ⟨h₁,h₂.le⟩)
    have h₄ := mem_Icc.mpr (show -(J:ℤ) ≤ i+1 ∧ i+1 ≤ J by omega)
    let Δ := fun (m n : ℕ) (x : ℝ) => G i m n x - G (i+1) m n x
    have hΔ (m : ℕ) (hm : m ∈ S) (n : ℕ) (hn : n ∈ T) : Regular (Δ m n) (R*T₀*Z) := by
      simp only [Δ,G,←sum_sub_distrib]
      exact regular_sum (by positivity) hZ (hI n hn)
        (f:=fun a x => F m n a i x - F m n a (i+1) x)
        (fun a ha => (hF m hm n hn a ha i h₃).2 h₂)
    have heq : packet S T (Y.filter (fun j => j ≤ i)) z (fun m n => W i m n - W (i+1) m n) =
        packet S T (Y.filter (fun j => j ≤ i)) z (fun m n =>
          geom r s ε (logTest D (Δ m n)) m (L*n)) := by
      refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
      exact congrArg (_ * ·) (geom_sub hr.pos hs.pos hd₀ (hG i h₃ m hm n hn)
        (hG (i+1) h₄ m hm n hn) ε _ _)
    rw [heq]
    exact weighted_charge h ω hω hr hs hrs hL hLH hP hcop hε hτ hd hD hD' hM hN hS hT
      (filter_subset _ _) Δ (by positivity) hΔ
  refine (le_of_eq (congrArg norm (hre.trans (break_sum S T z W hy)))).trans ?_
  refine (finish hR hZ hc hJ _ _ hb hu).trans_eq ?_
  unfold c abelPrice
  ring

end MR.Profile
end
