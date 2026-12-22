import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPartDefs

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical FourierTransform SchwartzMap
namespace MR

abbrev Windows := ℕ → 𝓢(ℝ, ℂ)
abbrev Admits := ℕ → ℕ → ℕ → Shell → Windows → Prop

def rho (H : ℕ) := (H:ℝ)^(-(1 / 10^18 : ℝ))

def Narrow (H M N : ℕ) (x : Shell) (F : Windows) : Prop :=
  ∀ n ∈ Ioc N (2*N),
    ‖𝓕 (F n : ℝ → ℂ) 0‖ ≤ 100 * rho H ∧
    ∀ m ∈ r5MS M, ‖F n ((m:ℝ)/M)‖ ≤ 1 ∧
      (F n ((m:ℝ)/M) ≠ 0 → |(m:ℝ)*n - x.a| ≤ 100 * rho H * H)

def winJJ (J M b : ℕ) (F : Windows) : Kernel := fun x y =>
  if r5IsGood x y then
    (∑ m ∈ r5MS M, F x.1 ((m:ℝ)/M) * (r5S J b m x * star (r5S J b m y))) -
      (if x.1 % b = y.1 % b then 𝓕 (F x.1 : ℝ → ℂ) 0 * M / (b:ℂ) else 0)
  else 0

def winPart (H M N R : ℕ) (x : Shell) (α : ℕ → ℝ) (S : Finset ℕ)
    (w : Rows) (F : Windows) :=
  part H N R α S w (fun b => winJJ x.J M b F)

def Cover (ε : ℝ) (P : Admits) : Prop :=
  ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → ∀ M N : ℕ, 0 < M → 0 < N → M*N ≤ H →
    H ≤ 10000000*M*N → ∃ (F : Windows) (s : Finset ℕ) (G : ℕ → Windows),
      Narrow H M N x F ∧ (s.card:ℝ) ≤ (Real.log H)^2 ∧
      (∀ i ∈ s, P H M N x (G i)) ∧
      (∀ n ∈ Ioc N (2*N), BB.Move.G = F n + ∑ i ∈ s, G i n)

def StripBound (ε : ℝ) : Prop :=
  ∀ p : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → ∀ (M N : ℕ) (B α : Wang2.Pack.Weight),
      Rect H M N x B α → ∀ Q R A K : ℕ, Params ε H M N Q R A K →
      ∀ (S : Finset ℕ) (w : Rows), Family H Q R x S w →
      ∀ F : Windows, Narrow H M N x F →
      winPart H M N R x α S w F ≤ r4V0 H M N Q 1 p

def FarBound (ε : ℝ) (P : Admits) : Prop :=
  ∀ p : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → ∀ (M N : ℕ) (B α : Wang2.Pack.Weight),
      Rect H M N x B α → ∀ Q R A K : ℕ, Params ε H M N Q R A K →
      ∀ (S : Finset ℕ) (w : Rows), Family H Q R x S w → Selected H R A K x S w →
      ∀ G : Windows, P H M N x G →
      winPart H M N R x α S w G ≤ r4V0 H M N Q 1 p

end MR
end
