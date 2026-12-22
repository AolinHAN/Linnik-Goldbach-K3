import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrCellDefs

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
namespace MR

abbrev Kernel := ℕ × ℕ → ℕ × ℕ → ℂ
abbrev Term := ℕ → ℕ → ℕ → Kernel

def ppK (_J M b : ℕ) : Kernel := fun _ _ => (BB.Move.ppErr M b : ℂ)
def mixK (J M b : ℕ) : Kernel := fun x _ => BB.Move.mixedTerm J M b x
def badSK (J M b : ℕ) : Kernel := fun x y => if r5IsGood x y then 0 else
  ∑ m ∈ r5MS M, (BB.Move.weight M m:ℂ) * (r5S J b m x * star (r5S J b m y))
def badZK (_J M b : ℕ) : Kernel := fun x y => if r5IsGood x y then 0 else
  if x.1 % b = y.1 % b then (BB.Move.mass:ℂ)*M/(b:ℂ) else 0

def part (H N R : ℕ) (α : ℕ → ℝ) (S : Finset ℕ) (w : Rows) (F : ℕ → Kernel) : ℝ :=
  ∑ b ∈ S, (r5Pairs H N R b 1 1 α (w b) (F b)).re

def PartBound (ε : ℝ) (F : Term) : Prop :=
  ∀ p : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → ∀ (M N : ℕ) (B α : Wang2.Pack.Weight),
      Rect H M N x B α → ∀ Q R A K : ℕ, Params ε H M N Q R A K →
      ∀ (S : Finset ℕ) (w : Rows), Family H Q R x S w →
      |part H N R α S w (F x.J M)| ≤ r4V0 H M N Q 1 p

def GoodBound (ε : ℝ) : Prop :=
  ∀ p : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → ∀ (M N : ℕ) (B α : Wang2.Pack.Weight),
      Rect H M N x B α → ∀ Q R A K : ℕ, Params ε H M N Q R A K →
      ∀ (S : Finset ℕ) (w : Rows), Family H Q R x S w → Selected H R A K x S w →
      part H N R α S w (BB.Move.goodJJ x.J M) ≤ r4V0 H M N Q 1 p

end MR
end
