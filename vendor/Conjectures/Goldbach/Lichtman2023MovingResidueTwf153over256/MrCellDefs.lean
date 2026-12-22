import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrDefs
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSpecDefs

/- Local change for Appendix A. Pass the condition P to the medium estimate. -/

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter FIGold
open Wang2.Pack (Weight save)
open JointTenth.Variance (Physical Budget Scale Mixed)
open scoped Classical
namespace MR

structure Rect (H M N : ℕ) (x : Shell) (B α : Weight) : Prop where
  phys : Physical H 2 M N B α
  ml : H ≤ 10000000*M*N
  nlo : 0.024 ≤ r6Log H N
  nhi : r6Log H N ≤ 0.334
  short : Wang2.Pack.Unit x.W α
  bound : ∀ n, |α n| ≤ Real.log H

def MediumBound (ε : ℝ) (P : ℕ → Shell → Prop) : Prop :=
  ∀ p : ℕ, ∃ u : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → P H x → ∀ (M N : ℕ) (B α : Weight),
      Rect H M N x B α → Budget 1 u H N α → |action H x (α * B)| ≤ save H p

abbrev Right := ℕ → ℕ → ℂ
abbrev Rows := ℕ → Right

structure Params (ε : ℝ) (H M N Q R A K : ℕ) : Prop where
  fit : Rates.Fit ε H M N Q R A K
  scale : Scale H N Q 1 R
  mixed : Mixed H M Q 1 R
  total : ((Q*R:ℕ):ℝ) ≤ (H:ℝ)^(0.598:ℝ)

structure Family (H Q R : ℕ) (x : Shell) (S : Finset ℕ) (w : Rows) : Prop where
  band : ∀ b ∈ S, b ∈ Ico Q (2*Q)
  unit : ∀ b ∈ S, x.J.Coprime b
  right : ∀ b ∈ S, RightUnits x.J (w b)
  size : ∀ b ∈ S, ∀ r ∈ r4Rs H R, ‖w b 1 r‖ ≤ (r.divisors.card : ℝ)

def Split (H R A K : ℕ) (x : Shell) (ell : Right) : Prop :=
  ∃ y : BB.Rates.Shape H 0 R A K ell,
    (∀ n, y.b n ≠ 0 → Squarefree n) ∧
    (∀ n, y.b n ≠ 0 → x.L.Coprime n) ∧
    (∀ n, y.a n ≠ 0 → x.L.Coprime n)

def Selected (H R A K : ℕ) (x : Shell) (S : Finset ℕ) (w : Rows) : Prop :=
  ∃ I : Finset (ℕ × ℕ), ∃ pick : ℕ → ℕ × ℕ, ∃ z : ℕ × ℕ → Right,
    (I.card:ℝ) ≤ (H : ℝ)^(0.000002 : ℝ) ∧
    (∀ b ∈ S, pick b ∈ I) ∧ (∀ b ∈ S, w b = z (pick b)) ∧
    (∀ i ∈ I, Split H R A K x (z i))

def cellCost (H R : ℕ) (S : Finset ℕ) (w : Rows) (p : ℕ → ℝ) : ℝ :=
  ∑ b ∈ S, (b.divisors.card : ℝ)^2 *
    ‖∑ r ∈ r4Rs H R, w b 1 r * (p (b*r) : ℂ)‖

def CellBound (ε : ℝ) : Prop :=
  ∀ p : ℕ, ∃ u : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → ∀ (M N : ℕ) (B α : Weight),
      Rect H M N x B α → Budget 1 u H N α →
      ∀ Q R A K : ℕ, Params ε H M N Q R A K →
      ∀ (S : Finset ℕ) (w : Rows), Family H Q R x S w → Selected H R A K x S w →
      cellCost H R S w (fun q => centered H x.J q (α * B)) ≤ save H p

def smoothCost (H M N R : ℕ) (x : Shell) (α : ℕ → ℝ) (S : Finset ℕ) (w : Rows) : ℝ :=
  ∑ b ∈ S, BB.Move.moveSmoothBlock H x.J M N R b 1 1 α (w b)

def SmoothBound (ε : ℝ) : Prop :=
  ∀ p : ℕ, ∃ u : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → ∀ (M N : ℕ) (B α : Weight),
      Rect H M N x B α → Budget 1 u H N α →
      ∀ Q R A K : ℕ, Params ε H M N Q R A K →
      ∀ (S : Finset ℕ) (w : Rows), Family H Q R x S w → Selected H R A K x S w →
      smoothCost H M N R x α S w ≤ r4V0 H M N Q 1 p

end MR
end
