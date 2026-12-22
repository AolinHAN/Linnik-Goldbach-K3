import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.HBTheta

/- Local change for Appendix A. Restrict the action to one congruence class.
Use a predicate P on the shells in place of a triply well-factorable input. -/

/-! A moving residue, its finite congruence representative and a separate unit gate. -/
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (Weight save clean)
open scoped Classical
namespace MR

def Supported (R : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, |f n| ≤ 1 ∧ ((n = 0 ∨ R < (n : ℝ)) → f n = 0)

structure Shell where
  a : ℤ
  J : ℕ
  lo : ℕ
  hi : ℕ
  D : ℝ
  lam : ℕ → ℝ
  modulus : ℕ
  residue : ℕ

def Shell.L (x : Shell) := x.a.natAbs
def Shell.W (x : Shell) := 2 * x.L

structure Site (ε : ℝ) (H : ℕ) (x : Shell) : Prop where
  pos : 0 < ε
  small : ε < 1 / 10
  big : 8 ≤ H
  low : H / 4 ≤ x.lo
  high : x.hi ≤ H / 2
  live : x.lo < x.hi
  ne : x.a ≠ 0
  size : (x.L : ℝ) ≤ (H : ℝ) ^ (1 + 0.30 * ε)
  gate : x.W ≤ H^2
  jp : 0 < x.J
  rep : ∀ q : ℕ, 0 < q → q ≤ H^10 → (x.J : ℤ) ≡ x.a [ZMOD (q : ℤ)]
  unit : ∀ q : ℕ, 0 < q → q ≤ H^10 → (x.J.Coprime q ↔ x.L.Coprime q)
  level : 1 ≤ x.D
  cap : x.D ≤ (H : ℝ) ^ (0.598 : ℝ)
  le : x.D ≤ H
  bound : Supported x.D x.lam

def threshold (H : ℕ) := ⌊(H : ℝ) ^ (0.499 : ℝ)⌋₊

def mods (H : ℕ) (x : Shell) :=
  (Ioc (threshold H) ⌊x.D⌋₊).filter fun q => q.Coprime x.L

def centered (H J q : ℕ) (F : Weight) : ℝ :=
  ∑ n ∈ (Ico 1 H).filter Odd, F n * hbKernel J q n

def rawAction (H : ℕ) (x : Shell) (F : Weight) : ℝ :=
  ∑ q ∈ mods H x, x.lam q * centered H x.J q F

def Shell.inClass (x : Shell) (n : ℕ) := n % x.modulus = x.residue % x.modulus

def action (H : ℕ) (x : Shell) (F : Weight) : ℝ :=
  rawAction H x (Wang2.Pack.keep x.inClass F)

def probe (H : ℕ) (x : Shell) (F : Weight) : ℝ :=
  action H x (BB.Blocks.cut x.lo x.hi F)

def top : ℝ := 334/1000
def high (H : ℕ) := ⌊(H:ℝ)^top⌋₊
def big (H W : ℕ) := BB.Blocks.smooth W (high H) H
def centralLeaf (H W : ℕ) (i : BB.Blocks.Kind) :=
  BB.Blocks.smooth W (BB.Blocks.low H) (high H) (BB.Blocks.basic i)
def ShortRest (H : ℕ) (V : Weight) : Prop :=
  ∀ v : ℕ, V v ≠ 0 → v ≤ high H → R6Up H v (100/1000)

def ShellBound (ε : ℝ) (P : ℕ → Shell → Prop) : Prop :=
  ∀ p : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → P H x →
      |probe H x (clean x.W ArithmeticFunction.vonMangoldt)| ≤ save H p

def SingleBound (ε : ℝ) (P : ℕ → Shell → Prop) : Prop :=
  ∀ p : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → P H x →
    ∀ A V : Weight, R3Increasing A → BB.Blocks.Tame H 5 4 V → Wang2.Pack.Unit x.W V →
    Wang2.Pack.Capped H (125/1000) V → ∀ a b : ℕ,
      |probe H x (BB.Blocks.smooth x.W a b A * V)| ≤ save H p

def WideBound (ε : ℝ) (P : ℕ → Shell → Prop) : Prop :=
  ∀ p : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → P H x →
    ∀ A B V : Weight, R3Increasing A → R3Increasing B →
    BB.Blocks.Tame H 1 0 A → BB.Blocks.Tame H 1 0 B → BB.Blocks.Tame H 5 4 V →
    Wang2.Pack.Unit x.W V → ShortRest H V →
      |probe H x (big H x.W A * big H x.W B * V)| ≤ save H p

def MidBound (ε : ℝ) (P : ℕ → Shell → Prop) : Prop :=
  ∀ p : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ x : Shell, Site ε H x → P H x →
    ∀ (i : BB.Blocks.Kind) (V : Weight), BB.Blocks.Tame H 5 4 V →
      |probe H x (centralLeaf H x.W i * V)| ≤ save H p

end MR
end
