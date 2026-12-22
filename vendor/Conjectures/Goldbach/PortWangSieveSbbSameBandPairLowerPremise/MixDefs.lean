import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.FirstPoisson
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.FirstLarge
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondCore

/- MixDefs -/
section

/-! The mixed term, keeping the first nonzero frequency and setting
the second one to zero. Neither the factor C/K nor the Fourier value at
zero of the second test is included in these definitions. -/

open Finset BB.Second
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.First

def Wc (C K c : ℕ) (m : ℤ) : ℂ :=
  w ((c:ℝ)/C) * 𝓕 (g₀ : ℝ → ℂ) ((m:ℝ)*C/(K*c)) / (c:ℂ)

def mixInner (L K : ℕ) (t : ℤ) (v B : ℝ) (f c d : ℕ) (m : ℤ) : ℂ :=
  if hc : c ≠ 0 then
    letI : NeZero c := ⟨hc⟩
    ∑ x : (ZMod c)ˣ, ZMod.stdAddChar ((m:ZMod c) * x.val) *
      hSum (Separate.test (v*((d:ℝ)/K))) B ((L:ℤ)*t*f) c x d
  else 0

def mixOpen (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d d' M₀ : ℕ) : ℂ :=
  ∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C),
    if c.Coprime d ∧ c.Coprime d' then
      ∑ m ∈ nz M₀, Wc C K c m * mixInner L K t v B f c d m
    else 0

def mixKlo (d c : ℕ) (m n : ℤ) : ℂ :=
  if hc : c ≠ 0 then
    letI : NeZero c := ⟨hc⟩
    ∑ x : (ZMod c)ˣ, ZMod.stdAddChar ((m:ZMod c) * x.val) *
      Second.phase c n ((x.val.val:ℤ)*d)
  else 0

def mixHat (K : ℕ) (v B : ℝ) (d : ℕ) (h : ℤ) : ℂ :=
  𝓕 (Separate.test (v*((d:ℝ)/K)) : ℝ → ℂ) ((h:ℝ)/B)

def mixCut (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d d' M₀ Y₀ : ℕ) : ℂ :=
  ∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C),
    if c.Coprime d ∧ c.Coprime d' then
      ∑ m ∈ nz M₀, Wc C K c m * ∑ h ∈ nz Y₀,
        mixHat K v B d h * mixKlo d c m ((L:ℤ)*t*f*h)
    else 0

def mixLine (C K d s : ℕ) (m n : ℤ) : ℂ :=
  ∑ y ∈ Icc 1 (8*C),
    if (s*y).Coprime d then Wc C K (s*y) m * mixKlo d (s*y) m n else 0

def mixCoeff (F K Y₀ d : ℕ) (v B : ℝ) (σ : ℤ) (n : ℕ) : ℂ :=
  ∑ z ∈ ((Icc 1 F) ×ˢ (Icc 1 Y₀)).filter (fun z => z.1*z.2 = n),
    mixHat K v B d (σ*z.2)

def mixPiece (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d s M₀ Y₀ : ℕ) (τ σ : ℤ) : ℂ :=
  ∑ m ∈ Icc 1 M₀, ∑ n ∈ Icc 1 (F*Y₀),
    mixCoeff F K Y₀ d v B σ n * mixLine C K d s (τ*m) ((L:ℤ)*t*σ*n)

def mixDir (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d s M₀ Y₀ : ℕ) : ℂ :=
  ∑ f ∈ Icc 1 F, ∑ m ∈ nz M₀, ∑ h ∈ nz Y₀,
    mixHat K v B d h * mixLine C K d s m ((L:ℤ)*t*f*h)

def mixWeight (x μ h : ℝ) : ℂ :=
  w (x * Real.exp (-h)) * 𝓕 (g₀ : ℝ → ℂ) (μ / (x * Real.exp (-h)))

end BB.First

end

end
