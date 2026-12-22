import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.DualAmplitude
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.DualKernel

/- SecondPacket -/
section

/-! Signed packets for the last complete sum and its nonzero truncation. -/

open Finset
noncomputable section
namespace BB.Second

def packet (r s d e L F M Y : ℕ) (σ : ℤ) (J : Finset ℤ)
    (W : ℕ → ℤ → ℤ → ℤ → ℤ → ℂ) : ℂ :=
  ∑ f ∈ Icc 1 F, ∑ m ∈ nz M, ∑ j ∈ J,
    ∑ y ∈ nz Y with r.Coprime (s*y.natAbs),
      ∑' k : ℤ, phase r (Int.sign y*k) ((d:ℤ)*j*e) *
        dualKernel r s y (σ*L*f*m) k * W f m j y k

def packetFin (r s d e L F M Y K : ℕ) (σ : ℤ) (J : Finset ℤ)
    (W : ℕ → ℤ → ℤ → ℤ → ℤ → ℂ) : ℂ :=
  ∑ f ∈ Icc 1 F, ∑ m ∈ nz M, ∑ j ∈ J,
    ∑ y ∈ nz Y with r.Coprime (s*y.natAbs),
      ∑ k ∈ nz K, phase r (Int.sign y*k) ((d:ℤ)*j*e) *
        dualKernel r s y (σ*L*f*m) k * W f m j y k

def packetJ (r Jmax : ℕ) : Finset ℤ :=
  (Icc (-(Jmax:ℤ)) Jmax).filter fun j => r.Coprime j.natAbs

end BB.Second
end

end

/- SecondSample -/
section

/-! Sampling the smooth profile and the size of the frequency truncation. -/

noncomputable section
namespace BB.Second

def packetSample (w g G₁ G₂ : ℝ → ℂ) (B C K F : ℝ) (A γ a b e u J r s : ℕ) (σ : ℤ)
    (f : ℕ) (m j y k : ℤ) : ℂ :=
  BB.Profile.profile w g G₁ G₂ (b/(a:ℝ)) ((σ:ℝ)*A*F*B*K/(C^2*γ*b))
    (y/(C/(B*u*J))) (j*B/r) ((k:ℝ)*J*B/(((r*s:ℕ):ℝ)*e))
    ((m:ℝ)*u/K) ((f:ℝ)*vPart e u A/F)

def packetCut (H r s e J : ℕ) (B : ℝ) : ℕ :=
  ⌈(H:ℝ)^(1/10^9:ℝ) * (((r*s:ℕ):ℝ)*e/((J:ℝ)*B))⌉₊

end BB.Second
end

end
