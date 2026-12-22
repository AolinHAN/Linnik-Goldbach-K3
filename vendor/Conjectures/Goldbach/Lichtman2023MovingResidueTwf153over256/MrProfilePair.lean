import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSpecDefs
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrProfileScaleDefs

/- Adapted from Goldbach-Proofs (ProfilePair,
PortWangSieveSbbSameBandPairLowerPremise, Apache-2.0). -/

/-! Arithmetic and scale conditions when two odd squarefree factors are split
at their common divisor. -/
open Finset BB.Second MR.First
noncomputable section
namespace MR.Profile

variable {H A F C K : ℕ} {B U₀ : ℝ}

theorem pair_lengths (hH : 100 ≤ H) (h : Scales H A F C K B U₀) :
    8*C ≤ H^3 ∧ ⌈10^10*(C:ℝ)/B⌉₊ ≤ H^10 ∧
      ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊ ≤ H^10 := by
  have h₀ : 100 ≤ (H:ℝ) := by exact_mod_cast hH
  have h₁ : 1 ≤ (H:ℝ) := by linarith
  have hb := h.bp
  have hk : (K:ℝ) ≤ H := by exact_mod_cast h.kh
  have hc : (C:ℝ) ≤ H := by exact_mod_cast h.ch
  refine ⟨?_, Nat.ceil_le.mpr ?_, Nat.ceil_le.mpr ?_⟩
  · calc
      8*C ≤ H*H := Nat.mul_le_mul (by omega) h.ch
      _ = H^2 := by ring
      _ ≤ H^3 := Nat.pow_le_pow_right (by omega) (by decide)
  · have hten : (10:ℝ)^10 ≤ (H:ℝ)^5 := by
      calc
        _ = (100:ℝ)^5 := by norm_num
        _ ≤ _ := by gcongr
    rw [Nat.cast_pow]
    calc
      _ ≤ 10^10*(C:ℝ)*H := by
        rw [div_le_iff₀ hb,mul_assoc (10^10*(C:ℝ))]
        exact le_mul_of_one_le_right (by positivity) h.xb
      _ ≤ (H:ℝ)^5*H*H := by gcongr
      _ = (H:ℝ)^7 := by ring
      _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)
  · rw [Nat.cast_pow]
    have he : (H:ℝ)^(1/10^9:ℝ) ≤ H :=
      (Real.rpow_le_rpow_of_exponent_le h₁
        (show (1/10^9:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
    calc
      _ ≤ (H:ℝ)*H := by gcongr
      _ = (H:ℝ)^2 := by ring
      _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)

theorem PacketData.of_pair {γ a b e u J : ℕ} (hH : 100 ≤ H)
    (h : Scales H A F C K B U₀) (hg : 0 < γ) (hh : Odd (γ*a*b))
    (hc : A.Coprime (γ*a*b)) (hab : a.Coprime b) (hag : a.Coprime γ)
    (hsq : Squarefree a)
    (ha : K ≤ γ*a) (ha' : γ*a ≤ 2*K) (hb : K ≤ γ*b) (hb' : γ*b ≤ 2*K)
    (he : e ∈ Icc 1 (8*C)) (hu : u ∈ Icc 1 (8*C))
    (hcop : (e*u).Coprime (γ*a*b)) (hj : J ∈ a.divisors) :
    PacketData H A F ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊ γ a b e u J (a/J) (γ*b*J)
      ⌈10^10*(C:ℝ)/B⌉₊ B C K U₀ := by
  have hd := (Nat.mem_divisors.mp hj).1
  have hj' := Nat.pos_of_mem_divisors hj
  have hr : a/J*J = a := Nat.div_mul_cancel hd
  have hp : a/J*(γ*b*J) = γ*a*b := by
    calc
      _ = γ*(a/J*J)*b := by ring
      _ = _ := by rw [hr]
  have hodd : Odd (a/J*(γ*b*J)) := hp.symm ▸ hh
  have hdiv : a/J ∣ a := Nat.div_dvd_of_dvd hd
  have hrc : (a/J).Coprime (γ*b*J) :=
    (((hag.mul_right hab).of_dvd_left hdiv).mul_right
      (Nat.coprime_of_squarefree_mul (by rw [hr]; exact hsq)))
  have hrecp : (a/J).Coprime e := by
    rw [←hp] at hcop
    exact (Nat.coprime_mul_iff_left.mp (hcop.coprime_mul_right.symm)).1
  have hl : ((γ*a*b:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ) := by
    refine le_trans ?_ h.level
    have hbb : b ≤ 2*K := (Nat.le_mul_of_pos_left _ hg).trans hb'
    rw [sq]
    exact_mod_cast Nat.mul_le_mul ha' hbb
  refine ⟨h.lp,h.lh,h.fp,h.fh,?_,?_,(mem_Icc.mp he).1,
    (mem_Icc.mp he).2.trans (pair_lengths hH h).1,(mem_Icc.mp hu).1,hj',hg,h.bp,
    h.bk,?_,?_,h.lo,h.hi,(Nat.odd_mul.mp hodd).1,(Nat.odd_mul.mp hodd).2,
    hrc,by rwa [hp],hrecp,by rwa [hp],hr,rfl,?_,?_,?_,?_,h.eb,h.xb,h.u₀,h.mh,Nat.le_ceil _⟩
  · exact_mod_cast h.kp
  · exact_mod_cast h.kh
  · exact_mod_cast h.cp
  · exact_mod_cast h.ch.trans (Nat.le_self_pow (by decide : 3 ≠ 0) H)
  · exact_mod_cast ha
  · exact_mod_cast ha'
  · exact_mod_cast hb
  · exact_mod_cast hb'

theorem pair_scale {H A F C K d d' : ℕ} {B U₀ : ℝ} (hH : 100 ≤ H)
    (hSc : Scales H A F C K B U₀)
    (hd : K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ A.Coprime d ∧ Squarefree d)
    (hd' : K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ A.Coprime d' ∧ Squarefree d') :
    let M := ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊
    ∃ γ a b Ymax : ℕ, γ = d.gcd d' ∧ γ*a = d ∧ γ*b = d' ∧
      Ymax = ⌈10^10*(C:ℝ)/B⌉₊ ∧
      0 < γ ∧ 0 < a ∧ 0 < b ∧ 0 < A ∧ 0 < F ∧ 0 < B ∧ 0 < (C:ℝ) ∧ 0 < (K:ℝ) ∧
      a.Coprime b ∧ a.Coprime γ ∧ Squarefree a ∧
      A ≤ H ∧ a ≤ H ∧ 8*C ≤ H^10 ∧ Ymax ≤ H^10 ∧ M ≤ H^10 ∧
      8*(C:ℝ) ≤ (↑(8*C:ℕ):ℝ) ∧ 10^10*(C:ℝ)/B ≤ Ymax ∧
      (∀ e ∈ Icc 1 (8*C), ∀ u ∈ Icc 1 (8*C), Nat.Coprime (e*u) (γ*a*b) →
        vPart e u A ≤ F → u ≤ M → ∀ J ∈ a.divisors,
          PacketData H A F M γ a b e u J (a/J) (γ*b*J) Ymax B C K U₀) := by
  let γ := d.gcd d'
  let a := d / γ
  let b := d' / γ
  have hg : 0 < γ := Nat.gcd_pos_of_pos_left d' (hSc.kp.trans_le hd.1)
  have ha : γ*a = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d d')
  have hb : γ*b = d' := Nat.mul_div_cancel' (Nat.gcd_dvd_right d d')
  have had : a ∣ d := ⟨γ,by rw [mul_comm,ha]⟩
  have hbd : b ∣ d' := ⟨γ,by rw [mul_comm,hb]⟩
  have hγa : a.Coprime γ :=
    (Nat.coprime_of_squarefree_mul (show Squarefree (γ*a) from ha.symm ▸ hd.2.2.2.2)).symm
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hsq : Squarefree a := Squarefree.squarefree_of_dvd had hd.2.2.2.2
  have hodd : Odd (γ*a*b) := by
    rw [ha]
    exact hd.2.2.1.mul (hd'.2.2.1.of_dvd_nat hbd)
  have hcop : A.Coprime (γ*a*b) := by
    rw [ha]
    exact hd.2.2.2.1.mul_right (hd'.2.2.2.1.of_dvd_right hbd)
  have hm : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have hL : (2*K)^2 ≤ H := by
    have h := hSc.level.trans ((Real.rpow_le_rpow_of_exponent_le hm
      (show (1/2:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
    exact_mod_cast h
  have hdp := hSc.kp.trans_le hd.1
  have hdp' := hSc.kp.trans_le hd'.1
  have haH : a ≤ H :=
    (Nat.le_of_dvd hdp had).trans (hd.2.1.trans
      ((Nat.le_self_pow (by decide : 2 ≠ 0) (2*K)).trans hL))
  obtain ⟨hc,hy,hm'⟩ := pair_lengths hH hSc
  dsimp only
  refine ⟨γ, a, b, ⌈10^10*(C:ℝ)/B⌉₊,rfl,ha,hb,rfl,hg,Nat.pos_of_dvd_of_pos had hdp,
    Nat.pos_of_dvd_of_pos hbd hdp',hSc.lp,hSc.fp,hSc.bp,?_,?_,hab,hγa,hsq,hSc.lh,haH,
    hc.trans (Nat.pow_le_pow_right (by omega) (by decide)),hy,hm',?_,Nat.le_ceil _,?_⟩
  · exact_mod_cast hSc.cp
  · exact_mod_cast hSc.kp
  · exact_mod_cast (le_refl (8*C))
  · intro e he u hu heu _ _ J hJ
    exact PacketData.of_pair hH hSc hg hodd hcop hab hγa hsq
      (by rw [ha]; exact hd.1) (by rw [ha]; exact hd.2.1)
      (by rw [hb]; exact hd'.1) (by rw [hb]; exact hd'.2.1) he hu heu hJ

end MR.Profile
end
