import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondPacketCost

/-!
Adapted from Goldbach-Proofs, SecondPacketCost.lean (Apache-2.0).
Only the indicated bounds are needed to price zero and omitted frequencies.
In particular no lower bound on the rescaled length is required.
-/
open Finset
noncomputable section
namespace MR.Second
open BB.Second

variable {H A F M γ e u r s Ymax : ℕ} {B K : ℝ}

private lemma progression_price (hH : 1 ≤ (H:ℝ))
    (hr₀ : 0 < r) (hs₀ : 0 < s) (he₀ : 0 < e)
    (hB : 0 < B) (hbs : B ≤ s) (hlevel : ((r*s:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ))
    (T : ℕ) :
    B^2 / e * (packetJ r (BB.Profile.clip T (B/r))).card / ((r*s:ℕ):ℝ) ≤
      10^13 * (H:ℝ)^(1/4:ℝ) * Real.sqrt B := by
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast hr₀
  have hs : 1 ≤ (s:ℝ) := by exact_mod_cast hs₀
  have he : 1 ≤ (e:ℝ) := by exact_mod_cast he₀
  have hq : 0 < ((r*s:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hr₀ hs₀
  have hls : (s:ℝ) ≤ ((r*s:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact le_mul_of_one_le_left (by positivity) hr
  have hb : Real.sqrt B ≤ (H:ℝ)^(1/4:ℝ) := by
    apply (Real.sqrt_le_sqrt ((hbs.trans hls).trans hlevel)).trans_eq
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hb' : Real.sqrt B ≤ s := (Real.sqrt_le_sqrt hbs).trans (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  have hhh : 1 ≤ (H:ℝ)^(1/4:ℝ) := Real.one_le_rpow hH (by norm_num)
  let N := (packetJ r (BB.Profile.clip T (B/r))).card
  have h₁ : (r:ℝ)*B ≤ (H:ℝ)^(1/4:ℝ)*Real.sqrt B*((r*s:ℕ):ℝ) := by
    calc
      _ = Real.sqrt B * Real.sqrt B * r := by rw [Real.mul_self_sqrt hB.le, mul_comm]
      _ ≤ (s:ℝ) * Real.sqrt B * r := by gcongr
      _ = 1 * Real.sqrt B * ((r*s:ℕ):ℝ) := by rw [Nat.cast_mul];ring
      _ ≤ _ := by gcongr
  have h₂ : B*B ≤ (H:ℝ)^(1/4:ℝ)*Real.sqrt B*((r*s:ℕ):ℝ) := by
    calc
      _ = Real.sqrt B * Real.sqrt B * B := by rw [Real.mul_self_sqrt hB.le]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hb (by positivity)) (hbs.trans hls)
        hB.le (by positivity)
  rw [div_le_iff₀ hq]
  calc
    _ ≤ B^2 * N := mul_le_mul_of_nonneg_right (div_le_self (by positivity) he) (by positivity)
    _ = ((N:ℝ)*B)*B := by ring
    _ ≤ (2*10^12*r+B)*B := mul_le_mul_of_nonneg_right (packetJ_small hr₀ hB T) hB.le
    _ ≤ _ := by linarith only [h₁,h₂,show (0:ℝ) ≤ B*B by positivity]

private lemma tail_to_zero {q y : ℕ} {δ : ℝ} (hH : 1 ≤ (H:ℝ)) (hδ : 0 < δ)
    (hq : q ≤ H) (hq' : 0 < q) (hy : y ≤ H^10) :
    (y:ℝ) / (H:ℝ)^100 ≤ (H:ℝ)^δ / q := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (H:ℝ)^10 * H := by
      exact mul_le_mul (by exact_mod_cast hy) (by exact_mod_cast hq) (by positivity)
        (by positivity)
    _ = (H:ℝ)^11 := by ring
    _ ≤ (H:ℝ)^100 := pow_le_pow_right₀ hH (by decide)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hH hδ.le)

private lemma cost_aux {x p E d m f T q y : ℝ}
    (hx : 0 ≤ x) (hp : 0 ≤ p) (hE : 0 ≤ E) (hm : 0 ≤ m) (hf : 0 ≤ f) (hT : 0 ≤ T)
    (hy : y ≤ p/q) (hd : x*T/q ≤ d) :
    x * (p*E*T*f*m/q + 4*f*m*T*y*E) ≤ 5 * p * E * f * m * d := by
  calc
    _ ≤ x * (p*E*T*f*m/q + 4*f*m*T*(p/q)*E) := by gcongr
    _ = 5 * p * E * f * m * (x*T/q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

theorem packet_expense (hH : 1 ≤ (H:ℝ)) (hg : 0 < γ)
    (he₀ : 0 < e) (hu : 0 < u) (hr₀ : 0 < r) (hs₀ : 0 < s)
    (hB : 0 < B) (hbs : B ≤ s) (hk : 0 ≤ K)
    (hlevel : ((r*s:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ)) (hl : r*s ≤ H)
    (hM : (M:ℝ) ≤ 2*(H:ℝ)^(1/10^9:ℝ)*K)
    (hY : Ymax ≤ H^10) {R : ℝ} (hR : 0 ≤ R) (T : ℕ) :
    let N := (packetJ r (BB.Profile.clip T (B/r))).card
    let f := (↑(F / vPart e u A:ℕ):ℝ)
    let m := (↑(M / u:ℕ):ℝ)
    B^2 / e * ((H:ℝ)^(1/100000:ℝ)*R*N*f*m/((r*s:ℕ):ℝ) +
      4*f*m*N*Ymax*(R/(H:ℝ)^100)) ≤
      10^14 * (H:ℝ)^(1/4+1/20000:ℝ) * R * F * K * Real.sqrt B *
        Real.sqrt γ / (vPart e u A:ℝ) := by
  intro N f m
  have hγ : 1 ≤ Real.sqrt (γ:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hg)
  have hv := vPart_pos he₀ hu A
  have hf : f ≤ F / (vPart e u A:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    unfold f
    exact_mod_cast Nat.div_mul_le_self F (vPart e u A)
  have hm : m ≤ 2*(H:ℝ)^(1/10^9:ℝ)*K := by
    exact (Nat.cast_le.mpr (Nat.div_le_self M u)).trans hM
  have hy := tail_to_zero hH (show (0:ℝ)<1/100000 by norm_num)
    hl (Nat.mul_pos hr₀ hs₀) hY
  have hp : (H:ℝ)^(1/100000:ℝ)*(H:ℝ)^(1/10^9:ℝ)*(H:ℝ)^(1/4:ℝ) ≤
      (H:ℝ)^(1/4+1/20000:ℝ) := by
    rw [← Real.rpow_add (by positivity),← Real.rpow_add (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  calc
    _ = B^2/e * ((H:ℝ)^(1/100000:ℝ)*R*N*f*m/((r*s:ℕ):ℝ) +
        4*f*m*N*(Ymax/(H:ℝ)^100)*R) := by ring
    _ ≤ 5*(H:ℝ)^(1/100000:ℝ)*R*f*m*(10^13*(H:ℝ)^(1/4:ℝ)*Real.sqrt B) :=
      cost_aux (by positivity) (by positivity) hR (by unfold m; positivity)
        (by unfold f; positivity) (by positivity) hy (progression_price hH hr₀ hs₀ he₀ hB hbs hlevel T)
    _ ≤ 5*(H:ℝ)^(1/100000:ℝ)*R*(F/(vPart e u A:ℝ))*(2*(H:ℝ)^(1/10^9:ℝ)*K)*
        (10^13*(H:ℝ)^(1/4:ℝ)*Real.sqrt B) := by gcongr
    _ = 10^14*((H:ℝ)^(1/100000:ℝ)*(H:ℝ)^(1/10^9:ℝ)*(H:ℝ)^(1/4:ℝ)) *
        R * F * K * Real.sqrt B * 1 / (vPart e u A:ℝ) := by ring
    _ ≤ _ := by gcongr

end MR.Second
end
