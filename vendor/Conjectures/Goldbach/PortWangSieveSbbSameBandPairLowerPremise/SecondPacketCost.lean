import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondSample
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondCore
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.DualZero
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileScales

/- SecondPacketTail -/
section

/-! Separating the zero frequency and bounding the contribution above the cutoff. -/

open Finset Filter Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace BB.Second

lemma phase_norm (q : ℕ) (n d : ℤ) : ‖phase q n d‖ = 1 := by
  by_cases hq : q = 0
  · simp [phase,hq]
  let : NeZero q := ⟨hq⟩
  rw [phase_eq, AddChar.norm_apply]

lemma phase_zero (q : ℕ) (d : ℤ) : phase q 0 d = 1 := by
  by_cases hq : q = 0
  · simp [phase,hq]
  let : NeZero q := ⟨hq⟩
  simp [phase_eq]

lemma dualKernel_le_one {r : ℕ} (hr : 0 < r) (s : ℕ) (y n k : ℤ) :
    ‖dualKernel r s y n k‖ ≤ 1 := by
  have trivial_norm (q : ℕ) [NeZero q] (m n : ZMod q) :
      ‖kloostermanSum q m n‖ ≤ (q:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [AddChar.norm_apply, sum_const, card_univ, ZMod.card_units_eq_totient,
      nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.totient_le q
  unfold dualKernel
  split
  · next h =>
    let : NeZero (s*y.natAbs) := ⟨h.2⟩
    rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
    refine div_le_one_of_le₀ ((trivial_norm _ _ _).trans ?_) (by positivity)
    rw [← Nat.cast_mul]
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left s hr)
  · simp

private lemma sum_freq_error {K : ℕ} {E : ℝ} (A w : ℤ → ℂ)
    (hA : ∀ k, ‖A k‖ ≤ 1)
    (ht : Summable (fun k : ℤ => if k.natAbs ≤ K then (0:ℝ) else ‖w k‖))
    (he : (∑' k : ℤ, if k.natAbs ≤ K then (0:ℝ) else ‖w k‖) ≤ E) :
    ‖(∑' k : ℤ, A k * w k) - (∑ k ∈ nz K, A k * w k) - A 0 * w 0‖ ≤ E := by
  let T : ℤ → ℂ := fun k => if k.natAbs ≤ K then 0 else A k * w k
  let S : ℤ → ℂ := fun k => if k.natAbs ≤ K then A k * w k else 0
  have hT : ∀ k : ℤ, ‖T k‖ ≤ if k.natAbs ≤ K then (0:ℝ) else ‖w k‖ := by
    intro k
    unfold T
    split
    · simp
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hA k)
  have hs : ∀ k ∉ Icc (-(K:ℤ)) K, S k = 0 := by
    intro k hk
    rw [mem_Icc] at hk
    exact ite_eq_right (by omega)
  have ht' : Summable T := Summable.of_norm_bounded ht hT
  have hs' : Summable S := summable_of_ne_finset_zero hs
  have hsum : (∑' k : ℤ, S k) = (∑ k ∈ nz K, A k * w k) + A 0 * w 0 := by
    rw [tsum_eq_sum hs, nz, sum_erase_add _ _ (by simp)]
    exact sum_congr rfl (fun i hi => ite_eq_left (by rw [mem_Icc] at hi; omega))
  have heq : (∑' k : ℤ, A k * w k) = ∑' k : ℤ, (S k + T k) := by
    refine tsum_congr fun k => ?_
    simp only [S,T]
    split <;> simp
  rw [heq,hs'.tsum_add ht',hsum,show ∀ a b c : ℂ, a + b + c - a - b = c by intros; ring]
  exact (norm_tsum_le_tsum_norm ht'.norm).trans ((ht'.norm.tsum_le_tsum hT ht).trans he)

private lemma nz_card_real (n : ℕ) : ((nz n).card:ℝ) = 2*n := by
  simpa [sum_const, nsmul_eq_mul, Nat.card_Ioc] using nz_abs_sum n (fun _ => (1:ℝ))

private lemma row_card {S : Finset ℤ} {Y : ℕ} {C : ℝ} (h : S ⊆ nz Y) (hC : 0 ≤ C) :
    (∑ _y ∈ S, C) ≤ (2*Y:ℝ)*C := by
  rw [sum_const,nsmul_eq_mul, ← nz_card_real]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card h)) hC

theorem packet_tail {r s d e L F M Y K : ℕ} {σ : ℤ} {J : Finset ℤ} {E : ℝ}
    (hr : 0 < r) (hE : 0 ≤ E) (W : ℕ → ℤ → ℤ → ℤ → ℤ → ℂ)
    (ht : ∀ f ∈ Icc 1 F, ∀ m ∈ nz M, ∀ j ∈ J, ∀ y ∈ nz Y,
      r.Coprime (s*y.natAbs) →
      Summable (fun k : ℤ => if k.natAbs ≤ K then (0:ℝ) else ‖W f m j y k‖) ∧
      (∑' k : ℤ, if k.natAbs ≤ K then (0:ℝ) else ‖W f m j y k‖) ≤ E) :
    ‖packet r s d e L F M Y σ J W - packetFin r s d e L F M Y K σ J W -
      (∑ f ∈ Icc 1 F, ∑ m ∈ nz M, ∑ j ∈ J,
        ∑ y ∈ nz Y with r.Coprime (s*y.natAbs),
          zeroKernel r s y (σ*L*f*m) * W f m j y 0)‖ ≤
      4 * F * M * J.card * Y * E := by
  simp only [packet,packetFin,← sum_sub_distrib]
  calc
    _ ≤ ∑ _f ∈ Icc 1 F, ∑ _m ∈ nz M, ∑ _j ∈ J, (2*Y:ℝ)*E := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun f hf => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
      refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (row_card (filter_subset _ _) hE))
      intro y hy
      obtain ⟨hyn,hyc⟩ := mem_filter.mp hy
      obtain ⟨ht₁, ht₂⟩ := ht f hf m hm j hj y hyn hyc
      let A : ℤ → ℂ := fun k => phase r (Int.sign y*k) ((d:ℤ)*j*e) *
        dualKernel r s y (σ*L*f*m) k
      have hA (k : ℤ) : ‖A k‖ ≤ 1 := by
        rw [show A k = _ from rfl, norm_mul, phase_norm, one_mul]
        exact dualKernel_le_one hr _ _ _ _
      simpa only [A, mul_zero, phase_zero, one_mul,zeroKernel] using
        sum_freq_error A (W f m j y) hA ht₁ ht₂
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,nz_card_real]
      ring

theorem packet_bound (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {r s d e L F M Y K : ℕ} {σ : ℤ} {R E : ℝ},
    0 < r → 0 < L → 0 < s → L.Coprime s → L ≤ H → s ≤ H^10 → F ≤ H^10 →
    M ≤ H^10 → Y ≤ H^10 → |σ| = 1 → 0 ≤ R → 0 ≤ E →
    ∀ J : Finset ℤ, ∀ W : ℕ → ℤ → ℤ → ℤ → ℤ → ℂ,
    (∀ f ∈ Icc 1 F, ∀ m ∈ nz M, ∀ j ∈ J, ∀ y ∈ nz Y,
      r.Coprime (s*y.natAbs) → ‖W f m j y 0‖ ≤ R) →
    (∀ f ∈ Icc 1 F, ∀ m ∈ nz M, ∀ j ∈ J, ∀ y ∈ nz Y,
      r.Coprime (s*y.natAbs) →
      Summable (fun k : ℤ => if k.natAbs ≤ K then (0:ℝ) else ‖W f m j y k‖) ∧
      (∑' k : ℤ, if k.natAbs ≤ K then (0:ℝ) else ‖W f m j y k‖) ≤ E) →
    ‖packet r s d e L F M Y σ J W‖ ≤ ‖packetFin r s d e L F M Y K σ J W‖ +
      (H:ℝ)^δ * R * J.card * F * M / ((r*s:ℕ):ℝ) + 4 * F * M * J.card * Y * E := by
  filter_upwards [zero_pay δ hδ] with H hp
  intro r s d e L F M Y K σ R E hr hL hs hc hLH hS hF hM hY hσ hR hE J W hW ht
  have hz := hp hL hs hc hLH hS hF hM hY hσ hR J (fun f m j y => W f m j y 0) hW
  have htail := packet_tail (d:=d) (e:=e) (L:=L) (σ:=σ) hr hE W ht
  have tri (x y z : ℂ) : ‖x‖ ≤ ‖y‖ + ‖z‖ + ‖x - y - z‖ := by
    calc
      _ = ‖y + z + (x - y - z)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  exact (tri _ _ _).trans (add_le_add (add_le_add_right hz _) htail)

end BB.Second
end

end

/- SecondPacketClip -/
section

/-! The support of the profile keeps the number of progression parameters small. -/

open Finset Filter
open scoped SchwartzMap
noncomputable section
namespace BB.Second

lemma packetJ_small {r : ℕ} {B : ℝ} (hr : 0 < r) (hB : 0 < B) (T : ℕ) :
    ((packetJ r (Profile.clip T (B/r))).card:ℝ) * B ≤ 2 * 10^12 * r + B := by
  let t := Profile.clip T (B/r)
  have hc : ((packetJ r t).card:ℝ) ≤ 2*(t:ℝ)+1 := by
    have h : (packetJ r t).card ≤ (Icc (-(t:ℤ)) t).card := card_filter_le _ _
    rw [Int.card_Icc] at h
    exact_mod_cast (show (packetJ r t).card ≤ 2*t+1 by omega)
  have hle : (t:ℝ)*B ≤ 10^12*r := by
    rw [← div_le_iff₀ (by positivity),mul_div_assoc]
    exact Profile.clip_bound T (div_pos hB (by positivity))
  linarith only [mul_le_mul_of_nonneg_right hc hB.le,hle]

/- Signed-index variant of the support argument in BB.Profile.block_clip
   (ProfileClip, by the contributors to this same proof). -/
private theorem packetJ_clip {r T : ℕ} {B : ℝ} (hr : 0 < r) (hB : 0 < B)
    (X : ℤ → ℂ) (hX : ∀ j : ℤ, 10^12 < |(j:ℝ)*B/r| → X j = 0) :
    (∑ j ∈ packetJ r T, X j) = ∑ j ∈ packetJ r (Profile.clip T (B/r)), X j := by
  have hle : (Profile.clip T (B/r):ℤ) ≤ T := Int.ofNat_le.mpr (min_le_left T _)
  symm
  refine sum_subset ?_ ?_
  · intro j hj
    simp only [packetJ,mem_filter,mem_Icc] at hj ⊢
    exact ⟨by omega,hj.2⟩
  intro j hj hj'
  simp only [packetJ,mem_filter,mem_Icc,Profile.clip] at hj hj'
  apply hX
  have hT₀ : 0 < B/r := by positivity
  rw [mul_div_assoc,abs_mul,abs_of_pos hT₀,← div_lt_iff₀ hT₀]
  apply lt_of_lt_of_le (Nat.lt_floor_add_one _)
  have h₁ : ⌊10^12/(B/r)⌋₊ + 1 ≤ j.natAbs := by omega
  have h₂ : ((⌊10^12/(B/r)⌋₊:ℕ):ℝ) + 1 ≤ (j.natAbs:ℝ) := by exact_mod_cast h₁
  have hc : (j.natAbs:ℝ) = |(j:ℝ)| := by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact h₂.trans_eq hc

theorem packet_clip {r s d e L F M Y K T : ℕ} {σ : ℤ} {B : ℝ}
    (hr : 0 < r) (hB : 0 < B) (W : ℕ → ℤ → ℤ → ℤ → ℤ → ℂ)
    (hW : ∀ (f : ℕ) (m j y k : ℤ), 10^12 < |(j:ℝ)*B/r| → W f m j y k = 0) :
    packet r s d e L F M Y σ (packetJ r T) W =
      packet r s d e L F M Y σ (packetJ r (Profile.clip T (B/r))) W ∧
    packetFin r s d e L F M Y K σ (packetJ r T) W =
      packetFin r s d e L F M Y K σ (packetJ r (Profile.clip T (B/r))) W := by
  constructor
  · unfold packet
    refine sum_congr rfl fun f _ => sum_congr rfl fun m _ => packetJ_clip hr hB _ ?_
    intro j hj
    simp [fun y k => hW f m j y k hj]
  · unfold packetFin
    refine sum_congr rfl fun f _ => sum_congr rfl fun m _ => packetJ_clip hr hB _ ?_
    intro j hj
    simp [fun y k => hW f m j y k hj]

end BB.Second
end

end

/- SecondPacketCost -/
section

/-! Price of the zero and omitted frequencies. -/
open Finset
noncomputable section
namespace BB.Second

variable {H A F M γ a b e u J r s Ymax : ℕ} {B C K : ℝ}

private lemma progression_price (h : Profile.PacketData H A F M γ a b e u J r s Ymax B C K)
    (T : ℕ) :
    B^2 / e * (packetJ r (Profile.clip T (B/r))).card / ((r*s:ℕ):ℝ) ≤
      10^13 * (H:ℝ)^(1/4:ℝ) * Real.sqrt B := by
  have hH : 1 ≤ (H:ℝ) := by exact_mod_cast (h.ap.trans_le h.ah : 0 < H)
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast h.ro.pos
  have hs : 1 ≤ (s:ℝ) := by exact_mod_cast h.so.pos
  have he : 1 ≤ (e:ℝ) := by exact_mod_cast h.ep
  have hJ : 1 ≤ (J:ℝ) := by exact_mod_cast h.jp
  have hB := h.bp
  have hq : 0 < ((r*s:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos h.ro.pos h.so.pos
  have hbs : B ≤ s := h.bk.trans ((le_mul_of_one_le_right (by linarith [h.kp]) hJ).trans h.sk_le.1)
  have hls : (s:ℝ) ≤ ((r*s:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact le_mul_of_one_le_left (by positivity) hr
  have hb : Real.sqrt B ≤ (H:ℝ)^(1/4:ℝ) := by
    apply (Real.sqrt_le_sqrt ((hbs.trans hls).trans h.level)).trans_eq
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hb' : Real.sqrt B ≤ s := (Real.sqrt_le_sqrt hbs).trans (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  have hhh : 1 ≤ (H:ℝ)^(1/4:ℝ) := Real.one_le_rpow hH (by norm_num)
  let N := (packetJ r (Profile.clip T (B/r))).card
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
    _ ≤ (2*10^12*r+B)*B := mul_le_mul_of_nonneg_right (packetJ_small h.ro.pos hB T) hB.le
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

theorem packet_expense (h : Profile.PacketData H A F M γ a b e u J r s Ymax B C K)
    (hY : Ymax ≤ H^10) {R : ℝ} (hR : 0 ≤ R) (T : ℕ) :
    let N := (packetJ r (Profile.clip T (B/r))).card
    let f := (↑(F / vPart e u A:ℕ):ℝ)
    let m := (↑(M / u:ℕ):ℝ)
    B^2 / e * ((H:ℝ)^(1/100000:ℝ)*R*N*f*m/((r*s:ℕ):ℝ) +
      4*f*m*N*Ymax*(R/(H:ℝ)^100)) ≤
      10^14 * (H:ℝ)^(1/4+1/20000:ℝ) * R * F * K * Real.sqrt B *
        Real.sqrt γ / (vPart e u A:ℝ) := by
  intro N f m
  have hH : 1 ≤ (H:ℝ) := by exact_mod_cast (h.ap.trans_le h.ah : 0 < H)
  have hγ : 1 ≤ Real.sqrt (γ:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast h.gp)
  have hv := vPart_pos h.ep h.up A
  have hf : f ≤ F / (vPart e u A:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    unfold f
    exact_mod_cast Nat.div_mul_le_self F (vPart e u A)
  have hm : m ≤ 2*(H:ℝ)^(1/10^9:ℝ)*K := by
    exact (Nat.cast_le.mpr (Nat.div_le_self M u)).trans h.mh
  have hk : 0 ≤ K := by linarith [h.kp]
  have hy := tail_to_zero hH (show (0:ℝ)<1/100000 by norm_num)
    h.level_nat (Nat.mul_pos h.ro.pos h.so.pos) hY
  have hp : (H:ℝ)^(1/100000:ℝ)*(H:ℝ)^(1/10^9:ℝ)*(H:ℝ)^(1/4:ℝ) ≤
      (H:ℝ)^(1/4+1/20000:ℝ) := by
    rw [← Real.rpow_add (by positivity),← Real.rpow_add (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  calc
    _ = B^2/e * ((H:ℝ)^(1/100000:ℝ)*R*N*f*m/((r*s:ℕ):ℝ) +
        4*f*m*N*(Ymax/(H:ℝ)^100)*R) := by ring
    _ ≤ 5*(H:ℝ)^(1/100000:ℝ)*R*f*m*(10^13*(H:ℝ)^(1/4:ℝ)*Real.sqrt B) :=
      cost_aux (by positivity) (by positivity) hR (by unfold m; positivity)
        (by unfold f; positivity) (by positivity) hy (progression_price h T)
    _ ≤ 5*(H:ℝ)^(1/100000:ℝ)*R*(F/(vPart e u A:ℝ))*(2*(H:ℝ)^(1/10^9:ℝ)*K)*
        (10^13*(H:ℝ)^(1/4:ℝ)*Real.sqrt B) := by gcongr
    _ = 10^14*((H:ℝ)^(1/100000:ℝ)*(H:ℝ)^(1/10^9:ℝ)*(H:ℝ)^(1/4:ℝ)) *
        R * F * K * Real.sqrt B * 1 / (vPart e u A:ℝ) := by ring
    _ ≤ _ := by gcongr

end BB.Second
end

end
