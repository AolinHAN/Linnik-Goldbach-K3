import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrEntryPairs
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPulseDefs

/-!
Adapted from Goldbach-Proofs, Apache-2.0, RoughSemiprimeJointTenth.OuterAverages
(revision 5612b251809fbc85ad69ce026046599dcc768c52),
PortWangSieveS1BaseCountLowerPremise.Coordinates and the MomentCut,
MomentBranch and MomentGood sections of PortWangSieveSbbSameBandPairLowerPremise.
The short weight estimate follows logtrusoul, Dyadic2kLitHighModulusGhClosure.Part015.
Only the first modulus is split into convolution factors. Its product
cutoff is removed before invoking the estimate for one window.
-/

open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset WangS1 WangS1.Phase
open scoped Classical
noncomputable section
namespace MR.Rates
namespace Pairs

variable {ε D : ℝ} {m H M N Q R A K L : ℕ} {x : Shell} {S : Finset ℕ}
  {B α : Wang2.Pack.Weight} {ell : Right} {G : Windows} {W : Admits} {t : ℤ}
  {y : BB.Rates.Shape H 0 R A K ell}

private lemma law (h₁ : ∀ u, y.a u ≠ 0 → L.Coprime u)
    (h₂ : ∀ d, y.b d ≠ 0 → L.Coprime d) (r : ℕ) (hr : r ∈ r4Rs H R) :
    ell 1 r = ∑ z ∈ (slice L R A y.a ×ˢ slice L R K y.b).filter
      (fun z => z.1*z.2 = r), (y.a z.1:ℂ)*y.b z.2 := by
  have hu : divisorConvolution y.a y.b r ≠ 0 → L.Coprime r := by
    intro h
    obtain ⟨u,hu,hn⟩ := exists_ne_zero_of_sum_ne_zero h
    have hc := (h₁ u (left_ne_zero_of_mul hn)).mul_right (h₂ _ (right_ne_zero_of_mul hn))
    rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu)] at hc
  have h := mem_filter.mp (mem_filter.mp hr).1
  rw [y.conv r hr, conv_slice y.w y.v (mem_Ico.mp h.1).2 h.2.1 hu, Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => Complex.ofReal_mul _ _

private lemma active (h : (r4Band R).Nonempty) {u d : ℕ}
    (hu : u ∈ slice L R A y.a) (hd : d ∈ slice L R K y.b) :
    u*d ∈ r4Rs H R ↔ R ≤ u*d ∧ u*d < 2*R := by
  obtain ⟨_,_,huo,_,hun⟩ := mem_filter.mp hu
  obtain ⟨_,_,hdo,_,hdn⟩ := mem_filter.mp hd
  unfold r4Rs
  rw [r5_band_eq h,mem_filter,mem_filter,mem_Ico]
  exact ⟨fun h => h.1.1,fun h =>
    ⟨⟨h,Nat.odd_mul.mpr ⟨huo,hdo⟩⟩,rough_product (y.s _ hun) (y.t _ hdn)⟩⟩

private lemma factor_sum (h₁ : ∀ u, y.a u ≠ 0 → L.Coprime u)
    (h₂ : ∀ d, y.b d ≠ 0 → L.Coprime d) (h : (r4Band R).Nonempty) (F : ℕ → ℂ) :
    ∑ r ∈ r4Rs H R, ell 1 r * F r =
      ∑ u ∈ slice L R A y.a, ∑ d ∈ slice L R K y.b, (y.a u:ℂ) * y.b d * F (u*d) *
        (if R ≤ u*d ∧ u*d < 2*R then 1 else 0) := by
  let T := (slice L R A y.a ×ˢ slice L R K y.b).filter fun z =>
    R ≤ z.1*z.2 ∧ z.1*z.2 < 2*R
  have hm (z : ℕ × ℕ) (hz : z ∈ T) : z.1*z.2 ∈ r4Rs H R := by
    obtain ⟨hz,hc⟩ := mem_filter.mp hz
    exact (active (y := y) h (mem_product.mp hz).1 (mem_product.mp hz).2).mpr hc
  calc
    _ = ∑ z ∈ T, (y.a z.1:ℂ)*y.b z.2 * F (z.1*z.2) := by
      rw [← sum_fiberwise_of_maps_to hm (fun z => (y.a z.1:ℂ)*y.b z.2 * F (z.1*z.2))]
      refine sum_congr rfl fun r hr => ?_
      have heq : (T.filter fun z => z.1*z.2=r) =
          (slice L R A y.a ×ˢ slice L R K y.b).filter fun z => z.1*z.2=r := by
        ext z
        simp only [T,mem_filter]
        exact ⟨fun hz => ⟨hz.1.1,hz.2⟩,fun hz => ⟨⟨hz.1,
          (active (y := y) h (mem_product.mp hz.1).1 (mem_product.mp hz.1).2).mp
            (by rw [hz.2]; exact hr)⟩,hz.2⟩⟩
      rw [law h₁ h₂ r hr,sum_mul,heq]
      exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
    _ = _ := by
      unfold T
      rw [sum_filter,sum_product]
      exact sum_congr rfl fun u _ => sum_congr rfl fun d _ => by split <;> simp

private def weight (J M : ℕ) (α : ℕ → ℝ) (G : Windows)
    (y : BB.Rates.Shape H 0 R A K ell) (z : Outer × ℕ) : ℂ :=
  r5PhysA true 1 α ell z.1.1.original * (y.a z.1.2:ℂ) *
    (y.b z.2:ℂ) * entry J M G z.1.1 z.1.2 z.2

private def up (α : ℕ → ℝ) (y : BB.Rates.Shape H 0 R A K ell)
    (k : ℕ → ℂ) (z : Outer) : ℂ :=
  r5PhysA true 1 α ell z.1.original * (y.a z.2:ℂ) * k z.2

private def down (y : BB.Rates.Shape H 0 R A K ell) (l : ℕ → ℂ) (d : ℕ) : ℂ :=
  (y.b d:ℂ) * l d

private lemma residual_eq (h₁ : ∀ u, y.a u ≠ 0 → L.Coprime u)
    (h₂ : ∀ d, y.b d ≠ 0 → L.Coprime d) (J M N : ℕ)
    (S : Finset ℕ) (α : ℕ → ℝ) (G : Windows) (t : ℤ) :
    residual H J M N R S α ell G t =
      ∑ z ∈ (branch H N R S t ×ˢ slice L R A y.a) ×ˢ slice L R K y.b,
        weight J M α G y z * (if R ≤ z.1.2*z.2 ∧ z.1.2*z.2 < 2*R then 1 else 0) := by
  rw [residual,sum_product,sum_product]
  refine sum_congr rfl fun p hp => ?_
  have hr : (r4Band R).Nonempty := ⟨p.w,(mem_filter.mp (coords hp).2.2.2).1⟩
  rw [factor_sum h₁ h₂ hr,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [weight,mul_assoc]
  rfl

private lemma separated_sum (J M : ℕ) (G : Windows) (α : ℕ → ℝ)
    (y : BB.Rates.Shape H 0 R A K ell) (k l : ℕ → ℂ) (T : Finset Outer) (P : Finset ℕ) :
    (∑ z ∈ T ×ˢ P, weight J M α G y z * k z.1.2 * l z.2) =
      ∑ z ∈ T, up α y k z * ∑ d ∈ P, down y l d * entry J M G z.1 z.2 d := by
  rw [sum_product]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [weight,up,down]
  ring

private lemma residual_bound (h₁ : ∀ u, y.a u ≠ 0 → L.Coprime u)
    (h₂ : ∀ d, y.b d ≠ 0 → L.Coprime d)
    (hR : 1 ≤ R) (hle : 2*R ≤ H) (hlog : 1 ≤ Real.log H) (hD : 0 ≤ D)
    (J M N : ℕ) (G : Windows) (α : ℕ → ℝ) (S : Finset ℕ) (t : ℤ)
    (hb : ∀ k l : ℕ → ℂ, (∀ r, ‖k r‖ ≤ 1) → (∀ r, ‖l r‖ ≤ 1) →
      ‖∑ z ∈ branch H N R S t ×ˢ slice L R A y.a, up α y k z *
        ∑ d ∈ slice L R K y.b, down y l d * entry J M G z.1 z.2 d‖ ≤ D) :
    ‖residual H J M N R S α ell G t‖ ≤ 120 * Real.log H * D := by
  have hH : 1 < (H:ℝ) := by exact_mod_cast (show 1 < H by omega)
  rw [residual_eq h₁ h₂]
  refine remove_band _ (fun z : Outer × ℕ => z.1.2) (fun z => z.2)
    (weight J M α G y) hR hle hH hlog le_rfl ?_ hD ?_
  · intro z hz
    obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
    have hu := (mem_filter.mp (mem_product.mp hz₁).2).2
    have hd := (mem_filter.mp hz₂).2
    exact ⟨hu.2.1.pos,hu.1.le.trans hle,hd.2.1.pos,hd.1.le.trans hle⟩
  · intro k l hk hl
    rw [separated_sum]
    exact hb k l hk hl

private lemma dispA (hr : Rect H M N x B α) (n : ℕ) (hn : n ∈ Ioc N (2*N)) :
    |α n| ≤ r5DispU H N := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have ht := r3Tau_bound (Nat.zero_lt_of_lt hl) hu
  unfold r5DispU
  have hlog := Real.log_natCast_nonneg H
  refine (hr.phys.shortWeight n).trans (le_add_of_nonneg_of_le zero_le_one ?_)
  gcongr

private lemma dispV (hf : Family H Q R x S (fun _ => ell)) {q r : ℕ}
    (hq : q ∈ S) (hr : r ∈ r4Rs H R) :
    ‖ell 1 r‖ ≤ r5DispV 1 1 R := by
  obtain ⟨hr₁,_,hr₂⟩ := r4_zero_r_range hr
  have ht : (1:ℝ) ≤ r3Tau (2*1) := by
    exact_mod_cast (show 1 ≤ r3Tau (2*1) by
      simpa using r3Tau_bound (n := 1) one_pos (by decide : 1 ≤ 2*1))
  have hu : (r.divisors.card:ℝ) ≤ r3Tau (2*R) := by exact_mod_cast r3Tau_bound hr₁ hr₂
  refine (hf.size q hq r hr).trans ?_
  rw [r5DispV,pow_one,pow_one]
  exact le_add_of_nonneg_of_le zero_le_one
    (hu.trans (le_mul_of_one_le_left (by positivity) ht))

private lemma one_le_disp (R : ℕ) : 1 ≤ r5DispV 1 1 R := by
  unfold r5DispV
  exact le_add_of_nonneg_right (by positivity)

private lemma up_bound (hr : Rect H M N x B α) (hf : Family H Q R x S (fun _ => ell))
    {k : ℕ → ℂ} (hk : ∀ r, ‖k r‖ ≤ 1) (z : Outer)
    (hz : z ∈ branch H N R S t ×ˢ slice x.L R A y.a) :
    ‖up α y k z‖ ≤ (r5DispU H N)^2 * (r5DispV 1 1 R)^2 := by
  obtain ⟨hq,hn,hb,hw⟩ := coords (mem_product.mp hz).1
  have hc : |y.a z.2| ≤ 1 := by simpa using y.c z.2
  have hu : 0 ≤ r5DispU H N := by unfold r5DispU; positivity
  have hv := one_le_disp R
  have h₁ : ‖r5PhysA true 1 α ell z.1.original‖ ≤ (r5DispU H N)^2 * r5DispV 1 1 R := by
    simp only [r5PhysA,R3Outer.original,ite_true,norm_mul,norm_star,Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul ((mul_le_mul (dispA hr _ hn) (dispA hr _ hb) (abs_nonneg _) hu).trans_eq
      (sq _).symm) (dispV hf hq hw) (norm_nonneg _) (sq_nonneg _)
  rw [up,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (by positivity) (hk _)).trans ?_
  exact (mul_le_mul h₁ (hc.trans hv) (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma down_bound {l : ℕ → ℂ} (hl : ∀ r, ‖l r‖ ≤ 1) (d : ℕ) :
    ‖down y l d‖ ≤ (r5DispV 1 1 R)^2 := by
  have hc : |y.b d| ≤ 1 := by simpa using y.d d
  rw [down,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hl _)).trans
    (hc.trans (one_le_pow₀ (one_le_disp R)))

theorem live (hD : 0 ≤ D) (hE : EnergyAt ε m D W) (hM : FullMomentAt ε m H)
    (h : Site ε H x) (hr : Rect H M N x B α) (hp : Params ε H M N Q R A K)
    (hR : 2*R ≤ H) (hlog : 1 ≤ Real.log H)
    (hf : Family H Q R x S (fun _ => ell)) (hs : Split H R A K x ell)
    (hg : W H M N x G) (ht : t = 1 ∨ t = -1) :
    ‖residual H x.J M N R S α ell G t‖ ≤ 120 * Real.log H * price H M N Q R A K D := by
  obtain ⟨y,hsq,h₂,h₁⟩ := hs
  have f := hp.fit
  refine residual_bound h₁ h₂ f.rp hR hlog (price_nn _ _ _ _ _ _ _ hD)
    x.J M N G α S t ?_
  intro k l hk hl
  have hN : N ≤ H := (Nat.le_mul_of_pos_left _ f.mp).trans f.mu
  have hA : A ≤ H := (Nat.le_mul_of_pos_right _ f.kp).trans (f.ad.2.trans hR)
  have hn (n) (hn : n ∈ Ioc (N*A) (4*(N*A))) : 0 < n ∧ n ≤ 4*H^2 := by
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
    rw [sq]
    exact ⟨Nat.zero_lt_of_lt hn₁,hn₂.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN hA))⟩
  have hc (c) (hc : c ∈ Icc (N*R) (4*(N*R))) : 0 < c ∧ c ≤ 4*H^2 := by
    obtain ⟨hc₁,hc₂⟩ := mem_Icc.mp hc
    rw [sq]
    exact ⟨(Nat.mul_pos f.np f.rp).trans_le hc₁,
      hc₂.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN (by omega)))⟩
  have hu : slice x.L R A y.a ⊆ Icc A (2*A) := filter_subset _ _
  have hd (d) (hd : d ∈ slice x.L R K y.b) :
      K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ x.L.Coprime d ∧ Squarefree d := by
    obtain ⟨hd,_,ho,hc,hb⟩ := mem_filter.mp hd
    exact ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2,ho,hc,hsq d hb⟩
  have hv : 0 < r5DispV 1 1 R := zero_lt_one.trans_le (one_le_disp R)
  exact hE hp h hg hM ht (fun _ hs => admissible f.np f.qp hf.band ht hs) hu hn hc
    (fun _ hs _ hu' => box hs f.ap (hu hu')) hd
    (α := (r5DispU H N)^2 * (r5DispV 1 1 R)^2) (β := (r5DispV 1 1 R)^2)
    (by positivity) (by positivity) (up_bound hr hf hk) (fun d _ => down_bound hl d)

end Pairs

theorem block_bound {ε : ℝ} {m H M N Q R A K : ℕ} {D : ℝ} {x : Shell}
    {B α : Wang2.Pack.Weight} {S : Finset ℕ} {ell : Right} {G : Windows} {W : Admits}
    (hD : 0 ≤ D) (hE : EnergyAt ε m D W) (hM : FullMomentAt ε m H)
    (h : Site ε H x) (hr : Rect H M N x B α) (hp : Params ε H M N Q R A K)
    (hR : 2*R ≤ H) (hlog : 1 ≤ Real.log H)
    (hf : Family H Q R x S (fun _ => ell)) (hs : Split H R A K x ell)
    (hg : W H M N x G) :
    winPart H M N R x α S (fun _ => ell) G ≤
      2 * (120 * Real.log H * price H M N Q R A K D) := by
  unfold winPart part
  rw [← Complex.re_sum, Pairs.signed hf.unit, Complex.add_re,two_mul]
  exact add_le_add
    ((Complex.re_le_norm _).trans (Pairs.live hD hE hM h hr hp hR hlog hf hs hg (Or.inl rfl)))
    ((Complex.re_le_norm _).trans (Pairs.live hD hE hM h hr hp hR hlog hf hs hg (Or.inr rfl)))

end MR.Rates
end
