import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MomentIndex

/- FirstDefs -/
section

/-!
Two fixed nonnegative smoothing functions for the first completion.
The construction adapts the test in Dyadic2kLitHighModulusGhClosure.Part012
(Goldbach-Proofs, revision 64cc7901a8629e7d3865e45143b165b6924d9e6c, Apache-2.0).
-/

open Finset
open scoped ContDiff SchwartzMap
noncomputable section
namespace BB.First
open BB.Rates

section
open Set
def wReal (x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x - 1) * Real.smoothTransition (8 - x)

theorem wReal_mem_unit (x : ℝ) : wReal x ∈ Set.Icc 0 1 := by
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩

theorem wReal_eq_one {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 4) : wReal x = 1 := by
  rw [wReal, Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hx.2]), one_mul]

theorem wReal_support : Function.support wReal ⊆ Icc (1 / 2 : ℝ) 8 := by
  intro x hx
  constructor
  · by_contra! h
    exact hx (by rw [wReal, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * x - 1 ≤ 0), zero_mul])
  · by_contra! h
    exact hx (by rw [wReal, Real.smoothTransition.zero_of_nonpos (by linarith : 8 - x ≤ 0), mul_zero])

theorem wReal_contDiff : ContDiff ℝ ∞ wReal :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))

def w : 𝓢(ℝ, ℂ) :=
  (show HasCompactSupport (fun x => (wReal x : ℂ)) from
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun _ hx => wReal_support (fun h => hx (by simp [h])))).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp wReal_contDiff)

theorem w_apply (x : ℝ) :
    w x = (wReal x : ℂ) := rfl

theorem w_eq_one {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 4) : w x = 1 := by
  rw [w_apply, wReal_eq_one hx, Complex.ofReal_one]

theorem w_support : Function.support (w : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) 8 :=
  fun _ hx => wReal_support (fun h => hx (by simp [w_apply, h]))

theorem w_norm_le_one (x : ℝ) : ‖w x‖ ≤ 1 := by
  rw [w_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wReal_mem_unit x).1]
  exact (wReal_mem_unit x).2

def gReal (x : ℝ) : ℝ :=
  Real.smoothTransition (8 * x - 1) * Real.smoothTransition (16 - x)

theorem gReal_mem_unit (x : ℝ) : gReal x ∈ Set.Icc 0 1 := by
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩

theorem gReal_eq_one {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) 8) : gReal x = 1 := by
  rw [gReal, Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hx.2]), one_mul]

theorem gReal_support : Function.support gReal ⊆ Icc (1 / 8 : ℝ) 16 := by
  intro x hx
  constructor
  · by_contra! h
    exact hx (by rw [gReal, Real.smoothTransition.zero_of_nonpos (by linarith : 8 * x - 1 ≤ 0), zero_mul])
  · by_contra! h
    exact hx (by rw [gReal, Real.smoothTransition.zero_of_nonpos (by linarith : 16 - x ≤ 0), mul_zero])

theorem gReal_contDiff : ContDiff ℝ ∞ gReal :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))

def g₀ : 𝓢(ℝ, ℂ) :=
  (show HasCompactSupport (fun x => (gReal x : ℂ)) from
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun _ hx => gReal_support (fun h => hx (by simp [h])))).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp gReal_contDiff)

theorem g₀_apply (x : ℝ) :
    g₀ x = (gReal x : ℂ) := rfl

theorem g₀_eq_one {x : ℝ} (hx : x ∈ Set.Icc (1 / 4 : ℝ) 8) : g₀ x = 1 := by
  rw [g₀_apply, gReal_eq_one hx, Complex.ofReal_one]

theorem g₀_support : Function.support (g₀ : ℝ → ℂ) ⊆ Set.Icc (1/8:ℝ) 16 :=
  fun _ hx => gReal_support (fun h => hx (by simp [g₀_apply, h]))

theorem g₀_norm_le_one (x : ℝ) : ‖g₀ x‖ ≤ 1 := by
  rw [g₀_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gReal_mem_unit x).1]
  exact (gReal_mem_unit x).2

end

def pair (L F C K : ℕ) (t : ℤ) (v B : ℝ) (d d' : ℕ) : ℂ :=
  ∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C), ∑ x ∈ Icc 1 (16*C),
    w ((c:ℝ)/C) * (g₀ ((x:ℝ)*K/C) *
      (pulse L K t v B f x c d * star (pulse L K t v B f x c d')))

def PairAt (H m : ℕ) : Prop :=
  ∀ {M N Q R A K L : ℕ}, Fit H M N Q R A K → H ≤ 2*L → L ≤ H →
    (H:ℝ)^(-(1/10000000:ℝ)) ≤ (Q:ℝ)*R^2/M →
    ∀ (t : ℤ), (t = 1 ∨ t = -1) → ∀ (v : ℝ) (d d' : ℕ),
    (K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
    (K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ L.Coprime d' ∧ Squarefree d') →
    ‖pair L (N/Q) (N*R) K t v ((Q:ℝ)*R^2/M) d d'‖ ≤
      (1+|v|)^m * (H:ℝ)^(-(1/50000:ℝ)) *
        (((N*R:ℕ):ℝ)/K) * (N*R:ℕ) * (Nat.gcd d d':ℝ)

end BB.First
end

end

/- FirstLarge -/
section

/-!
Smoothing, the exact finite Gram expansion, and summation over the two
marked factors. The argument retains the gcd of the marked factors until
the last step.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter
noncomputable section
namespace BB.First
open BB.Rates

private def smooth (L F C K : ℕ) (t : ℤ) (v B : ℝ) (S : Finset ℕ) (b : ℕ → ℂ) :=
  ∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C), ∑ x ∈ Icc 1 (16*C),
    wReal ((c:ℝ)/C) * (gReal ((x:ℝ)*K/C) *
      ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖^2)

private theorem enlarge {L F V C K : ℕ} {t : ℤ} {v B : ℝ} {S : Finset ℕ} {b : ℕ → ℂ}
    (hC : 0 < C) (hK : 0 < K) (h₁ : C ≤ 4*V*K) (h₂ : V*K ≤ 2*C) :
    moment L F V C K t v B S b ≤ smooth L F C K t v B S b := by
  unfold moment smooth
  refine sum_le_sum fun f _ => ?_
  rw [sum_comm]
  have hc : (0:ℝ) < C := by positivity
  have hX : Ioc V (4*V) ⊆ Icc 1 (16*C) := by
    intro x hx
    rw [mem_Ioc] at hx
    have := Nat.le_mul_of_pos_right V hK
    rw [mem_Icc]
    omega
  refine le_trans (b := ∑ c ∈ Icc C (4*C), ∑ x ∈ Icc 1 (16*C),
    wReal ((c:ℝ)/C) * (gReal ((x:ℝ)*K/C) *
      ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖^2)) ?_ ?_
  · refine sum_le_sum fun c hc' => ?_
    have hw : wReal ((c:ℝ)/C) = 1 := by
      obtain ⟨hc₁,hc₂⟩ := mem_Icc.mp hc'
      exact wReal_eq_one ⟨(one_le_div hc).mpr (by exact_mod_cast hc₁),
        (div_le_iff₀ hc).mpr (by exact_mod_cast hc₂)⟩
    simp only [hw,one_mul]
    refine le_trans (b := ∑ x ∈ Ioc V (4*V), gReal ((x:ℝ)*K/C) *
        ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖^2) ?_
      (sum_le_sum_of_subset_of_nonneg hX fun _ _ _ =>
        mul_nonneg (gReal_mem_unit _).1 (sq_nonneg _))
    apply le_of_eq
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hxl,hxu⟩ := mem_Ioc.mp hx
    have hl : C ≤ 4*(x*K) := h₁.trans (by rw [mul_assoc]; gcongr)
    have hu : x*K ≤ 8*C := (Nat.mul_le_mul_right _ hxu).trans (by
      rw [mul_assoc]
      omega)
    have hg : gReal ((x:ℝ)*K/C) = 1 := by
      apply gReal_eq_one
      have hle : (C:ℝ) ≤ 4*((x:ℝ)*K) := by exact_mod_cast hl
      exact ⟨(le_div_iff₀ hc).mpr (by linarith), (div_le_iff₀ hc).mpr (by exact_mod_cast hu)⟩
    rw [hg,one_mul]
  · refine sum_le_sum_of_subset_of_nonneg (fun c hc' => ?_) (fun _ _ _ => ?_)
    · rw [mem_Icc] at hc' ⊢
      omega
    · exact sum_nonneg fun _ _ => mul_nonneg (wReal_mem_unit _).1
        (mul_nonneg (gReal_mem_unit _).1 (sq_nonneg _))

private theorem gram_point (S : Finset ℕ) (b p : ℕ → ℂ) (u z : ℝ) :
    ((wReal u * (gReal z * ‖∑ d ∈ S, b d * p d‖^2) : ℝ) : ℂ) =
      ∑ d ∈ S, ∑ d' ∈ S, b d * star (b d') *
        (w u * (g₀ z * (p d * star (p d')))) := by
  have hsq (y : ℂ) : ((‖y‖^2:ℝ):ℂ) = y * star y := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_mul,Complex.ofReal_mul,hsq,star_sum,sum_mul,← w_apply,← g₀_apply]
  simp only [mul_sum,star_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

private theorem collect (U S : Finset ℕ) (z : ℕ → ℕ → ℕ → ℂ) :
    (∑ x ∈ U, ∑ d ∈ S, ∑ e ∈ S, z x d e) =
      ∑ d ∈ S, ∑ e ∈ S, ∑ x ∈ U, z x d e := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem smooth_eq (L F C K : ℕ) (t : ℤ) (v B : ℝ) (S : Finset ℕ) (b : ℕ → ℂ) :
    (smooth L F C K t v B S b : ℂ) =
      ∑ d ∈ S, ∑ d' ∈ S, b d * star (b d') * pair L F C K t v B d d' := by
  unfold smooth
  simp only [Complex.ofReal_sum,gram_point]
  simp_rw [collect (Icc 1 (16*C)) S,collect (Icc 1 (8*C)) S,collect (Icc 1 F) S]
  simp only [pair,mul_sum]

theorem moment_le_pairs {L F V C K : ℕ} {t : ℤ} {v B : ℝ} {S : Finset ℕ} {b : ℕ → ℂ}
    (hC : 0 < C) (hK : 0 < K) (h₁ : C ≤ 4*V*K) (h₂ : V*K ≤ 2*C)
    (hb : ∀ d ∈ S, ‖b d‖ ≤ 1) :
    moment L F V C K t v B S b ≤ ∑ d ∈ S, ∑ d' ∈ S, ‖pair L F C K t v B d d'‖ := by
  refine (enlarge hC hK h₁ h₂).trans ?_
  rw [← Complex.ofReal_re (smooth ..),smooth_eq]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine sum_le_sum fun d hd => (norm_sum_le _ _).trans (sum_le_sum fun e he => ?_)
  rw [norm_mul,norm_mul,norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hb d hd)).trans (hb e he))

private theorem gcd_total {K : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 (2*K)) :
    (∑ d ∈ S, ∑ e ∈ S, (Nat.gcd d e:ℝ)) ≤
      (2*(K:ℝ))^2 * (1 + Real.log (2*(K:ℝ))) := by
  have h₀ : (∑ d ∈ Icc 1 (2*K), ∑ e ∈ Icc 1 (2*K), (Nat.gcd d e:ℝ)) ≤
      (2*(K:ℝ))^2 * (1 + Real.log (2*(K:ℝ))) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using sum_gcd_Icc_le_log (2*K)
  exact le_trans (sum_le_sum fun _ _ =>
    sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => Nat.cast_nonneg _)
    ((sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
      sum_nonneg fun _ _ => Nat.cast_nonneg _).trans h₀)

private theorem absorb :
    ∀ᶠ H : ℕ in atTop, ∀ K : ℕ, 0 < K → K ≤ H →
      16 * (1 + Real.log (2*(K:ℝ))) ≤ (H:ℝ)^(1/100000:ℝ) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/100000)).bound
    (by norm_num : (0:ℝ) < 1/32)
  filter_upwards [r6_large,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h]
    with H hH hlog K hK hk
  have h₁ : (64:ℝ) ≤ (H:ℝ)^(1/100000:ℝ) := hH.small.trans
    (r6_mono (by norm_num [r6ι]))
  have h₂ : Real.log (K:ℝ) ≤ Real.log (H:ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hk)
  have h₃ : Real.log (2:ℝ) ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  change ‖Real.log (H:ℝ)‖ ≤ (1/32:ℝ) * ‖(H:ℝ)^(1/100000:ℝ)‖ at hlog
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _),Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hlog
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith only [h₁,h₂,h₃,hlog]

private theorem combine {H K V C : ℕ} {Z : ℝ} (hH : 0 < (H:ℝ)) (hK : 0 < K)
    (hC : C ≤ 4*V*K) (hZ : 0 ≤ Z)
    (hlog : 16 * (1 + Real.log (2*(K:ℝ))) ≤ (H:ℝ)^(1/100000:ℝ)) :
    Z * (H:ℝ)^(-(1/50000:ℝ)) * ((C:ℝ)/K) * C *
        ((2*(K:ℝ))^2 * (1 + Real.log (2*(K:ℝ)))) ≤
      Z * (H:ℝ)^(-(1/100000:ℝ)) * V * C * (K:ℝ)^2 := by
  have h' : (C:ℝ)/K ≤ 4*V :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hC)
  have hL : 0 ≤ 1 + Real.log (2*(K:ℝ)) := add_nonneg zero_le_one
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2*K)))
  calc
    _ ≤ Z * (H:ℝ)^(-(1/50000:ℝ)) * (4*V) * C *
        ((2*(K:ℝ))^2 * (1 + Real.log (2*(K:ℝ)))) := by gcongr
    _ = Z * (H:ℝ)^(-(1/50000:ℝ)) * (16*(1 + Real.log (2*(K:ℝ)))) * V * C * (K:ℝ)^2 := by ring
    _ ≤ Z * (H:ℝ)^(-(1/50000:ℝ)) * (H:ℝ)^(1/100000:ℝ) * V * C * (K:ℝ)^2 := by gcongr
    _ = _ := by rw [mul_assoc Z,← Real.rpow_add hH]; norm_num

theorem large_of_pair : ∀ᶠ H : ℕ in atTop, ∀ m : ℕ, PairAt H m → LargeAt H m := by
  filter_upwards [r6_large,absorb] with H hH hlog m hp
  intro M N Q R A K L h hl hu hB t ht v S b hs hb
  have hk : K ≤ H := by
    have hu' : R6Up H K 1 := (r6_up h.kp).raise (by linarith only [h.dual,h.qhi])
    exact_mod_cast hu'.le.trans_eq (Real.rpow_one _)
  have h₁ : N*R ≤ 4*(N*A)*K :=
    (Nat.mul_le_mul_left N h.ad.1).trans_eq (by ring)
  have h₂ : N*A*K ≤ 2*(N*R) := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left N h.ad.2).trans_eq (by ring)
  refine (moment_le_pairs (Nat.mul_pos h.np h.rp) h.kp h₁ h₂ hb).trans ?_
  refine (sum_le_sum fun d hd => sum_le_sum fun e he =>
    hp h hl hu hB t ht v d e (hs d hd) (hs e he)).trans ?_
  simp only [← mul_sum]
  have hs' : S ⊆ Icc 1 (2*K) :=
    fun d hd => mem_Icc.mpr ⟨h.kp.trans_le (hs d hd).1,(hs d hd).2.1⟩
  exact (mul_le_mul_of_nonneg_left (gcd_total hs') (by positivity)).trans
    (combine r6_pos h.kp h₁ (by positivity) (hlog K h.kp hk))

end BB.First
end

end
