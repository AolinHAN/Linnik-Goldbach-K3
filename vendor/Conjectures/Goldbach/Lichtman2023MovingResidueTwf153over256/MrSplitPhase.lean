import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSplitDefs

/-!
The two phases use separate congruence moduli. The additive character
calculation follows the CrossCuspCell section of
Dyadic2kLitHighModulusGhClosure.Part003, Goldbach-Proofs, Apache-2.0.
-/

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset
namespace MR

variable {ε : ℝ} {H M N n : ℕ} {x : Shell} {T : ℝ} {σ : ℤ} {top : Bool}

private theorem character_eq (q : ℕ) [NeZero q] (j : ℤ) :
    ZMod.stdAddChar (j : ZMod q) = crossCuspExp ((j:ℝ)/q) := by
  rw [ZMod.stdAddChar_coe, crossCuspExp, Complex.ofReal_div, Complex.ofReal_intCast,
    Complex.ofReal_natCast]
  congr 1
  ring

private theorem cross_rep (hs : Site ε H x) {q : ℕ} (hq : 0 < q) (hu : q ≤ H^10) (j : ℤ) :
    crossCuspExp ((x.J:ℝ)*j/q) = crossCuspExp ((j:ℝ)*x.a/q) := by
  let : NeZero q := ⟨hq.ne'⟩
  have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr ((hs.rep q hq hu).mul_right j)
  rw [show ((x.J:ℝ)*j) = (((x.J:ℤ)*j:ℤ):ℝ) by push_cast; rfl,
    mul_comm (j:ℝ), ← Int.cast_mul, ← character_eq, ← character_eq, he]

theorem phase_eq (hs : Site ε H x) {p : R3Outer} {u d : ℕ}
    (h₁ : 0 < p.n*p.w) (h₂ : p.n*p.w ≤ H^10)
    (h₃ : 0 < p.q*(u*d)*p.w*p.n) (h₄ : p.q*(u*d)*p.w*p.n ≤ H^10)
    (t ι j : ℤ) :
    r5Phase x.J 1 1 t p (u*d,1) (ι*j) =
      dispersionInversePhase (p.n*p.w) ((x.L:ℤ)*(ι*x.a.sign*t)*p.f*j) (p.b*u*d) *
      crossCuspExp (((ι*j:ℤ):ℝ)*x.a/((p.q:ℝ)*((u:ℝ)*d)*p.w*p.n)) := by
  let : NeZero (p.n*p.w) := ⟨h₁.ne'⟩
  simp only [r5Phase, R3Outer.v, mul_one, Nat.cast_one, ← mul_assoc p.b u d]
  apply congrArg₂ (· * ·)
  · have he := (((hs.rep _ h₁ h₂).mul_right t).mul_right (p.f:ℤ)).mul_right (ι*j)
    have ha : x.a*t*p.f*(ι*j) = (x.L:ℤ)*(ι*x.a.sign*t)*p.f*j := by
      calc
        _ = (x.a.sign * (x.L:ℤ))*t*p.f*(ι*j) := by rw [Shell.L, Int.sign_mul_natAbs]
        _ = _ := by ring
    rw [ha] at he
    rw [dispersionInversePhase_of_neZero, dispersionInversePhase_of_neZero,
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr he]
  · simpa only [Nat.cast_mul] using cross_rep hs h₃ h₄ (ι*j)

theorem tau_abs (x : Shell) (M n : ℕ) : |tau x M n| = (x.L:ℝ)/((M:ℝ)*n) := by
  rw [tau, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ M*(n:ℝ)), ← Int.cast_abs,
    ← Int.natCast_natAbs, Int.cast_natCast, Shell.L]

theorem tau_small (ha : x.L ≤ 16*H) (hm : 0 < M) (hml : H ≤ 10000000*M*N)
    (hn : n ∈ Ioc N (2*N)) : |tau x M n| ≤ 16*10^7 := by
  have hn₀ := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
  rw [tau_abs, div_le_iff₀ (by positivity)]
  have hv := hml.trans (Nat.mul_le_mul_left _ (mem_Ioc.mp hn).1.le)
  have h := ha.trans (Nat.mul_le_mul_left 16 hv)
  rw [← mul_assoc, ← mul_assoc] at h
  rw [← mul_assoc]
  norm_num
  exact_mod_cast h

private theorem large_ratio (hs : Site ε H x) (hm : 0 < M) (hmu : M*N ≤ H)
    (hml : H ≤ 10000000*M*N) (hn : n ∈ Ioc N (2*N)) (h : ScaleOK H x T σ top)
    (ha : 16*H < x.L) :
    16 < T ∧ -((σ:ℝ)*tau x M n)/T ∈ Set.Icc (1/2:ℝ) (10^7) := by
  have hp : 0 < H := lt_of_lt_of_le (by decide) hs.big
  have hp' : (0:ℝ) < H := by positivity
  have hl : 0 < x.L := Nat.zero_lt_of_lt ha
  have hn₀ := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
  obtain ⟨ht, hσ⟩ := h.large ha
  have hT : 16 < T := by rw [ht, lt_div_iff₀ hp']; exact_mod_cast ha
  refine ⟨hT, ?_⟩
  have hsa : (σ:ℝ)*(x.a:ℝ) = -(x.L:ℝ) := by
    have he : σ*x.a = -(x.L:ℤ) := by
      rw [hσ, neg_mul, Shell.L, Int.sign_mul_self, Int.natCast_natAbs]
    exact_mod_cast he
  have he : -((σ:ℝ)*tau x M n)/T = (H:ℝ)/((M:ℝ)*n) := by
    rw [tau, ← mul_div_assoc, hsa, ht]
    field_simp
  rw [he]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm (H:ℝ)]
    have hu : M*n ≤ 2*H := calc
      _ ≤ M*(2*N) := Nat.mul_le_mul_left _ (mem_Ioc.mp hn).2
      _ = 2*(M*N) := by ring
      _ ≤ 2*H := Nat.mul_le_mul_left _ hmu
    exact_mod_cast hu
  · rw [div_le_iff₀ (by positivity), ← mul_assoc]
    norm_num
    exact_mod_cast hml.trans (Nat.mul_le_mul_left _ (mem_Ioc.mp hn).1.le)

private theorem signed_mem (hs : Site ε H x) (hm : 0 < M) (hmu : M*N ≤ H)
    (hml : H ≤ 10000000*M*N) (hn : n ∈ Ioc N (2*N)) (h : ScaleOK H x T σ top)
    {y : ℝ} (hy : layer H M x T σ top n y ≠ 0) :
    (σ:ℝ)*(y-tau x M n)/T ∈ Set.Icc (1/10:ℝ) (2*10^7) := by
  unfold layer at hy
  by_cases ha : x.L ≤ 16 * H
  · rw [ite_eq_left ha, wind_apply, mask_apply] at hy
    have hg := BB.Move.G_support (left_ne_zero_of_mul hy)
    have hr := maskR_support top (Complex.ofReal_ne_zero.mp (right_ne_zero_of_mul hy))
    refine ⟨le_trans (by norm_num : (1:ℝ)/10 ≤ 1) hr.1, ?_⟩
    cases top
    · exact hr.2.trans (by norm_num)
    · rw [(h.small ha).2.2 rfl]
      have hu := abs_le.mp (tau_small ha hm hml hn)
      rcases h.sign with hσ | hσ <;> rw [hσ] <;> norm_num <;> linarith [hg.1, hg.2, hu.1, hu.2]
  · rw [ite_eq_right ha] at hy
    have hg := BB.Move.G_support hy
    obtain ⟨ht, hl, hu⟩ := large_ratio hs hm hmu hml hn h (lt_of_not_ge ha)
    have hb : (σ:ℝ)*y/T ∈ Set.Icc (-(1/4):ℝ) (1/4) := by
      constructor
      · rw [le_div_iff₀ h.pos]
        rcases h.sign with hσ | hσ <;> rw [hσ] <;> norm_num <;> linarith [hg.1, hg.2]
      · rw [div_le_iff₀ h.pos]
        rcases h.sign with hσ | hσ <;> rw [hσ] <;> norm_num <;> linarith [hg.1, hg.2]
    rw [mul_sub, sub_div, sub_eq_add_neg, ← neg_div]
    constructor <;> linarith [hb.1, hb.2]

theorem layer_support (hs : Site ε H x) (hm : 0 < M) (hmu : M*N ≤ H)
    (hml : H ≤ 10000000*M*N) (hn : n ∈ Ioc N (2*N)) (h : ScaleOK H x T σ top) :
    ∀ l ∈ Set.Icc (1/4:ℝ) 16, ∀ d ∈ Set.Icc (1:ℝ) 2, ∀ z : ℝ,
      layer H M x T σ top n (tau x M n - (σ:ℝ)*l*T*d*z) ≠ 0 →
      z ∈ Set.Icc (-10^8 : ℝ) (-1/64000) := by
  intro l hl d hd z hz
  have hy := signed_mem hs hm hmu hml hn h hz
  have ht := h.pos
  have he : (σ:ℝ)*(tau x M n - (σ:ℝ)*l*T*d*z - tau x M n)/T = -(l*d)*z := by
    rcases h.sign with hσ | hσ <;> rw [hσ] <;> push_cast <;> field_simp <;> ring
  rw [he] at hy
  have hld : 1/4 ≤ l*d := by
    have hv := mul_le_mul hl.1 hd.1 (by norm_num) (by linarith [hl.1])
    simpa only [mul_one] using hv
  have hud : l*d ≤ 32 := by
    have hv := mul_le_mul hl.2 hd.2 (by linarith [hd.1]) (by norm_num)
    norm_num at hv
    exact hv
  have hp : 0 < l*d := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith [hy.2]
  · apply le_of_mul_le_mul_left _ hp
    linarith [hy.1]

end MR
end
