import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.NarrowStripReduction

open Finset ArithmeticFunction

namespace Dyadic2k.RI
noncomputable section

theorem vector_sieve_lower {I₁ I₂ L₁ U₁ L₂ U₂ : ℝ} (hI₁ : 0 ≤ I₁)
    (hI₂ : 0 ≤ I₂) (hL₁ : L₁ ≤ I₁) (hU₁ : I₁ ≤ U₁)
    (hL₂ : L₂ ≤ I₂) (hU₂ : I₂ ≤ U₂) :
    L₁ * U₂ + U₁ * (L₂ - U₂) ≤ I₁ * I₂ := by
  have hU₂' := hI₂.trans hU₂
  calc
    _ ≤ I₁ * U₂ + I₁ * (L₂ - U₂) := add_le_add
      (mul_le_mul_of_nonneg_right hL₁ hU₂')
      (mul_le_mul_of_nonpos_right hU₁ (sub_nonpos.mpr (hL₂.trans hU₂)))
    _ = I₁ * L₂ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hL₂ hI₁

theorem vector_sieve_upper {I₁ I₂ U₁ U₂ : ℝ} (hI₁ : 0 ≤ I₁)
    (hI₂ : 0 ≤ I₂) (hU₁ : I₁ ≤ U₁) (hU₂ : I₂ ≤ U₂) :
    I₁ * I₂ ≤ U₁ * U₂ := mul_le_mul hU₁ hU₂ hI₂ (hI₁.trans hU₁)

/-- The two divisor sums multiply when their nonzero coefficients have coprime
    supports. This also covers nonsquarefree arguments of the sieve. -/
theorem divisorSum_convolution_of_coprime {f g : ArithmeticFunction ℝ}
    (hcop : ∀ a b : ℕ, f a ≠ 0 → g b ≠ 0 → a.Coprime b) {n : ℕ} (hn : n ≠ 0) :
    divisorSum (↑(f * g) : ℕ → ℝ) n = divisorSum f n * divisorSum g n := by
  classical
  simp only [divisorSum]
  rw [Finset.sum_mul_sum]
  calc
    _ = ∑ d ∈ n.divisors, ∑ a ∈ n.divisors,
        if a ∣ d then f a * g (d / a) else 0 := by
      apply sum_congr rfl
      intro d hd
      have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1
        (Nat.pos_of_ne_zero hn)).ne'
      have hset : d.divisors = n.divisors.filter (fun a => a ∣ d) := by
        ext a
        simp only [Nat.mem_divisors, mem_filter]
        exact ⟨fun h => ⟨⟨h.1.trans (Nat.mem_divisors.mp hd).1, hn⟩, h.1⟩,
          fun h => ⟨h.2, hd0⟩⟩
      rw [convolution_apply, ← sum_filter, ← hset]
    _ = ∑ a ∈ n.divisors, ∑ d ∈ n.divisors,
        if a ∣ d then f a * g (d / a) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      by_cases hfa : f a = 0
      · simp [hfa]
      · let m := n / a
        obtain ⟨han, _⟩ := Nat.mem_divisors.mp ha
        have ha0 : 0 < a := Nat.pos_of_dvd_of_pos han (Nat.pos_of_ne_zero hn)
        have hm : m ≠ 0 := by
          intro hzero
          exact hn (by rw [← Nat.mul_div_cancel' han]; change a * m = 0; rw [hzero, mul_zero])
        have hdiv : a * m = n := Nat.mul_div_cancel' han
        have h₁ : (∑ d ∈ n.divisors, if a ∣ d then f a * g (d / a) else 0) =
            ∑ b ∈ m.divisors, f a * g b := by
          rw [← sum_filter]
          refine sum_bij (fun d _ => d / a) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro d hd
            obtain ⟨hd, had⟩ := mem_filter.mp hd
            obtain ⟨hdn, _⟩ := Nat.mem_divisors.mp hd
            refine Nat.mem_divisors.mpr ⟨?_, hm⟩
            obtain ⟨v, hv⟩ := hdn
            refine ⟨v, Nat.eq_of_mul_eq_mul_left ha0 ?_⟩
            rw [← mul_assoc, Nat.mul_div_cancel' had, hdiv, hv]
          · intro d hd e he heq
            calc
              d = a * (d / a) := (Nat.mul_div_cancel' (mem_filter.mp hd).2).symm
              _ = a * (e / a) := by rw [heq]
              _ = e := Nat.mul_div_cancel' (mem_filter.mp he).2
          · intro b hb
            refine ⟨a * b, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hn⟩,
              dvd_mul_right _ _⟩, ?_⟩
            · rw [← hdiv]
              exact Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hb).1
            · rw [Nat.mul_comm, Nat.mul_div_cancel _ ha0]
        rw [h₁]
        apply sum_subset (fun b hb => Nat.mem_divisors.mpr
          ⟨(Nat.mem_divisors.mp hb).1.trans (Nat.div_dvd_of_dvd han), hn⟩)
        intro b hb hbm
        suffices hgb : g b = 0 by simp [hgb]
        by_contra! hgb
        have hmul := (hcop a b hfa hgb).mul_dvd_of_dvd_of_dvd han (Nat.mem_divisors.mp hb).1
        obtain ⟨v, hv⟩ := hmul
        apply hbm
        refine Nat.mem_divisors.mpr ⟨⟨v, Nat.eq_of_mul_eq_mul_left ha0 ?_⟩, hm⟩
        rw [← mul_assoc, hdiv, hv]

end
end Dyadic2k.RI
