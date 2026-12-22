import K3.Article.Diagonal

/-! # Lemma 3

All three orientations and both orders of the mixed sum use the
same error and the same threshold. C is the arbitrary implied
constant in the length hypothesis. -/

noncomputable section
open Filter K3.Correlation
namespace K3

theorem lemma_three (grh : Goldbach.GRH) {b : ℕ} (hb : 2 ≤ b)
    (C ε : ℝ) (he : 0 < ε) :
    let q := primorialOdd b
    let Q := 2*q
    ∀ᶠ N : ℕ in atTop,
      (∀ h, 0 < h → h ≤ N → ∀ (d : Direction) (a r : ℕ),
        d.long N h C → d.classes Q a r h →
        ((a.Coprime Q ∧ r.Coprime Q) →
          close N Q h ε (d.sum N Q a h (model N q) (model N q)) ∧
          close N Q h ε (d.sum N Q a h (P N) (model N q)) ∧
          close N Q h ε (d.sum N Q a h (model N q) (P N))) ∧
        (¬(a.Coprime Q ∧ r.Coprime Q) →
          d.sum N Q a h (model N q) (model N q) = 0 ∧
          d.sum N Q a h (P N) (model N q) = 0 ∧
          d.sum N Q a h (model N q) (P N) = 0)) ∧
      (∀ a : ℕ, (a.Coprime Q →
        |(Q.totient:ℝ)*Correlation.diagonal N q a - (1/2+0.001)*N*logn N| ≤ ε*N*logn N) ∧
        (¬a.Coprime Q → Correlation.diagonal N q a = 0)) := by
  intro q Q
  have hq : 0 < q := primorialOdd_pos b
  have hQ : 0 < Q := Nat.mul_pos (by decide) hq
  letI : NeZero q := ⟨hq.ne'⟩
  have hs := scale_pos hQ
  filter_upwards [Direction.sufficient C,prime_support q,
    common_error hb (progression_of_grh grh) (show 0 < ε/scale Q by positivity),
    diagonal_estimate (q:=q) grh he] with N hN hp hm hd
  have hg := model_support N q
  refine ⟨?_,fun a => ⟨hd a,diagonal_zero hp⟩⟩
  intro h h0 hh d a r hl hc
  constructor
  · rintro ⟨ha,hr⟩
    obtain ⟨h1,h2⟩ := estimate hQ hh h0 hc (hN h hh d hl) ha hr hm
    refine ⟨h2,h1,?_⟩
    rw [d.swap hh hc]
    exact (estimate hQ hh h0 (d.reverse hc)
      (hN h hh d.rev (d.reverse_long hh hl)) hr ha hm).1
  · intro ha
    exact ⟨vanishes hg hg hh hc ha,vanishes hp hg hh hc ha,vanishes hg hp hh hc ha⟩

end K3
end
