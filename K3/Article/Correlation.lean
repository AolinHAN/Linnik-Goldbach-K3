import K3.Article.Intervals

/-! # Mixed correlations in an arbitrary admissible class -/

noncomputable section
open Finset Filter
namespace K3.Correlation

variable {N q L U a b h : ℕ} {d : Direction} {t : ℕ → ℕ}

/-- Remove the fixed primorial from the model on the two reduced classes. -/
theorem unscale (hU : U ≤ N) (ha : a.Coprime (2*q))
    (ht : ∀ n ∈ Ioc L U, n ≡ a [MOD 2*q] → 1 ≤ t n ∧ t n ≤ N ∧ (t n).Coprime (2*q)) :
    classSum L U (2*q) a (fun n => P N n * model N q (t n)) =
      kappa (2*q) * primeModel N L U (2*q) a t ∧
    classSum L U (2*q) a (fun n => model N q n * model N q (t n)) =
      kappa (2*q)^2 * modelPair (level N) (2*q) L U a t := by
  unfold primeModel modelPair classSum
  constructor
  · rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    obtain ⟨h1,h2,h3⟩ := ht n hn he
    dsimp only
    rw [model_good ⟨h1,h2⟩ h3]
    ring
  · rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    obtain ⟨h1,h2,h3⟩ := ht n hn he
    have hn' : 1 ≤ n ∧ n ≤ N :=
      ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans hU⟩
    dsimp only
    rw [model_good ⟨h1,h2⟩ h3,model_good hn' ((class_unit he).mpr ha)]
    ring

theorem shift_terms (hh : h ≤ N) (hc : d.classes (2*q) a b h)
    (ha : a.Coprime (2*q)) (hb : b.Coprime (2*q)) :
    d.sum N (2*q) a h (P N) (model N q) =
      kappa (2*q)*primeModel N (d.start h) (d.finish N h) (2*q) a (fun n => d.arg h n) ∧
    d.sum N (2*q) a h (model N q) (model N q) =
      kappa (2*q)^2*modelPair (level N) (2*q) (d.start h) (d.finish N h) a
        (fun n => d.arg h n) := by
  refine unscale (d.endpoints hh).2 ha ?_
  intro n hn he
  obtain ⟨h1,h2⟩ := mem_Ioc.mp (d.image hh hn).1
  exact ⟨(Nat.zero_le _).trans_lt h1,h2.trans (d.rev.endpoints hh).2,
    (class_unit (d.residue hh hn hc he)).mpr hb⟩

theorem vanishes {f g : ℕ → ℝ} (hf : AdmissibleSupport N q f)
    (hg : AdmissibleSupport N q g) (hh : h ≤ N) (hc : d.classes (2*q) a b h)
    (bad : ¬(a.Coprime (2*q) ∧ b.Coprime (2*q))) :
    d.sum N (2*q) a h f g = 0 := by
  unfold Direction.sum classSum
  refine sum_eq_zero fun n hn => ?_
  obtain ⟨hn,he⟩ := mem_filter.mp hn
  by_contra hne
  exact bad ⟨(class_unit he).mp (hf n (left_ne_zero_of_mul hne)).2.2,
    (class_unit (d.residue hh hn hc he)).mp
      (hg _ (right_ne_zero_of_mul hne)).2.2⟩

def scale (Q : ℕ) : ℝ := (Q:ℝ)/(Q.totient:ℝ)^2

theorem scale_pos {Q : ℕ} (hp : 0 < Q) : 0 < scale Q := by
  have := Nat.totient_pos.mpr hp
  unfold scale
  positivity

theorem normalize {Q : ℕ} (hp : 0 < Q) (x y z : ℝ) :
    kappa Q*x - (N:ℝ)*Q/(Q.totient:ℝ)^2*z =
      scale Q*((Q.totient:ℝ)*x - N*z) ∧
    kappa Q^2*y - (N:ℝ)*Q/(Q.totient:ℝ)^2*z =
      scale Q*((Q:ℝ)*y - N*z) := by
  have := Nat.totient_pos.mpr hp
  unfold scale kappa
  constructor <;> field_simp <;> ring

def close (N Q h : ℕ) (ε x : ℝ) : Prop :=
  |x-(N:ℝ)*Q/(Q.totient:ℝ)^2*series Q h| ≤ ε*N

theorem estimate {ε : ℝ} (hq : 0 < 2*q) (hh : h ≤ N) (h0 : 0 < h)
    (hc : d.classes (2*q) a b h) (hL : NearFull N (d.start h) (d.finish N h))
    (ha : a.Coprime (2*q)) (hb : b.Coprime (2*q))
    (he : CommonError N (2*q) (ε / scale (2*q))) :
    close N (2*q) h ε (d.sum N (2*q) a h (P N) (model N q)) ∧
    close N (2*q) h ε (d.sum N (2*q) a h (model N q) (model N q)) := by
  have hs := scale_pos hq
  obtain ⟨h1,h2⟩ := shift_terms hh hc ha hb
  obtain ⟨h3,h4⟩ := he _ _ _ _ _ hL (d.aligned N h) h0 hh ha
  have bound {x : ℝ} (ht : |x| ≤ ε/scale (2*q)*N) : |scale (2*q)*x| ≤ ε*N := by
    rw [abs_mul,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left ht hs.le).trans_eq
      (by rw [← mul_assoc,mul_div_cancel₀ _ hs.ne'])
  have hv := normalize (N:=N) hq
    (primeModel N (d.start h) (d.finish N h) (2*q) a (fun n => d.arg h n))
    (modelPair (level N) (2*q) (d.start h) (d.finish N h) a (fun n => d.arg h n))
    (series (2*q) h)
  rw [h1,h2,close,close,hv.1,hv.2]
  exact ⟨bound h3,bound h4⟩

end K3.Correlation
end
