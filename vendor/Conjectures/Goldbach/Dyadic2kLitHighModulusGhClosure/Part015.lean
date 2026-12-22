import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part014


/- Source module R5DispCS

-/
section
open Finset MeasureTheory
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {d e X : ℕ} {S : Finset R3Outer} {P : Finset (ℕ × ℕ)} {t : ℤ}
  {M R Q Y Z : ℝ} {G : 𝓢(ℝ, ℂ)} {A J I W : Finset ℕ}
  {a : R5Pair → ℂ} {c : ℕ × ℕ → ℂ}

set_option maxHeartbeats 600000 in
theorem r5_nonzero_CS (hd : 0 < d) (he : 0 < e) (ht : t = 1 ∨ t = -1)
    (h : ∀ p ∈ S, R3Admissible d e t A J I W p) (H B : ℕ)
    (hg : ∀ x ∉ Set.Icc (1/2:ℝ) (5/2), G x = 0) (hG : ∀ x, ‖G x‖ ≤ 1)
    (hM : 0 < M) (hR : 0 < R) (hQ : 0 < Q) (hy : 0 ≤ Y)
    (hq : ∀ p ∈ S, Q/2 ≤ (p.q:ℝ)*p.w) (hY : ∀ p ∈ S, |(H:ℝ)/(M*p.n)| ≤ Y)
    (hr : ∀ r ∈ P, R ≤ (r.1:ℝ)*r.2)
    (ha : ∀ p ∈ S, ‖a p.original‖ ≤ 1) (hc : ∀ r ∈ P, ‖c r‖ ≤ 1)
    (hslot : ∀ p ∈ S, e = 1 ∨ p.w = 1)
    (U T : Finset ℕ) (hv : ∀ p ∈ S, p.n*p.w ∈ U ∧ p.b ∈ T)
    (hx : ∀ p ∈ S, p.n*p.w ≤ X) (Ψ : ℕ × ℕ → ℝ)
    (hΨ : ∀ v ∈ r3Congruent e U T, 0 ≤ Ψ v) (hm : ∀ p ∈ S, 1 ≤ Ψ p.v)
    (hZ : ∀ ξ : ℤ → ℕ × ℕ → ℂ, (∀ j ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ j r‖ ≤ 1) →
      r3SecondExponentialSquare B 1 ((H:ℤ)*e) A (r3Congruent e U T) P ξ Ψ ≤ Z) :
    ‖r5Nonzero H d e t S P a c G M B‖ ≤
      M/((d:ℝ)*R) * (2*((5+2*Y)/Q)) *
        Real.sqrt (((A.card:ℝ) * J.card * I.card * W.card) * ((r3Tau X:ℝ) * Z)) := by
  have hrp (r : ℕ × ℕ) (hr' : r ∈ P) : 0 < r.1 ∧ 0 < r.2 := by
    have hp : 0 < r.1*r.2 := by exact_mod_cast hR.trans_le (hr r hr')
    exact ⟨Nat.pos_of_ne_zero (fun hz => by simp [hz] at hp),
      Nat.pos_of_ne_zero (fun hz => by simp [hz] at hp)⟩
  rw [r5_nonzero_integral hd H e t hg hM hR hQ (fun p hp => (h _ hp).posn) hq hY hrp a c B,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc (M/((d:ℝ)*R))]
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ M/((d:ℝ)*R) by positivity)
  let L := (5+2*Y)/Q
  let C := ((A.card:ℝ) * J.card * I.card * W.card) * ((r3Tau X:ℝ) * Z)
  have hpt (x : ℝ) (_ : x ∈ Set.Icc (-L) L) :
      ‖∑ p ∈ S, (a p.original * r5Amp H G M x p) *
        r3Inner B ((H:ℤ)*e*t) P (r5Xi d M R c x) p.out‖ ≤ Real.sqrt C := by
    have hh (p : R3Outer) (hp : p ∈ S) : ‖a p.original * r5Amp H G M x p‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha _ hp)).trans (hG _)
    have hξ : ∀ j ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖r5Xi d M R c x j r‖ ≤ 1 :=
      fun j _ r hr' => r5_xi_norm d M hR x j r (hr r hr') (hc r hr')
    have hs := (r3_outer_CS hd he ht h hslot U T hv hx Ψ hΨ hm B H P _ _ hh).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hZ _ (r3_signed_weight ht hξ)) (by positivity)) (by positivity))
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hs
  have hi := norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top (μ := volume)) hpt
  refine hi.trans_eq ?_
  have hL : 0 ≤ L := by unfold L; positivity
  rw [Real.volume_real_Icc_of_le (neg_le_self hL)]
  unfold L C
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispEstimate

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {d e X : ℕ} {S : Finset R3Outer} {P : Finset (ℕ × ℕ)} {t : ℤ}
  {M R Q Y Z : ℝ} {G : 𝓢(ℝ, ℂ)} {A J I W : Finset ℕ}
  {a : R5Pair → ℂ} {c : ℕ × ℕ → ℂ}

theorem r5_nonzero_scale (H B : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    r5Nonzero H d e t S P a c G M B =
    (α:ℂ)*β*r5Nonzero H d e t S P (fun u => a u / α) (fun r => c r / β) G M B := by
  have h₁ : (α:ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have h₂ : (β:ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  simp only [r5Nonzero,r5Paired,mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => sum_congr rfl fun j _ => ?_
  field_simp

def r5CSCost (X d : ℕ) (M R Q Y Z : ℝ) (A J I W : Finset ℕ) :=
  M/((d:ℝ)*R) * (2*((5+2*Y)/Q)) *
    Real.sqrt (((A.card:ℝ) * J.card * I.card * W.card) * ((r3Tau X:ℝ) * Z))

def r5TruncCost (G : 𝓢(ℝ, ℂ)) (k : ℕ) (L D : ℝ)
    (A J I W : Finset ℕ) (P : Finset (ℕ × ℕ)) :=
  ((A.card:ℝ)*J.card*I.card*W.card) * ((P.card:ℝ) * r3TailCost G k 1 L D)

set_option maxHeartbeats 550000 in
theorem r5_paired_CS (hd : 0 < d) (he : 0 < e) (ht : t = 1 ∨ t = -1)
    (h : ∀ p ∈ S, R3Admissible d e t A J I W p) (H B : ℕ)
    (hg : ∀ x ∉ Set.Icc (1/2:ℝ) (5/2), G x = 0) (hG : ∀ x, ‖G x‖ ≤ 1)
    (hM : 0 < M) (hR : 0 < R) (hQ : 0 < Q) (hy : 0 ≤ Y)
    (hq : ∀ p ∈ S, Q/2 ≤ (p.q:ℝ)*p.w) (hY : ∀ p ∈ S, |(H:ℝ)/(M*p.n)| ≤ Y)
    (hr : ∀ r ∈ P, R ≤ (r.1:ℝ)*r.2) (hcop : ∀ r ∈ P, r.1.Coprime r.2)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ p ∈ S, ‖a p.original‖ ≤ α) (hc : ∀ r ∈ P, ‖c r‖ ≤ β)
    (hslot : ∀ p ∈ S, e = 1 ∨ p.w = 1)
    (U T : Finset ℕ) (hv : ∀ p ∈ S, p.n*p.w ∈ U ∧ p.b ∈ T)
    (hx : ∀ p ∈ S, p.n*p.w ≤ X) (Ψ : ℕ × ℕ → ℝ)
    (hΨ : ∀ v ∈ r3Congruent e U T, 0 ≤ Ψ v) (hm : ∀ p ∈ S, 1 ≤ Ψ p.v)
    (hZ : ∀ ξ : ℤ → ℕ × ℕ → ℂ, (∀ j ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ j r‖ ≤ 1) →
      r3SecondExponentialSquare B 1 ((H:ℤ)*e) A (r3Congruent e U T) P ξ Ψ ≤ Z)
    (V : Finset ℕ) (hg' : ∀ m : ℤ, G ((m:ℝ)/M) ≠ 0 → ∃ b ∈ V, m = b)
    (k : ℕ) {L D : ℝ} (hD : 0 < D) (hl : 0 ≤ L) (hb : D * L ≤ B)
    (hL : ∀ p ∈ S, ∀ r ∈ P, r5Length d M p r ≤ L) :
    ‖r5Paired S P a c (r5Sharp H d e he V G M) - r5Paired S P a c (r5Zero d G M)‖ ≤
    (α*β) * (r5CSCost X d M R Q Y Z A J I W + r5TruncCost G k L D A J I W P) := by
  have hq' (p : R3Outer) (hp : p ∈ S) : 0 < p.q := by
    exact_mod_cast pos_of_mul_pos_left ((half_pos hQ).trans_le (hq _ hp)) (by positivity)
  have hr' (r : ℕ × ℕ) (hrp : r ∈ P) : 0 < r.1 ∧ 0 < r.2 ∧ r.1.Coprime r.2 := by
    have hp : 0 < r.1*r.2 := by exact_mod_cast hR.trans_le (hr r hrp)
    exact ⟨Nat.pos_of_ne_zero (fun hz => by simp [hz] at hp),
      Nat.pos_of_ne_zero (fun hz => by simp [hz] at hp),hcop _ hrp⟩
  have ha' (p : R3Outer) (hp : p ∈ S) : ‖a p.original / α‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα, div_le_one hα]
    exact ha _ hp
  have hc' (r : ℕ × ℕ) (hrp : r ∈ P) : ‖c r / β‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ, div_le_one hβ]
    exact hc _ hrp
  have hcs : ‖r5Nonzero H d e t S P a c G M B‖ ≤ α*β*r5CSCost X d M R Q Y Z A J I W := by
    rw [r5_nonzero_scale H B hα hβ, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hα, abs_of_pos hβ]
    exact mul_le_mul_of_nonneg_left (r5_nonzero_CS (a := fun u => a u / α)
      (c := fun r => c r / β) hd he ht h H B hg hG hM hR hQ hy hq hY hr ha' hc'
      hslot U T hv hx Ψ hΨ hm hZ) (by positivity)
  have htr := r5_paired_trunc (H := H) h hd he hq' hr' G hM V hg' B k hD hl hb hL
    hα.le hβ.le ha hc
  generalize r5Paired S P a c (r5Sharp H d e he V G M) = E,
    r5Paired S P a c (r5Zero d G M) = E₀, r5Nonzero H d e t S P a c G M B = F at *
  rw [show E-E₀ = F + (E-(E₀+F)) by abel]
  refine (norm_add_le _ _).trans ((add_le_add hcs htr).trans_eq ?_)
  unfold r5TruncCost
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispDomain

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

abbrev R5JPoint := ℕ × (ℕ × ℕ) × (ℕ × ℕ)

def r5JPoints (H N R d e : ℕ) (J : Finset ℕ) : Finset R5JPoint :=
  let K := Ioc N (2*N) ×ˢ r4Rs H R
  (J ×ˢ K ×ˢ K).filter fun z =>
    z.2.1 ∈ r4ZeroCoords H N R z.1 d e ∧ z.2.2 ∈ r4ZeroCoords H N R z.1 d e ∧
    z.2.1.1 % e = z.2.2.1 % e ∧ r5IsGood z.2.1 z.2.2

def r5W (s : Bool) (H R : ℕ) : Finset ℕ := if s then r4Rs H R else {1}

def r5PhysS (s : Bool) (H N R d e : ℕ) (J : Finset ℕ) :=
  let I := Ioc N (2*N)
  ((J ×ˢ I ×ˢ I ×ˢ r5W s H R).image
    (fun z => R5Pair.mk z.1 z.2.1 z.2.2.1 z.2.2.2)).filter fun u =>
    (u.q*d).Coprime e ∧ u.n.Coprime e ∧ u.b.Coprime e ∧ u.w.Coprime e ∧
    u.n.Coprime (u.q*d) ∧ u.b.Coprime (u.q*d) ∧
    u.n % e = u.b % e ∧ u.n.Coprime u.b ∧ u.b.Coprime u.w

def r5PhysP (s : Bool) (H R e : ℕ) :=
  (r4Rs H R ×ˢ r5W (!s) H R).filter fun r =>
    r.1.Coprime e ∧ r.2.Coprime e ∧ r.1.Coprime r.2

def r5PhysDom (s : Bool) (H N R d e : ℕ) (J : Finset ℕ) :=
  (r5PhysS s H N R d e J ×ˢ r5PhysP s H R e).filter fun z =>
    (z.1.n*z.1.w).Coprime z.2.1 ∧ z.1.b.Coprime z.2.2

def r5Position (s : Bool) (z : R5JPoint) : R5Pair × (ℕ × ℕ) :=
  (⟨z.1,z.2.1.1,z.2.2.1,if s then z.2.2.2 else 1⟩,z.2.1.2,if s then 1 else z.2.2.2)

def r5Forget (z : R5Pair × (ℕ × ℕ)) : R5JPoint :=
  (z.1.q,(z.1.n,z.2.1),(z.1.b,z.1.w*z.2.2))

variable {s : Bool} {H N R d e : ℕ} {J : Finset ℕ}

theorem r5_physS_iff (u : R5Pair) :
    u ∈ r5PhysS s H N R d e J ↔
      (u.q ∈ J ∧ u.n ∈ Ioc N (2*N) ∧ u.b ∈ Ioc N (2*N) ∧ u.w ∈ r5W s H R) ∧
      (u.q*d).Coprime e ∧ u.n.Coprime e ∧ u.b.Coprime e ∧ u.w.Coprime e ∧
      u.n.Coprime (u.q*d) ∧ u.b.Coprime (u.q*d) ∧
      u.n % e = u.b % e ∧ u.n.Coprime u.b ∧ u.b.Coprime u.w := by
  rcases u with ⟨q,n,b,w⟩
  simp [r5PhysS]

theorem r5_forget_position (s : Bool) (z : R5JPoint) : r5Forget (r5Position s z) = z := by
  cases s <;> simp [r5Forget,r5Position]

theorem r5_position_forget {z : R5Pair × (ℕ × ℕ)} (h : z ∈ r5PhysDom s H N R d e J) :
    r5Position s (r5Forget z) = z := by
  rcases z with ⟨⟨q,n,b,w⟩,r,r₂⟩
  have hu := (r5_physS_iff _).mp (mem_product.mp (mem_filter.mp h).1).1
  have hr := (mem_product.mp (mem_filter.mp (mem_product.mp (mem_filter.mp h).1).2).1).2
  have hw := hu.1.2.2.2
  cases s
  · simp only [r5W, Bool.false_eq_true, ↓reduceIte, mem_singleton] at hw
    rw [r5Position,r5Forget]
    simp [hw]
  · simp only [r5W, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_singleton] at hr
    rw [r5Position,r5Forget]
    simp [hr]

set_option maxHeartbeats 600000 in
theorem r5_position_iff (s : Bool) (z : R5JPoint) :
    r5Position s z ∈ r5PhysDom s H N R d e J ↔ z ∈ r5JPoints H N R d e J := by
  rcases z with ⟨q,⟨n,r⟩,⟨b,w⟩⟩
  cases s <;>
    simp [r5Position, r5PhysDom, r5PhysP, r5_physS_iff, r5JPoints, r4ZeroCoords, r5W,
      r5IsGood, Nat.coprime_mul_iff_right, Nat.coprime_comm] <;> tauto

theorem r5_phys_reindex (s : Bool) (f : R5JPoint → ℂ) :
    (∑ z ∈ r5JPoints H N R d e J, f z) =
      ∑ u ∈ r5PhysS s H N R d e J, ∑ r ∈ r5Mask (u.outer d e) (r5PhysP s H R e),
        f (r5Forget (u,r)) := by
  have heq : (∑ z ∈ r5JPoints H N R d e J, f z) =
      ∑ z ∈ r5PhysDom s H N R d e J, f (r5Forget z) := by
    apply sum_bij' (fun z _ => r5Position s z) (fun z _ => r5Forget z)
    · exact fun z hz => (r5_position_iff _ _).mpr hz
    · intro z hz
      exact (r5_position_iff _ _).mp (by rwa [r5_position_forget hz])
    · exact fun z _ => r5_forget_position s z
    · exact fun _ hz => r5_position_forget hz
    · intro z _
      rw [r5_forget_position]
  rw [heq,r5PhysDom,sum_filter,sum_product]
  refine sum_congr rfl fun u _ => ?_
  rw [r5Mask,sum_filter]
  rfl

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispPhysical

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5JTerm (H M d : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (z : R5JPoint) :=
  r4ZeroTerm ell (fun n => (A n:ℂ)) d z.2.1 *
    star (r4ZeroTerm ell (fun n => (A n:ℂ)) d z.2.2) * r5JJ H M (z.1*d) z.2.1 z.2.2

def r5PhysA (s : Bool) (d : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (u : R5Pair) : ℂ :=
  (A u.n:ℂ) * star (A u.b:ℂ) * (if s then star (ell d u.w) else 1)

def r5PhysC (s : Bool) (d : ℕ) (ell : ℕ → ℕ → ℂ) (r : ℕ × ℕ) : ℂ :=
  ell d r.1 * (if s then 1 else star (ell d r.2))

theorem r5_pairs_JJ (H M N R d e : ℕ) (J : Finset ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    (∑ q ∈ J, r5Pairs H N R q d e A ell (r5GoodJJ H M (q*d))) =
      ∑ z ∈ r5JPoints H N R d e J, r5JTerm H M d A ell z := by
  simp only [r5JPoints, sum_filter, sum_product]
  refine sum_congr rfl fun q _ => ?_
  rw [r5Pairs]
  have h (F : ℕ × ℕ → ℂ) : (∑ x ∈ r4ZeroCoords H N R q d e, F x) =
      ∑ x ∈ Ioc N (2*N) ×ˢ r4Rs H R, if x ∈ r4ZeroCoords H N R q d e then F x else 0 := by
    rw [← sum_filter]
    congr 1
    ext x
    simp [r4ZeroCoords]
  simp_rw [h]
  simp only [sum_product, r5GoodJJ, r5JTerm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun r _ => ?_
  split
  · rename_i hx
    refine sum_congr rfl fun b _ => sum_congr rfl fun w _ => ?_
    split_ifs <;> first | rfl | tauto | simp only [mul_zero]
  · rename_i hx
    simp [hx]

variable {H M N R d e : ℕ} {s : Bool} {J : Finset ℕ}

theorem r5_JJ_unfold (he : 0 < e) (u : R5Pair) (r : ℕ × ℕ)
    (h₁ : 0 < r.1) (h₂ : 0 < u.w*r.2) :
    r5JJ H M (u.q*d) (u.n,r.1) (u.b,u.w*r.2) =
      (r.1:ℂ)*(↑(u.w*r.2:ℕ):ℂ) * (r5Sharp H d e he (r5MS M) r5DispersionSchwartzTest
        M (u.outer d e) r -
        if u.n ≡ u.b [MOD u.q*d] then r5Zero d r5DispersionSchwartzTest M (u.outer d e) r else 0)
    := by
  rw [r5JJ, mul_sub]
  congr 1
  · rw [r5Sharp,mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [r5_S_eq H e u.q d m he,r5_S_eq H e u.q d m he,star_mul,star_natCast]
    simp only [R5Pair.outer,r5DispersionSchwartzTest_apply,r5Weight]
    ring
  · simp only [Nat.ModEq,r5Zero,R5Pair.outer,r5_fourier_zero]
    split_ifs <;> try simp only [mul_zero]
    have h1 : (r.1:ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
    have h2 : ((u.w*r.2:ℕ):ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [div_mul_eq_div_div,div_mul_eq_div_div]
    field_simp

theorem r5_w_odd {v : ℕ} (h : v ∈ r5W s H R) : Odd v := by
  cases s
  · simp [r5W] at h
    simp [h]
  · exact (mem_filter.mp (mem_filter.mp h).1).2.1

theorem r5_jterm (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (he : 0 < e) {u : R5Pair}
    (hu : u ∈ r5PhysS s H N R d e J) {r : ℕ × ℕ} (hr : r ∈ r5PhysP s H R e) :
    r5JTerm H M d A ell (r5Forget (u,r)) =
      r5PhysA s d A ell u * r5PhysC s d ell r *
        (r5Sharp H d e he (r5MS M) r5DispersionSchwartzTest M (u.outer d e) r -
        if u.n ≡ u.b [MOD u.q*d] then r5Zero d r5DispersionSchwartzTest M (u.outer d e) r else 0)
    := by
  have hw := ((r5_physS_iff _).mp hu).1.2.2.2
  obtain ⟨hr₁,hr₂⟩ := mem_product.mp (mem_filter.mp hr).1
  have h₁ := (mem_filter.mp (mem_filter.mp hr₁).1).2.1.pos
  have h₂ := Nat.mul_pos (r5_w_odd hw).pos (r5_w_odd hr₂).pos
  have h1 : (r.1:ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  have h2 : ((u.w*r.2:ℕ):ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
  have hv : (if s then star (ell d u.w) else 1) * (if s then 1 else star (ell d r.2)) =
      star (ell d (u.w*r.2)) := by
    cases s
    · simp [r5W] at hw
      simp [hw]
    · simp [r5W] at hr₂
      simp [hr₂]
  simp only [r5JTerm,r5Forget,r4ZeroTerm, r5_JJ_unfold he _ _ h₁ h₂, star_div₀, star_mul,
    star_natCast, r5PhysA, r5PhysC]
  rw [← hv]
  field_simp

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispConnect

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5JResidual (H M d e : ℕ) (he : 0 < e) (S : Finset R3Outer)
    (P : Finset (ℕ × ℕ)) (a : R5Pair → ℂ) (c : ℕ × ℕ → ℂ) :=
  r5Paired S P a c (r5Sharp H d e he (r5MS M) r5DispersionSchwartzTest M) -
    r5Paired S P a c (r5Zero d r5DispersionSchwartzTest M)

def r5BranchResidual (s : Bool) (H M N R d e : ℕ) (he : 0 < e)
    (J : Finset ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (t : ℤ) :=
  r5JResidual H M d e he (r5Branch d e (r5PhysS s H N R d e J) t)
    (r5PhysP s H R e) (r5PhysA s d A ell) (r5PhysC s d ell)

variable {H M N R d e : ℕ} {s : Bool} {J : Finset ℕ}

theorem r5_residual_split (he : 0 < e) (S : Finset R5Pair)
    (P : Finset (ℕ × ℕ)) (a : R5Pair → ℂ) (c : ℕ × ℕ → ℂ) :
    (∑ u ∈ r5Good d S, a u * ∑ r ∈ r5Mask (u.outer d e) P, c r *
       (r5Sharp H d e he (r5MS M) r5DispersionSchwartzTest M (u.outer d e) r -
        r5Zero d r5DispersionSchwartzTest M (u.outer d e) r)) =
      r5JResidual H M d e he (r5Branch d e S 1) P a c +
      r5JResidual H M d e he (r5Branch d e S (-1)) P a c := by
  let f (_ : ℤ) (p : R3Outer) := a p.original * ∑ r ∈ r5Mask p P, c r *
       (r5Sharp H d e he (r5MS M) r5DispersionSchwartzTest M p r -
        r5Zero d r5DispersionSchwartzTest M p r)
  refine (r5_branch_split d e S f).trans ?_
  simp only [r5JResidual,r5Paired,f,mul_sub,sum_sub_distrib]

set_option maxHeartbeats 600000 in
theorem r5_good_signed (s : Bool) (H M N R d : ℕ) (he : 0 < e) (J : Finset ℕ)
    (hH : ∀ q ∈ J, H.Coprime (q*d)) (hR : ∀ r ∈ r4Rs H R, H.Coprime r)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    (∑ q ∈ J, r5Pairs H N R q d e A ell (r5GoodJJ H M (q*d))) =
      r5BranchResidual s H M N R d e he J A ell 1 +
        r5BranchResidual s H M N R d e he J A ell (-1) := by
  rw [r5_pairs_JJ,r5_phys_reindex s,r5BranchResidual,r5BranchResidual,← r5_residual_split,
    r5Good,sum_filter]
  refine sum_congr rfl fun u hu => ?_
  by_cases hm : u.n ≡ u.b [MOD u.q*d]
  · rw [ite_eq_left hm,mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [r5_jterm A ell he hu (mem_filter.mp hr).1,ite_eq_left hm,mul_assoc]
  · rw [ite_eq_right hm]
    refine sum_eq_zero fun r hr => ?_
    have hr' := (mem_filter.mp hr).1
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hr').1
    have h₂' : H.Coprime r.2 := by
      cases s
      · exact hR _ h₂
      · simp [r5W] at h₂
        simp [h₂]
    have hq := ((r5_physS_iff _).mp hu).1.1
    have hz : r5Sharp H d e he (r5MS M) r5DispersionSchwartzTest M (u.outer d e) r = 0 := by
      by_contra h
      exact hm (r5_sharp_guard he _ _ _ u r (hH _ hq) (hR _ h₁) h₂' h).1
    rw [r5_jterm A ell he hu hr',ite_eq_right hm,hz,sub_zero,mul_zero]

theorem r5_good_signed_dyadic (s : Bool) (k M N R Q : ℕ) (hd : Odd d) (he : 0 < e)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    let H : ℕ := 2^k
    (∑ q ∈ r4Band Q, r5Pairs H N R q d e A ell (r5GoodJJ H M (q*d))) =
      r5BranchResidual s H M N R d e he (r4Band Q) A ell 1 +
        r5BranchResidual s H M N R d e he (r4Band Q) A ell (-1) := by
  intro H
  refine r5_good_signed s H M N R d he _ (fun q hq => ?_) (fun r hr => ?_) A ell
  · exact (Nat.coprime_two_right.mpr ((mem_filter.mp hq).2.1.mul hd)).symm.pow_left k
  · exact (Nat.coprime_two_right.mpr (mem_filter.mp (mem_filter.mp hr).1).2.1).symm.pow_left k

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispGlobal

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_pairs_aux_zero {H N R q d e : ℕ} (hn : ¬ (q*d).Coprime e)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (f : ℕ × ℕ → ℕ × ℕ → ℂ) :
    r5Pairs H N R q d e A ell f = 0 := by
  have hem : r4ZeroCoords H N R q d e = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact hn (Nat.coprime_mul_iff_left.mp (mem_filter.mp hx).2.2.1).1
  rw [r5Pairs,hem,sum_empty]

theorem r5_good_cost_of_branch (s : Bool) (k M N Q D R : ℕ)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (E : ℕ → ℕ → ℝ) :
    let H : ℕ := 2^k
    (∀ d ∈ r4Ds H D, ∀ e, ∀ (he : e ∈ r4Aux H N), ∀ t : ℤ, t = 1 ∨ t = -1 →
      ‖r5BranchResidual s H M N R d e (r4_aux_pos he) (r4Band Q) A ell t‖ ≤ E d e) →
    r5GoodCost H M N Q D R A ell ≤
      ∑ d ∈ r4Ds H D, ∑ e ∈ r4Aux H N, 2 * E d e := by
  intro H h
  let f (q d e : ℕ) := r5Pairs H N R q d e A ell (r5GoodJJ H M (q*d))
  have heq (q d : ℕ) : (∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e), (f q d e).re) =
      ∑ e ∈ r4Aux H N, (f q d e).re := by
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases hm : (q*d).Coprime e
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm]
      unfold f
      rw [r5_pairs_aux_zero hm,Complex.zero_re]
  change (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D, ∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e),
    (f q d e).re) ≤ _
  simp_rw [heq]
  rw [sum_comm]
  refine sum_le_sum fun d hd => ?_
  rw [sum_comm]
  refine sum_le_sum fun e he => ?_
  have hd' := (mem_filter.mp (mem_filter.mp hd).1).2.1
  rw [← Complex.re_sum]
  unfold f
  rw [r5_good_signed_dyadic s k M N R Q hd' (r4_aux_pos he) A ell,Complex.add_re,two_mul]
  exact add_le_add ((Complex.re_le_norm _).trans (h _ hd _ he 1 (Or.inl rfl)))
    ((Complex.re_le_norm _).trans (h _ hd _ he (-1) (Or.inr rfl)))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispScale

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5WSize (s : Bool) (R : ℕ) := if s then R else 1

def r5PhysU (s : Bool) (N R e : ℕ) :=
  (Icc (N*r5WSize s R) (4*N*r5WSize s R)).filter fun c => e.Coprime c

def r5PhysBranch (s : Bool) (H N Q R d e : ℕ) (t : ℤ) :=
  r5Branch d e (r5PhysS s H N R d e (r4Band Q)) t

def r5LengthCap (M Q D R : ℕ) : ℝ := 32 * (Q:ℝ) * D * R * R / M

variable {s : Bool} {H M N Q D R d e F : ℕ} {t : ℤ}

theorem r5_wsize_pos (s : Bool) (hr : 0 < R) : 0 < r5WSize s R := by
  cases s <;> simp [r5WSize,hr]

theorem r5_wsize_bounds {v : ℕ} (h : v ∈ r5W s H R) :
    r5WSize s R ≤ v ∧ v ≤ 2*r5WSize s R := by
  cases s
  · simp [r5W] at h
    simp [r5WSize,h]
  · obtain ⟨hx,hy⟩ := mem_Ico.mp (mem_filter.mp (mem_filter.mp h).1).1
    exact ⟨hx,hy.le⟩

theorem r5_wsize_mul (s : Bool) (R : ℕ) : r5WSize s R * r5WSize (!s) R = R := by
  cases s <;> simp [r5WSize]

theorem r5_physP_bounds {r : ℕ × ℕ} (h : r ∈ r5PhysP s H R e) :
    (R*r5WSize (!s) R ≤ r.1*r.2) ∧ r.1 ≤ 2*R ∧ r.2 ≤ 2*r5WSize (!s) R ∧
      r.1.Coprime r.2 ∧ e.Coprime r.2 := by
  obtain ⟨hp,h₁,h₂,hc⟩ := mem_filter.mp h
  obtain ⟨hr,hw⟩ := mem_product.mp hp
  obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp (mem_filter.mp hr).1).1
  exact ⟨Nat.mul_le_mul hl (r5_wsize_bounds hw).1,hu.le,(r5_wsize_bounds hw).2,hc,h₂.symm⟩

theorem r5_phys_admissible (hn : 1 ≤ N) (hd : d ∈ r4Ds H D) (he : e ∈ r4Aux H N)
    (hf : 2*N ≤ Q*D*r4ZeroE H N*F) (t : ℤ) :
    ∀ p ∈ r5PhysBranch s H N Q R d e t,
      R3Admissible d e t (Icc 1 F) (r4Band Q) (Ioc N (2*N)) (r5W s H R) p := by
  have hd' := (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  refine r5_branch_admissible (N := 2*N) hd' (r4_aux_pos he) ?_ ?_ t
  · intro u hu
    obtain ⟨⟨hq,hn',hb,hw⟩,haux,_,_,_,_,_,hmod,hc,hcw⟩ := (r5_physS_iff _).mp hu
    exact ⟨hq,hn',hw,(mem_filter.mp hq).2.1.pos,hn.trans_lt (mem_Ioc.mp hn').1,(r5_w_odd hw).pos,
      (mem_Ioc.mp hn').2,(mem_Ioc.mp hb).2,hc,hcw.symm,haux,hmod⟩
  · intro u hu
    have hq := ((r5_physS_iff _).mp hu).1.1
    have hl := (mem_Ico.mp (mem_filter.mp hq).1).1
    have hl' := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
    exact hf.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hl hl')
      (r4_zero_aux_mem he).1))

theorem r5_phys_original {p : R3Outer} {J : Finset ℕ}
    (hp : p ∈ r5Branch d e (r5PhysS s H N R d e J) t) :
    p.original ∈ r5PhysS s H N R d e J := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  exact (mem_filter.mp (mem_filter.mp hu).1).1

theorem r5_phys_bounds {p : R3Outer} (hp : p ∈ r5PhysBranch s H N Q R d e t) :
    p.v.1 ∈ r5PhysU s N R e ∧ p.b ∈ Ioc N (2*N) ∧
      Q*r5WSize s R ≤ p.q*p.w ∧ p.q ≤ 2*Q ∧ p.w ≤ 2*r5WSize s R ∧ N < p.n := by
  obtain ⟨⟨hq,hn,hb,hw⟩,_,hne,_,hwe,_⟩ := (r5_physS_iff _).mp (r5_phys_original hp)
  have hq' := mem_Ico.mp (mem_filter.mp hq).1
  have hn' := mem_Ioc.mp hn
  have hw' := r5_wsize_bounds hw
  have hl : p.v.1 ≤ 4*N*r5WSize s R :=
    (Nat.mul_le_mul hn'.2 hw'.2).trans_eq (by ring)
  exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_le_mul hn'.1.le hw'.1,hl⟩,
    hne.symm.mul_right hwe.symm⟩,hb,Nat.mul_le_mul hq'.1 hw'.1,hq'.2.le,hw'.2,hn'.1⟩

theorem r5_length_cap (hd : d ∈ r4Ds H D) {p : R3Outer}
    (hp : p ∈ r5PhysBranch s H N Q R d e t) {r : ℕ × ℕ} (hr : r ∈ r5PhysP s H R e) :
    r5Length d M p r ≤ r5LengthCap M Q D R := by
  obtain ⟨_,_,_,hq,hw,_⟩ := r5_phys_bounds hp
  obtain ⟨_,h₁,h₂,_⟩ := r5_physP_bounds hr
  have hd' := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).2.le
  have h : p.q*d*r.1*(p.w*r.2) ≤ 32*Q*D*R*R := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq hd') h₁)
      (Nat.mul_le_mul hw h₂)).trans_eq ?_
    calc
      _ = 32*Q*D*R*(r5WSize s R*r5WSize (!s) R) := by ring
      _ = _ := by rw [r5_wsize_mul]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg M)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispWeights

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {s : Bool} {H M N Q D R d e F : ℕ} {t : ℤ}
  {A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ} {U V : ℝ}

theorem r5_test_closed (x : ℝ) (hx : x ∉ Set.Icc (1/2:ℝ) (5/2)) :
    r5DispersionSchwartzTest x = 0 := by
  have hg : r5DispersionTest x = 0 := by
    by_contra h
    exact hx (r5DispersionTest_support h)
  rw [r5DispersionSchwartzTest_apply,hg,Complex.ofReal_zero]

theorem r5_test_norm (x : ℝ) : ‖r5DispersionSchwartzTest x‖ ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := r5DispersionTest_mem_unit x
  rw [r5DispersionSchwartzTest_apply, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₁]
  exact h₂

theorem r5_weight_one_Ioc (hn : 0 < N) {b : ℕ} (hb : b ∈ Ioc N (2*N)) : 1 ≤ r5Weight N b := by
  have hp : (0:ℝ) < N := by positivity
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hb
  exact (r5DispersionTest_eq_one ⟨(one_le_div hp).mpr (by exact_mod_cast h₁.le),
    (div_le_iff₀ hp).mpr (by exact_mod_cast h₂)⟩).ge

theorem r5_physA_bound (hu : 0 < U)
    (ha : ∀ n ∈ Ioc N (2*N), |A n| ≤ U) (hv : ∀ r ∈ r4Rs H R, ‖ell d r‖ ≤ V)
    {p : R3Outer} (hp : p ∈ r5PhysBranch s H N Q R d e t) :
    ‖r5PhysA s d A ell p.original‖ ≤ U^2 * (if s then V else 1) := by
  obtain ⟨⟨_,hn,hb,hw⟩,_⟩ := (r5_physS_iff _).mp (r5_phys_original hp)
  simp only [r5PhysA,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul ((mul_le_mul (ha _ hn) (ha _ hb) (abs_nonneg _) hu.le).trans_eq
    (sq _).symm) ?_ (norm_nonneg _) (sq_nonneg _)
  cases s
  · simp
  · simpa only [↓reduceIte,norm_star] using hv _ hw

theorem r5_physC_bound (hv : 0 < V) (hc : ∀ r ∈ r4Rs H R, ‖ell d r‖ ≤ V)
    {r : ℕ × ℕ} (hr : r ∈ r5PhysP s H R e) :
    ‖r5PhysC s d ell r‖ ≤ V * (if s then 1 else V) := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hr).1
  rw [r5PhysC,norm_mul]
  refine mul_le_mul (hc _ h₁) ?_ (norm_nonneg _) hv.le
  cases s
  · simp only [Bool.false_eq_true,↓reduceIte,norm_star]
    exact hc _ h₂
  · simp

theorem r5_shift_bound (hM : 0 < M) (hn : 0 < N)
    {p : R3Outer} (hp : p ∈ r5PhysBranch s H N Q R d e t) :
    |(H:ℝ)/((M:ℝ)*p.n)| ≤ (H:ℝ)/((M:ℝ)*N) := by
  have h := (r5_phys_bounds hp).2.2.2.2.2
  rw [abs_of_nonneg (by positivity)]
  gcongr

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispBranch

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5PhysSquare (s : Bool) (H N R e F B : ℕ) (ξ : ℤ → ℕ × ℕ → ℂ) :=
  r3SecondExponentialSquare B 1 ((H:ℤ)*e) (Icc 1 F)
    (r3Congruent e (r5PhysU s N R e) (r5MS N)) (r5PhysP s H R e) ξ
    (fun v => r5Weight N v.2)

def r5PhysCost (s : Bool) (H M N Q D R d e F k : ℕ) (U V δ Z : ℝ) :=
  U^2 * V^2 * (
    r5CSCost (4*N*r5WSize s R) d M ((R:ℝ)*r5WSize (!s) R) ((Q:ℝ)*r5WSize s R)
      ((H:ℝ)/((M:ℝ)*N)) Z (Icc 1 F) (r4Band Q) (Ioc N (2*N)) (r5W s H R) +
    r5TruncCost r5DispersionSchwartzTest k (r5LengthCap M Q D R) δ
      (Icc 1 F) (r4Band Q) (Ioc N (2*N)) (r5W s H R) (r5PhysP s H R e))

variable {s : Bool} {H M N Q D R d e F B k : ℕ} {t : ℤ}
  {A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ} {U V δ Z : ℝ}

set_option maxHeartbeats 950000 in
theorem r5_branch_estimate (hm : 0 < M) (hn : 0 < N) (hq : 0 < Q) (hr : 0 < R)
    (hd : d ∈ r4Ds H D) (he : e ∈ r4Aux H N) (hs : s = true → e = 1)
    (hf : 2*N ≤ Q*D*r4ZeroE H N*F)
    (hk : 0 < δ) (hb : δ * r5LengthCap M Q D R ≤ B)
    (hu : 0 < U) (hv : 0 < V)
    (ha : ∀ n ∈ Ioc N (2*N), |A n| ≤ U) (hc : ∀ r ∈ r4Rs H R, ‖ell d r‖ ≤ V)
    (hz : ∀ ξ : ℤ → ℕ × ℕ → ℂ,
        (∀ j ∈ r3SignedFrequencies B, ∀ r ∈ r5PhysP s H R e, ‖ξ j r‖ ≤ 1) →
        r5PhysSquare s H N R e F B ξ ≤ Z)
    (ht : t = 1 ∨ t = -1) :
    ‖r5BranchResidual s H M N R d e (r4_aux_pos he) (r4Band Q) A ell t‖ ≤
    r5PhysCost s H M N Q D R d e F k U V δ Z := by
  let S := r5PhysBranch s H N Q R d e t
  have h := r5_phys_admissible (s := s) (R := R) hn hd he hf t
  have hQ : 0 < (Q:ℝ)*r5WSize s R := by exact_mod_cast Nat.mul_pos hq (r5_wsize_pos s hr)
  have hR : 0 < (R:ℝ)*r5WSize (!s) R := by exact_mod_cast Nat.mul_pos hr (r5_wsize_pos (!s) hr)
  have hp (p : R3Outer) (h₁ : p ∈ S) : (Q:ℝ)*r5WSize s R / 2 ≤ (p.q:ℝ)*p.w :=
    (half_le_self hQ.le).trans (by exact_mod_cast (r5_phys_bounds h₁).2.2.1)
  have hp' (r : ℕ × ℕ) (h₁ : r ∈ r5PhysP s H R e) : (R:ℝ)*r5WSize (!s) R ≤ (r.1:ℝ)*r.2 :=
    by exact_mod_cast (r5_physP_bounds h₁).1
  have hslot (p : R3Outer) (h₁ : p ∈ S) : e = 1 ∨ p.w = 1 := by
    by_cases hx : s = true
    · exact Or.inl (hs hx)
    · have hw := (h _ h₁).hw
      exact Or.inr (by simpa [r5W,hx] using hw)
  have hvt (p : R3Outer) (h₁ : p ∈ S) : p.n*p.w ∈ r5PhysU s N R e ∧ p.b ∈ r5MS N := by
    obtain ⟨hv',hb',_⟩ := r5_phys_bounds h₁
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hb'
    exact ⟨hv',mem_Ioc.mpr ⟨by omega,by omega⟩⟩
  have hx (p : R3Outer) (h₁ : p ∈ S) : p.n*p.w ≤ 4*N*r5WSize s R :=
    (mem_Icc.mp (mem_filter.mp (r5_phys_bounds h₁).1).1).2
  have hα : 0 < U^2 * (if s then V else 1) := by split <;> positivity
  have hβ : 0 < V * (if s then 1 else V) := by split <;> positivity
  have h₀ : 0 ≤ r5LengthCap M Q D R := by unfold r5LengthCap; positivity
  refine (r5_paired_CS (a := r5PhysA s d A ell) (c := r5PhysC s d ell)
    (mem_filter.mp (mem_filter.mp hd).1).2.1.pos (r4_aux_pos he) ht h H B
    r5_test_closed r5_test_norm (by exact_mod_cast hm) hR hQ (by positivity) hp
    (fun _ h₁ => r5_shift_bound hm hn h₁) hp' (fun _ h₁ => (r5_physP_bounds h₁).2.2.2.1)
    hα hβ (fun _ h₁ => r5_physA_bound hu ha hc h₁) (fun _ h₁ => r5_physC_bound hv hc h₁)
    hslot _ _ hvt hx (fun v => r5Weight N v.2) (fun _ _ => r5_weight_nonneg _ _)
    (fun _ h₁ => r5_weight_one_Ioc hn (r5_phys_bounds h₁).2.1) hz
    (r5MS M) (r5_sample_support hm) k hk h₀ hb (fun _ h₁ _ h₂ => r5_length_cap hd h₁ h₂)).trans_eq ?_
  unfold r5PhysCost
  congr 1
  split <;> ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispReduction

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5DispU (H N : ℕ) := 1 + (Real.log H * r3Tau (2*N))^4
def r5DispV (J D R : ℕ) := 1 + (r3Tau (2*D):ℝ)^J * (r3Tau (2*R):ℝ)^J

variable {H M N Q D R d e F B k J P : ℕ}
  {A A₀ : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}

theorem r5_coefA (hp : R4Physical H P M N A₀ A) (n : ℕ) (hn : n ∈ Ioc N (2*N)) :
    |A n| ≤ r5DispU H N := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
  have ht := r3Tau_bound (Nat.zero_lt_of_lt h₁) h₂
  unfold r5DispU
  have hl := Real.log_natCast_nonneg H
  refine (hp.shortWeight n).trans (le_add_of_nonneg_of_le zero_le_one ?_)
  gcongr

theorem r5_coefC (hv : R4Lambda J D R H ell) (hd : d ∈ r4Ds H D)
    (r : ℕ) (hr : r ∈ r4Rs H R) : ‖ell d r‖ ≤ r5DispV J D R := by
  have hd' := mem_filter.mp (mem_filter.mp hd).1
  have hr' := mem_filter.mp (mem_filter.mp hr).1
  have ht := r3Tau_bound hd'.2.1.pos (mem_Ico.mp hd'.1).2.le
  have ht' := r3Tau_bound hr'.2.1.pos (mem_Ico.mp hr'.1).2.le
  unfold r5DispV
  refine (hv _ hd _ hr).trans (le_add_of_nonneg_of_le zero_le_one ?_)
  gcongr

def r5DispShort (H N : ℕ) := decide (Real.log N / Real.log H < 4399/10000)

theorem r5_disp_short_aux (he : e ∈ r4Aux H N) (h : r5DispShort H N = true) : e = 1 := by
  have h' := of_decide_eq_true h
  simpa [r4Aux,h'] using he

theorem r5_good_cost_of_square {δ : ℝ} (j : ℕ) (Z : ℕ → ℝ)
    (hp : R4Physical (2^k) P M N A₀ A)
    (hsc : R4Scale (2^k) (r4X (2^k) N) Q D R)
    (hv : R4Lambda J D R (2^k) ell)
    (hf : 2*N ≤ Q*D*r4ZeroE (2^k) N*F)
    (hk : 0 < δ) (hb : δ * r5LengthCap M Q D R ≤ B) :
    let H : ℕ := 2^k
    let s := r5DispShort H N
    (∀ e ∈ r4Aux H N, ∀ ξ : ℤ → ℕ × ℕ → ℂ,
        (∀ n ∈ r3SignedFrequencies B, ∀ r ∈ r5PhysP s H R e, ‖ξ n r‖ ≤ 1) →
        r5PhysSquare s H N R e F B ξ ≤ Z e) →
    r5GoodCost H M N Q D R A ell ≤
      ∑ d ∈ r4Ds H D, ∑ e ∈ r4Aux H N,
        2*r5PhysCost s H M N Q D R d e F j (r5DispU H N) (r5DispV J D R) δ (Z e) := by
  intro H s hz
  refine r5_good_cost_of_branch s k M N Q D R A ell
    (fun d e => r5PhysCost s H M N Q D R d e F j (r5DispU H N) (r5DispV J D R) δ (Z e)) ?_
  intro d hd e he t ht
  have hu : 0 < r5DispU H N := by unfold r5DispU; positivity
  have hv' : 0 < r5DispV J D R := by unfold r5DispV; positivity
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  exact r5_branch_estimate (hn.trans_le hp.order) hn hsc.qpos hsc.rpos hd he
    (r5_disp_short_aux he) hf hk hb hu hv' (r5_coefA hp) (r5_coefC hv hd) (hz _ he) ht

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispPartition

-/
section
open Finset
open scoped BigOperators

namespace Goldbach.Dyadic2k.HighModulus.R3Partition

private def fitsColor {β : Type*} (l r color : Finset β) : Prop :=
  l ⊆ color ∧ Disjoint color r

private theorem color_count {β : Type*} [DecidableEq β]
    (P l r : Finset β) (K : ℕ) (hP : l ∪ r ⊆ P) (hD : Disjoint l r) (hK : (l ∪ r).card ≤ K) :
    letI := Classical.propDecidable
    P.powerset.card ≤ 2 ^ K * ((P.powerset).filter (fitsColor l r)).card := by
  classical
  let V := (P \ (l ∪ r)).powerset
  let f (s : Finset β) := l ∪ s
  have hinj : Set.InjOn f (↑V : Set (Finset β)) := by
    intro A hA B hB h
    have hA' := Finset.mem_powerset.mp hA
    have hB' := Finset.mem_powerset.mp hB
    ext x
    by_cases hx : x ∈ l
    · have hN : x ∉ P \ (l ∪ r) := fun h' =>
        (Finset.mem_sdiff.mp h').2 (Finset.mem_union_left r hx)
      exact iff_of_false (fun hh => hN (hA' hh)) (fun hh => hN (hB' hh))
    · change l ∪ A = l ∪ B at h
      simpa only [Finset.mem_union, hx, false_or] using (show x ∈ l ∪ A ↔ x ∈ l ∪ B from h ▸ Iff.rfl)
  have hImage : V.image f ⊆ P.powerset.filter (fitsColor l r) := by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    have hB' := Finset.mem_powerset.mp hB
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · exact Finset.union_subset (Finset.subset_union_left.trans hP) (hB'.trans Finset.sdiff_subset)
    · refine ⟨Finset.subset_union_left, Finset.disjoint_left.mpr ?_⟩
      intro x hx₁ hx₂
      rcases Finset.mem_union.mp hx₁ with hx₁ | hx₁
      · exact Finset.disjoint_left.mp hD hx₁ hx₂
      · exact (Finset.mem_sdiff.mp (hB' hx₁)).2 (Finset.mem_union_right l hx₂)
  have hCard : V.card ≤ (P.powerset.filter (fitsColor l r)).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hImage
  calc
    P.powerset.card = 2 ^ ((P \ (l ∪ r)).card + (l ∪ r).card) := by
      rw [Finset.card_powerset, Finset.card_sdiff_add_card_eq_card hP]
    _ ≤ 2 ^ ((P \ (l ∪ r)).card + K) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hK _)
    _ = 2 ^ K * V.card := by rw [pow_add, mul_comm]; congr 1; exact (Finset.card_powerset _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hCard

private theorem exists_color_hits {α β : Type*} [DecidableEq β]
    (U : Finset α) (P : Finset β) (l r : α → Finset β) (K : ℕ)
    (hP : ∀ a ∈ U, l a ∪ r a ⊆ P) (hD : ∀ a ∈ U, Disjoint (l a) (r a))
    (hK : ∀ a ∈ U, (l a ∪ r a).card ≤ K) :
    letI := Classical.propDecidable
    ∃ c ∈ P.powerset, U.card ≤ 2 ^ K * (U.filter (fun a => fitsColor (l a) (r a) c)).card := by
  classical
  let Q := P.powerset
  let B := 2 ^ K
  let hits (c : Finset β) := (U.filter (fun a => fitsColor (l a) (r a) c)).card
  have hCount : Q.card * U.card ≤ B * ∑ c ∈ Q, hits c := by
    calc
      Q.card * U.card = ∑ a ∈ U, Q.card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        rfl
      _ ≤ ∑ a ∈ U, B * (Q.filter (fitsColor (l a) (r a))).card :=
        Finset.sum_le_sum (fun a ha => color_count P (l a) (r a) K (hP a ha) (hD a ha) (hK a ha))
      _ = B * ∑ c ∈ Q, hits c := by
        rw [Finset.mul_sum]
        simp only [hits, Finset.card_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
  change ∃ c ∈ Q, U.card ≤ B * hits c
  by_contra! h
  have hLess : (∑ c ∈ Q, B * hits c) < ∑ c ∈ Q, U.card :=
    Finset.sum_lt_sum (fun c hc => (h c hc).le) ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _),
      h ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))⟩
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hLess
  exact (not_lt_of_ge hCount) hLess

private theorem exists_partial_color_cover {α β : Type*} [DecidableEq β]
    (U : Finset α) (P : Finset β) (l r : α → Finset β) (K : ℕ)
    (hP : ∀ a ∈ U, l a ∪ r a ⊆ P) (hD : ∀ a ∈ U, Disjoint (l a) (r a))
    (hK : ∀ a ∈ U, (l a ∪ r a).card ≤ K) (t : ℕ) :
    ∃ V ⊆ U, ∃ C : Finset (Finset β), C.card ≤ t ∧
      (∀ a ∈ U, a ∈ V ∨ ∃ c ∈ C, fitsColor (l a) (r a) c) ∧
      (2 ^ K + t) * V.card ≤ 2 ^ K * U.card := by
  classical
  induction t with
  | zero =>
    exact ⟨U, Finset.Subset.refl _, ∅, by simp, fun a ha => Or.inl ha, by simp⟩
  | succ t IH =>
    obtain ⟨V, hVU, C, hC, hCov, hCount⟩ := IH
    obtain ⟨c, _, hc⟩ := exists_color_hits V P l r K
      (fun a ha => hP a (hVU ha)) (fun a ha => hD a (hVU ha)) (fun a ha => hK a (hVU ha))
    let G := V.filter (fun a => fitsColor (l a) (r a) c)
    let W := V \ G
    have hWV : W ⊆ V := Finset.sdiff_subset
    have hCard : W.card + G.card = V.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    refine ⟨W, hWV.trans hVU, insert c C, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hC 1), ?_, ?_⟩
    · intro a ha
      rcases hCov a ha with hV | ⟨d, hd, hFit⟩
      · by_cases hG : a ∈ G
        · exact Or.inr ⟨c, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hG).2⟩
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hV, hG⟩)
      · exact Or.inr ⟨d, Finset.mem_insert_of_mem hd, hFit⟩
    · have hWG : W.card ≤ 2 ^ K * G.card := (Finset.card_le_card hWV).trans hc
      calc
        (2 ^ K + t.succ) * W.card = (2 ^ K + t) * W.card + W.card := by rw [Nat.succ_eq_add_one, ← add_assoc, add_mul, one_mul]
        _ ≤ (2 ^ K + t) * W.card + 2 ^ K * G.card := Nat.add_le_add_left hWG _
        _ ≤ (2 ^ K + t) * W.card + (2 ^ K + t) * G.card :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
        _ = (2 ^ K + t) * V.card := by rw [← mul_add, hCard]
        _ ≤ _ := hCount

private theorem exists_color_cover_aux {α β : Type*} [DecidableEq β]
    (U : Finset α) (P : Finset β) (l r : α → Finset β) (K : ℕ)
    (hP : ∀ a ∈ U, l a ∪ r a ⊆ P) (hD : ∀ a ∈ U, Disjoint (l a) (r a))
    (hK : ∀ a ∈ U, (l a ∪ r a).card ≤ K) (t : ℕ) (hSize : U.card < 2 ^ t) :
    ∃ C : Finset (Finset β), C.card ≤ 2 ^ K * t ∧ ∀ a ∈ U, ∃ c ∈ C, fitsColor (l a) (r a) c := by
  classical
  induction t generalizing U with
  | zero =>
    have hU : U = ∅ := Finset.card_eq_zero.mp (by simpa using hSize)
    exact ⟨∅, by simp, by simp [hU]⟩
  | succ t IH =>
    let B := 2 ^ K
    have hB : 0 < B := by dsimp [B]; positivity
    obtain ⟨V, hVU, C, hC, hCov, hCount⟩ := exists_partial_color_cover U P l r K hP hD hK B
    have hHalf : 2 * V.card ≤ U.card := by
      have hMul : B * (2 * V.card) ≤ B * U.card :=
        (show B * (2 * V.card) = (2 ^ K + B) * V.card by dsimp [B]; ring).trans_le hCount
      by_contra! h
      exact (not_lt_of_ge hMul) ((Nat.mul_lt_mul_left hB).2 h)
    have hV : V.card < 2 ^ t := by
      apply (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp
      exact (hHalf.trans_lt hSize).trans_eq (by rw [pow_succ, mul_comm])
    obtain ⟨D, hDC, hD'⟩ := IH V (fun a ha => hP a (hVU ha)) (fun a ha => hD a (hVU ha))
      (fun a ha => hK a (hVU ha)) hV
    refine ⟨C ∪ D, ?_, ?_⟩
    · exact (Finset.card_union_le _ _).trans ((Nat.add_le_add hC hDC).trans_eq
        (by dsimp [B]; simp only [mul_add, mul_one, add_comm]))
    · intro a ha
      rcases hCov a ha with hAV | ⟨c, hc, hFit⟩
      · obtain ⟨d, hd, hFit⟩ := hD' a hAV
        exact ⟨d, Finset.mem_union_right C hd, hFit⟩
      · exact ⟨c, Finset.mem_union_left D hc, hFit⟩

 
 
theorem exists_finite_crossDisjoint_color_cover {α β : Type*} [DecidableEq β]
    (U : Finset α) (l r : α → Finset β) (K : ℕ)
    (hD : ∀ a ∈ U, Disjoint (l a) (r a)) (hK : ∀ a ∈ U, (l a ∪ r a).card ≤ K) :
    ∃ C : Finset (Finset β), C.card ≤ 2 ^ K * (Nat.log 2 U.card + 1) ∧
      ∀ a ∈ U, ∃ c ∈ C, l a ⊆ c ∧ Disjoint c (r a) := by
  let P := U.biUnion (fun a => l a ∪ r a)
  have hP (a : α) (ha : a ∈ U) : l a ∪ r a ⊆ P := fun _ h => Finset.mem_biUnion.mpr ⟨a, ha, h⟩
  exact exists_color_cover_aux U P l r K hP hD hK _ (Nat.lt_pow_succ_log_self (by decide) _)

 
 
theorem exists_ablCrossCoprimePartition_of_ne_zero (R : Finset (ℕ × ℕ)) (K : ℕ)
    (hNonzero : ∀ p ∈ R, p.1 ≠ 0 ∧ p.2 ≠ 0) (hCop : ∀ p ∈ R, p.1.Coprime p.2)
    (hK : ∀ p ∈ R, (p.1 * p.2).primeFactors.card ≤ K) :
    ∃ J ≤ 2 ^ K * (Nat.log 2 R.card + 1), ∃ label : (↥R) → Fin J,
      ∀ p q, label p = label q → p.val.1.Coprime q.val.2 := by
  classical
  let l (p : ℕ × ℕ) := p.1.primeFactors
  let r (p : ℕ × ℕ) := p.2.primeFactors
  obtain ⟨C, hC, hCov⟩ := exists_finite_crossDisjoint_color_cover R l r K
    (fun p hp => (hCop p hp).disjoint_primeFactors)
    (fun p hp => by simpa only [l, r, ← (hCop p hp).primeFactors_mul] using hK p hp)
  let c (p : ↥R) : ↥C := ⟨(hCov p.val p.property).choose, (hCov p.val p.property).choose_spec.1⟩
  have hc (p : ↥R) : l p.val ⊆ (c p).val ∧ Disjoint (c p).val (r p.val) :=
    (hCov p.val p.property).choose_spec.2
  let e := Fintype.equivFin (↥C)
  refine ⟨Fintype.card (↥C), by simpa only [Fintype.card_coe] using hC, e ∘ c, ?_⟩
  intro p q heq
  have hEq : c p = c q := e.injective heq
  apply (Nat.disjoint_primeFactors (hNonzero p.val p.property).1 (hNonzero q.val q.property).2).mp
  exact Finset.disjoint_left.mpr fun a ha hq =>
    Finset.disjoint_left.mp (hc q).2 (hEq ▸ (hc p).1 ha) hq

 
 
theorem exists_ablCrossCoprimeFinsetPartition_of_ne_zero (R : Finset (ℕ × ℕ)) (K : ℕ)
    (hNonzero : ∀ p ∈ R, p.1 ≠ 0 ∧ p.2 ≠ 0) (hCop : ∀ p ∈ R, p.1.Coprime p.2)
    (hK : ∀ p ∈ R, (p.1 * p.2).primeFactors.card ≤ K) :
    ∃ J ≤ 2 ^ K * (Nat.log 2 R.card + 1), ∃ C : Fin J → Finset (ℕ × ℕ),
      Finset.univ.biUnion C = R ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      ∀ i p, p ∈ C i → ∀ q ∈ C i, p.1.Coprime q.2 := by
  classical
  obtain ⟨J, hJ, label, hLabel⟩ := exists_ablCrossCoprimePartition_of_ne_zero R K hNonzero hCop hK
  let C (i : Fin J) := R.filter (fun p => ∃ hp : p ∈ R, label ⟨p, hp⟩ = i)
  have hC (i : Fin J) (p : ℕ × ℕ) : p ∈ C i ↔ ∃ hp : p ∈ R, label ⟨p, hp⟩ = i := by
    constructor
    · exact fun hp => (Finset.mem_filter.mp hp).2
    · rintro ⟨hp, he⟩
      exact Finset.mem_filter.mpr ⟨hp, hp, he⟩
  refine ⟨J, hJ, C, ?_, ?_, ?_⟩
  · ext p
    constructor
    · intro hp
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
      exact ((hC i p).mp hi).choose
    · intro hp
      exact Finset.mem_biUnion.mpr ⟨label ⟨p, hp⟩, Finset.mem_univ _, (hC _ _).mpr ⟨hp, rfl⟩⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    obtain ⟨hp, hpi⟩ := (hC i p).mp hpi
    obtain ⟨_, hpj⟩ := (hC j p).mp hpj
    exact hij (hpi.symm.trans hpj)
  · intro i p hp q hq
    obtain ⟨hp', hp⟩ := (hC i p).mp hp
    obtain ⟨hq', hq⟩ := (hC i q).mp hq
    exact hLabel ⟨p, hp'⟩ ⟨q, hq'⟩ (hp.trans hq.symm)

end Goldbach.Dyadic2k.HighModulus.R3Partition

namespace Goldbach.Dyadic2k.HighModulus

theorem r3_omega_tau {n : ℕ} (hn : 0 < n) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn.ne', ← prod_const]
  refine prod_le_prod fun p hp => ?_
  have h := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne'
    (Nat.dvd_of_mem_primeFactors hp)
  omega

 
 
theorem r3_partition (P : Finset (ℕ × ℕ)) {X : ℕ}
    (hp : ∀ p ∈ P, 0 < p.1*p.2 ∧ p.1*p.2 ≤ X ∧ p.1.Coprime p.2) :
    ∃ J ≤ r3Tau X * (Nat.log 2 P.card + 1), ∃ C : Fin J → Finset (ℕ × ℕ),
      univ.biUnion C = P ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      ∀ i, ∀ p ∈ C i, ∀ q ∈ C i, (p.1 * q.1).Coprime (p.2 * q.2) := by
  by_cases h : P.Nonempty
  · let K := P.sup (fun p => (p.1*p.2).primeFactors.card)
    obtain ⟨p, hmem, he⟩ := Finset.exists_mem_eq_sup P h (fun p => (p.1*p.2).primeFactors.card)
    have hK : 2^K ≤ r3Tau X := by
      unfold K
      rw [he]
      exact (r3_omega_tau (hp _ hmem).1).trans (r3Tau_bound (hp _ hmem).1 (hp _ hmem).2.1)
    obtain ⟨J, hJ, C, hC, hd, hx⟩ :=
      R3Partition.exists_ablCrossCoprimeFinsetPartition_of_ne_zero P K
        (fun p h => ⟨(Nat.pos_of_mul_pos_right (hp p h).1).ne',
          (Nat.pos_of_mul_pos_left (hp p h).1).ne'⟩)
        (fun p h => (hp _ h).2.2)
        (fun p h => le_sup (f := fun q : ℕ × ℕ => (q.1*q.2).primeFactors.card) h)
    refine ⟨J, hJ.trans (Nat.mul_le_mul_right _ hK), C, hC, hd, ?_⟩
    intro i p h₁ q h₂
    exact ((hx i p h₁ p h₁).mul_right (hx i p h₁ q h₂)).mul_left
      ((hx i q h₂ p h₁).mul_right (hx i q h₂ q h₂))
  · refine ⟨0, Nat.zero_le _, (fun _ => ∅), by simp [not_nonempty_iff_eq_empty.mp h], ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i

 
 
theorem r3_partition_sq {J : ℕ} {P : Finset (ℕ × ℕ)} {C : Fin J → Finset (ℕ × ℕ)}
    (hC : univ.biUnion C = P) (hd : Pairwise (fun i j => Disjoint (C i) (C j)))
    (f : ℕ × ℕ → ℂ) :
    ‖∑ p ∈ P, f p‖^2 ≤ (J:ℝ) * ∑ i, ‖∑ p ∈ C i, f p‖^2 := by
  rw [← hC, sum_biUnion (fun i _ j _ hij => hd hij)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin J)) (fun _ => (1:ℝ))
    (fun i => ‖∑ p ∈ C i, f p‖)

end Goldbach.Dyadic2k.HighModulus

namespace Goldbach.Dyadic2k.HighModulus

 
 
theorem r3_square_partition {P : Finset (ℕ × ℕ)} {X : ℕ}
    (hp : ∀ p ∈ P, 0 < p.1*p.2 ∧ p.1*p.2 ≤ X ∧ p.1.Coprime p.2)
    (B e : ℕ) (H : ℤ) (F : Finset ℕ) (V : Finset (ℕ × ℕ))
    (ξ : ℤ → ℕ × ℕ → ℂ) (Ψ : ℕ × ℕ → ℝ) (hΨ : ∀ v ∈ V, 0 ≤ Ψ v) :
    ∃ J ≤ r3Tau X * (Nat.log 2 P.card + 1), ∃ C : Fin J → Finset (ℕ × ℕ),
      univ.biUnion C = P ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      (∀ i, ∀ p ∈ C i, ∀ q ∈ C i, (p.1 * q.1).Coprime (p.2 * q.2)) ∧
      r3SecondExponentialSquare B e H F V P ξ Ψ ≤
        (J:ℝ) * ∑ i, r3SecondExponentialSquare B e H F V (C i) ξ Ψ := by
  obtain ⟨J,hJ,C,hC,hd,hx⟩ := r3_partition P hp
  refine ⟨J,hJ,C,hC,hd,hx,?_⟩
  unfold r3SecondExponentialSquare
  rw [sum_comm (s := univ) (t := F), mul_sum]
  apply sum_le_sum
  intro f _
  rw [sum_comm (s := univ), mul_sum]
  apply sum_le_sum
  intro p hv
  let w (r : ℕ × ℕ) := if p.1.Coprime r.1 ∧ p.2.Coprime r.2 then
    ∑ h ∈ r3SignedFrequencies B, ξ h r *
      dispersionInversePhase (p.1 * r.2) (H * e * f * h) (p.2 * r.1) else 0
  rw [← mul_sum, mul_left_comm (J:ℝ)]
  simp only [sum_filter]
  exact mul_le_mul_of_nonneg_left (r3_partition_sq hC hd w) (hΨ _ (mem_filter.mp hv).1)

end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispCover

-/
section
open Finset
open scoped ContDiff
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5CW (x : ℝ) :=
  Real.smoothTransition (20 * (x-1)) * Real.smoothTransition (20 * (2-x))

theorem r5_CW_smooth : ContDiff ℝ ∞ r5CW :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem r5_CW_unit (x : ℝ) : 0 ≤ r5CW x ∧ r5CW x ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩

theorem r5_CW_support {x : ℝ} (hx : r5CW x ≠ 0) : 1 ≤ x ∧ x ≤ 2 := by
  constructor
  · by_contra! h
    exact hx (by rw [r5CW,Real.smoothTransition.zero_of_nonpos (by linarith : 20*(x-1) ≤ 0),
      zero_mul])
  · by_contra! h
    exact hx (by rw [r5CW,Real.smoothTransition.zero_of_nonpos (by linarith : 20*(2-x) ≤ 0),
      mul_zero])

theorem r5_CW_one {C c : ℕ} (hC : 0 < C) (h₁ : 21*C ≤ 20*c) (h₂ : 20*c ≤ 39*C) :
    r5CW ((c:ℝ)/C) = 1 := by
  have hC' : (0:ℝ) < C := by positivity
  have hl : 21/20 ≤ (c:ℝ)/C := (le_div_iff₀ hC').mpr (by
    have hx : 21*(C:ℝ) ≤ 20*c := by exact_mod_cast h₁
    linarith)
  have hu : (c:ℝ)/C ≤ 39/20 := (div_le_iff₀ hC').mpr (by
    have hx : 20*(c:ℝ) ≤ 39*C := by exact_mod_cast h₂
    linarith)
  rw [r5CW, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

def r5Centers (X : ℕ) : Finset ℕ := {9*X/10,3*X/2,5*X/2}

theorem r5_centers_range {X C : ℕ} (hX : 20 ≤ X) (hc : C ∈ r5Centers X) :
    0 < C ∧ X/2 ≤ C ∧ C ≤ 3*X := by
  simp only [r5Centers,mem_insert,mem_singleton] at hc
  omega

theorem r5_centers_cover {X c : ℕ} (hX : 20 ≤ X) (hc : c ∈ Icc X (4*X)) :
    ∃ C ∈ r5Centers X, c ∈ Icc C (2*C) ∧ r5CW ((c:ℝ)/C) = 1 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hc
  have h : ∃ C ∈ r5Centers X, 21*C ≤ 20*c ∧ 20*c ≤ 39*C := by
    by_cases ha : 20*c ≤ 39*(9*X/10)
    · exact ⟨9*X/10,by simp [r5Centers],by omega,ha⟩
    by_cases hb : 20*c ≤ 39*(3*X/2)
    · exact ⟨3*X/2,by simp [r5Centers],by omega,hb⟩
    exact ⟨5*X/2,by simp [r5Centers],by omega,by omega⟩
  obtain ⟨C,hC,h₁,h₂⟩ := h
  exact ⟨C,hC,mem_Icc.mpr (by omega),r5_CW_one (r5_centers_range hX hC).1 h₁ h₂⟩

def r5CSlot (C e : ℕ) := (Icc C (2*C)).filter fun c => e.Coprime c

theorem r5_CW_support_slot {C c : ℕ} (hC : 0 < C) (h : c ∉ Icc C (2*C)) :
    r5CW ((c:ℝ)/C) = 0 := by
  by_contra hx
  obtain ⟨hl,hu⟩ := r5_CW_support hx
  have hp : (0:ℝ) < C := by positivity
  exact h (mem_Icc.mpr ⟨by exact_mod_cast (one_le_div hp).mp hl,
    by exact_mod_cast (div_le_iff₀ hp).mp hu⟩)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispMajorant

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_sum_cover {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (D : Finset ℕ) (T : ℕ → Finset ι) (f : ι → ℝ) (g : ℕ → ι → ℝ)
    (hg : ∀ C x, 0 ≤ g C x) (h : ∀ x ∈ S, ∃ C ∈ D, x ∈ T C ∧ f x ≤ g C x) :
    (∑ x ∈ S, f x) ≤ ∑ C ∈ D, ∑ x ∈ T C, g C x := by
  calc
    _ ≤ ∑ x ∈ S, ∑ C ∈ D, if x ∈ T C then g C x else 0 := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨C,hc,hx',hle⟩ := h x hx
      exact (hle.trans_eq (ite_eq_left hx').symm).trans
        (single_le_sum (f := fun i => if x ∈ T i then g i x else 0)
          (fun i _ => ite_nonneg (hg _ _) le_rfl) hc)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun C _ => ?_
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2) (fun x _ _ => hg C x)

def r5SmoothSquare (H N e F B C : ℕ) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) :=
  r3SecondExponentialSquare B 1 ((H:ℤ)*e) (Icc 1 F)
    (r3Congruent e (r5CSlot C e) (r5MS N)) P ξ
    (fun v => r5CW ((v.1:ℝ)/C) * r5Weight N v.2)

variable {s : Bool} {H N R e F B : ℕ}

theorem r5_smooth_majorant (hX : 20 ≤ N*r5WSize s R) (F B : ℕ)
    (ξ : ℤ → ℕ × ℕ → ℂ) :
    r5PhysSquare s H N R e F B ξ ≤
      ∑ C ∈ r5Centers (N*r5WSize s R), r5SmoothSquare H N e F B C (r5PhysP s H R e) ξ := by
  unfold r5PhysSquare r5SmoothSquare
  simp_rw [← r3_inner_square]
  apply r5_sum_cover
  · exact fun C x => mul_nonneg (mul_nonneg (r5_CW_unit _).1 (r5_weight_nonneg _ _)) (sq_nonneg _)
  intro x hx
  obtain ⟨hf,hp⟩ := mem_product.mp hx
  obtain ⟨hv,hcop⟩ := mem_filter.mp hp
  obtain ⟨hv,hmode⟩ := mem_filter.mp hv
  obtain ⟨hc,hb⟩ := mem_product.mp hv
  obtain ⟨hr,he⟩ := mem_filter.mp hc
  rw [mul_assoc 4] at hr
  obtain ⟨C,hC,h₁,h₂⟩ := r5_centers_cover hX hr
  refine ⟨C,hC,mem_product.mpr ⟨hf,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_filter.mpr ⟨h₁,he⟩,hb⟩,hmode⟩,hcop⟩⟩,?_⟩
  rw [h₂,one_mul]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispColors

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5ColorCost (s : Bool) (H R e : ℕ) :=
  (((r3Tau (4*R*r5WSize (!s) R) * (Nat.log 2 (r5PhysP s H R e).card + 1) : ℕ):ℝ))^2

def r5SquareBound (s : Bool) (H N R e : ℕ) (L : ℕ → ℝ) :=
  ∑ C ∈ r5Centers (N*r5WSize s R), r5ColorCost s H R e * L C

variable {s : Bool} {H N R e F B C : ℕ} {ξ : ℤ → ℕ × ℕ → ℂ}

theorem r5_smooth_color (hr : 0 < R) {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ P ⊆ r5PhysP s H R e,
      (∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2)) →
      r5SmoothSquare H N e F B C P ξ ≤ L) :
    r5SmoothSquare H N e F B C (r5PhysP s H R e) ξ ≤ r5ColorCost s H R e * L := by
  have hp (p : ℕ × ℕ) (hp : p ∈ r5PhysP s H R e) :
      0 < p.1*p.2 ∧ p.1*p.2 ≤ 4*R*r5WSize (!s) R ∧ p.1.Coprime p.2 := by
    obtain ⟨hv,h₁,h₂,hc,_⟩ := r5_physP_bounds hp
    exact ⟨(Nat.mul_pos hr (r5_wsize_pos (!s) hr)).trans_le hv,
      (Nat.mul_le_mul h₁ h₂).trans_eq (by ring),hc⟩
  let W (v : ℕ × ℕ) := r5CW ((v.1:ℝ)/C)*r5Weight N v.2
  obtain ⟨J,hJ,T,hT,_,hx,hs⟩ := r3_square_partition hp B 1 ((H:ℤ)*e) (Icc 1 F)
    (r3Congruent e (r5CSlot C e) (r5MS N)) ξ W
    (fun _ _ => mul_nonneg (r5_CW_unit _).1 (r5_weight_nonneg _ _))
  have ht (i : Fin J) : T i ⊆ r5PhysP s H R e := by
    intro x hp
    rw [← hT]
    exact mem_biUnion.mpr ⟨i,mem_univ i,hp⟩
  refine hs.trans ((mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun i _ => h _ (ht i) (hx i)) (Nat.cast_nonneg J)).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hJ) 2) hl

theorem r5_square_bound (hr : 0 < R) (hX : 20 ≤ N*r5WSize s R) {L : ℕ → ℝ}
    (hl : ∀ C ∈ r5Centers (N*r5WSize s R), 0 ≤ L C)
    (hξ : ∀ j ∈ r3SignedFrequencies B, ∀ r ∈ r5PhysP s H R e, ‖ξ j r‖ ≤ 1)
    (h : ∀ C ∈ r5Centers (N*r5WSize s R), ∀ P ⊆ r5PhysP s H R e,
      (∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2)) →
      (∀ j ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ j r‖ ≤ 1) →
      r5SmoothSquare H N e F B C P ξ ≤ L C) :
    r5PhysSquare s H N R e F B ξ ≤ r5SquareBound s H N R e L := by
  refine (r5_smooth_majorant hX F B ξ).trans (sum_le_sum fun C hc => ?_)
  exact r5_smooth_color hr (hl _ hc) (fun P hp hx =>
    h _ hc _ hp hx (fun j hj r hr' => hξ j hj r (hp hr')))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispDyads

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

def r3Bucket (S : Finset ℕ) (u : ℕ) := S.filter fun m => Nat.clog 2 m = u
def r3Width (u : ℕ) := (2:ℝ)^u / 2

theorem r3_bucket_box {S : Finset ℕ} (hS : ∀ m ∈ S, 0 < m) (u : ℕ) :
    freqBox (r3Bucket S u) (r3Width u) := by
  constructor
  · exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by norm_num)
  intro m hm
  obtain ⟨hm, hu⟩ := mem_filter.mp hm
  rw [← hu, r3Width]
  constructor
  · rw [div_lt_iff₀ (by norm_num)]
    have h : 2^Nat.clog 2 m < m*2 := by
      by_cases h : 1 < m
      · have hpos := Nat.clog_pos (by decide : 1 < 2) h
        calc
          _ = 2^(Nat.clog 2 m - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hpos]
          _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.pow_pred_clog_lt_self _ h) (by decide)
      · have h₀ := hS m hm
        rw [show m = 1 by omega, Nat.clog_one_right]
        decide
    exact_mod_cast h
  · rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m

theorem r3_bucket_sum {S : Finset ℕ} {k : ℕ} (hS : ∀ m ∈ S, m ≤ 2^k)
    (f : ℕ → ℂ) :
    ∑ m ∈ S, f m = ∑ u ∈ range (k+1), ∑ m ∈ r3Bucket S u, f m :=
  (sum_fiberwise_of_maps_to (g := Nat.clog 2) (t := range (k+1))
    (fun m hm => mem_range.mpr (Nat.lt_succ_of_le (Nat.clog_le_of_le_pow (hS m hm)))) f).symm

theorem r3_geo_dyads (r σ : ℕ) (s t : ℤ) (H : ℕ) (I S T : Finset ℕ)
    (w : ℕ → ℕ → ℂ) (a b : ℕ → ℂ) {k : ℕ}
    (hS : ∀ m ∈ S, m ≤ 2^k) (hT : ∀ n ∈ T, n ≤ 2^k) :
    r3GeoBox r σ s t H I S T w a b =
      ∑ u ∈ range (k+1), ∑ v ∈ range (k+1),
        r3GeoBox r σ s t H I (r3Bucket S u) (r3Bucket T v) w a b := by
  unfold r3GeoBox
  rw [r3_bucket_sum hS]
  apply sum_congr rfl
  intro u _
  rw [sum_comm (s := range (k+1)) (t := r3Bucket S u)]
  exact sum_congr rfl fun _ _ => r3_bucket_sum hT _

theorem r3_geo_dyads_le (r σ : ℕ) (s t : ℤ) (H : ℕ) (I S T : Finset ℕ)
    (w : ℕ → ℕ → ℂ) (e : ℕ) [NeZero e] (b : ℕ → ℂ) {k : ℕ}
    (hS : ∀ m ∈ S, m ≤ 2^k) (hT : ∀ n ∈ T, n ≤ 2^k)
    {L : ℝ} (hL : 0 ≤ L)
    (hgeo : ∀ u ∈ range (k+1), ∀ v ∈ range (k+1),
      ‖r3GeoBox r σ s t H I (r3Bucket S u) (r3Bucket T v) w (r3DispLeft e σ t) b‖ ≤
        L * Real.sqrt (coeffSq (r3Bucket S u) (r3DispLeft e σ t)) *
          Real.sqrt (coeffSq (r3Bucket T v) b)) :
    ‖r3GeoBox r σ s t H I S T w (r3DispLeft e σ t) b‖ ≤
      ((k:ℝ)+1)^2 * (L * Real.sqrt S.card * Real.sqrt (coeffSq T b)) := by
  rw [r3_geo_dyads r σ s t H I S T w _ _ hS hT]
  let M := L * Real.sqrt S.card * Real.sqrt (coeffSq T b)
  calc
    _ ≤ ∑ _u ∈ range (k+1), ∑ _v ∈ range (k+1), M := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun u hu => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun v hv => ?_)
      refine (hgeo u hu v hv).trans ?_
      rw [r3_left_sq]
      have hv' : coeffSq (r3Bucket T v) b ≤ coeffSq T b :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      have hu' : (r3Bucket S u).card ≤ S.card := card_filter_le _ _
      unfold M
      gcongr
    _ = _ := by simp only [sum_const, nsmul_eq_mul, card_range, M, Nat.cast_add, Nat.cast_one]; ring

  
theorem r3_truncated_row {e ρ σ : ℕ} [NeZero e] (hρ : 0 < ρ) (hσ : 0 < σ)
    (s : ℤ) (H : ℕ) (I T : Finset ℕ) (hu : ∀ c ∈ I, 0 < c)
    (a : ℕ → ℝ) (G : 𝓢(ℝ, ℂ)) (N : ℝ) (Y : ℕ → ℝ)
    (β : ℕ × ℕ × ℕ → ℂ) :
    let L (t : ℤ) := r3GeoBox ρ σ s t H I (Icc 1 ⌊Y σ⌋₊) T (r3GeoWeight e σ a G N t)
        (r3DispLeft e σ t) (r3DispRight β (ρ,σ))
    (∑ n ∈ T, β (n,ρ,σ) * r3Mode e H s I a G N (n,ρ,σ) (r3CutBand Y σ)) =
      r3Norm e ρ N * (L 1 + L (-1)) := by
  intro L
  have hsum (n : ℕ) :
      r3Mode e H s I a G N (n,ρ,σ) (r3CutBand Y σ) =
        r3Mode e H s I a G N (n,ρ,σ) (r3Band 1 (Icc 1 ⌊Y σ⌋₊)) +
        r3Mode e H s I a G N (n,ρ,σ) (r3Band (-1) (Icc 1 ⌊Y σ⌋₊)) := by
    simp only [r3Mode, r3CutBand, mul_add, sum_add_distrib]
  simp only [hsum, mul_add, sum_add_distrib, L]
  rw [r3_dual_box hρ hσ s (Or.inl rfl) H I _ T hu, r3_dual_box hρ hσ s (Or.inr rfl) H I _ T hu]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispSpectral

-/
section
open MeasureTheory Finset
open scoped FourierTransform SchwartzMap ContDiff
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem r3_box_spectral {μ : ℕ → Measure Ω}
    {B B' : Ω → ℕ → ℂ} {t s : Ω → ℝ}
    {D U V C N θ : ℝ} {r σ e : ℕ} (s₀ τ : ℤ)
    {A : ℝ → ℝ} (G : 𝓢(ℝ, ℂ)) (ha : ContDiff ℝ ∞ (fun x => (A x : ℂ)))
    (I : Finset ℕ) (hI : ∀ c : ℕ, c ∉ I → A ((c:ℝ)/C) = 0)
    {a₀ b₀ : ℝ} (hmin : 0 < a₀) (hmax : 0 < b₀)
    (hsupp : ∀ x, A x ≠ 0 → a₀ ≤ x ∧ x ≤ b₀)
    (he : 0 < e) (hC : 0 < C) (hN : 0 < N)
    (hB : onRay B t) (hB' : onRay B' t)
    (hL : ∀ j, spectralSieve (μ j) B (2^j * D) (2^(2*j)) (r*σ:ℕ) U)
    (hR : ∀ j, spectralSieve (μ j) B' (2^j * D) (2^(2*j)) (r*σ:ℕ) V)
    (hD : 0 ≤ D) (hP : 0 < (r*σ:ℕ)) (hθ : 0 ≤ θ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ θ) (ht : ∀ i, |t i| ≤ (2:ℝ)^θ + ((2:ℝ)^θ)⁻¹)
    {S S' : Finset ℕ} (hS : freqBox S U) (hS' : freqBox S' V) (a b : ℕ → ℂ)
    (k : ℕ) (hF : ((r*σ:ℕ):ℝ)^2 ≤ 2^k/4) (hU : U < (2:ℝ)^k) (hV : V < (2:ℝ)^k)
    (K : ℂ → Ω → ℂ) (hK : ∀ ξ j, AEStronglyMeasurable (K ξ) (μ j))
    {W : ℂ → ℝ} (hW : ∀ ξ, 0 ≤ W ξ) (hiW : Integrable W volume)
    (hb : ∀ ξ j, ∀ᵐ i ∂μ j, ‖K ξ i‖ ≤ W ξ / (2^j)^6 *
      (max 1 (bessel (2^k*U*V) (r*σ:ℕ) C r))^(s i))
    (htrace : ∀ ξ, ∀ m ∈ S, ∀ n ∈ S', geom r σ (τ*s₀) (fun t => 𝓕 (profile ha ((𝓕 G).smooth ⊤) (dualScale τ e σ C N U) (xScale r σ k C U V) t) ξ) m (2^k*n) =
       ∫ i, atom B B' (K ξ) m (2^k*n) i ∂Measure.sum μ) :
    ‖r3GeoBox r σ s₀ τ (2^k) I S S'
      (r3GeoWeight e σ (fun c => A (c/C)) G N τ) a b‖ ≤
      (∫ ξ, W ξ) * coefficientFactor D (r*σ:ℕ) U V (2^k*U*V) r C θ k (k+1) S S' a b := by
  have hA : ∀ x, (A x : ℂ) ≠ 0 → a₀ ≤ x ∧ x ≤ b₀ := by
    intro x h
    exact hsupp x (by intro hx; rw [hx, Complex.ofReal_zero] at h; exact h rfl)
  have H := physical_geometric (τ*s₀) τ ha ((𝓕 G).smooth ⊤) hmin hmax hA he hC hN
    hB hB' hL hR hD hP hθ hs ht hS hS' a b k hF hU hV K hK hW hiW hb htrace
  rw [r3_box_tsum]
  · simpa only [r3GeoWeight, r3Transformed, SchwartzMap.fourier_coe] using H
  · intro m _ c hc
    simp only [r3GeoWeight, hI c hc, Complex.ofReal_zero, zero_mul]

 
 
theorem r3_box_prime_physical {e : ℕ} (he : Nat.Prime e) (ρ σ : ℕ)
    (s t : ℤ) (H : ℕ) (I S T : Finset ℕ) (A : ℝ → ℝ)
    (G : 𝓢(ℝ, ℂ)) (N C : ℝ) (a b : ℕ → ℂ) :
    r3GeoBox ρ σ s t H (I.filter (fun c => e.Coprime c)) S T
      (r3GeoWeight e σ (fun c => A (c/C)) G N t) a b =
      r3GeoBox ρ σ s t H I S T (r3GeoWeight e σ (fun c => A (c/C)) G N t) a b -
      r3GeoBox ρ (e*σ) s t H (r3Divided I e) S T
        (r3GeoWeight e (e*σ) (fun c => A (c/(C/e))) G N t) a b := by
  rw [r3_box_prime he]
  have h : (fun m c => r3GeoWeight e σ (fun d => A (d/C)) G N t m (e*c)) =
      r3GeoWeight e (e*σ) (fun c => A (c/(C/e))) G N t := by
    funext m c
    rw [r3_weight_shift]
    simp only [r3GeoWeight, div_div_eq_mul_div, Nat.cast_mul, mul_comm (c:ℝ)]
  rw [h]

theorem r3_box_support_shift {e : ℕ} (he : 0 < e) {I : Finset ℕ} {A : ℝ → ℝ} {C : ℝ}
    (hI : ∀ c : ℕ, c ∉ I → A ((c:ℝ)/C) = 0) :
    ∀ c : ℕ, c ∉ r3Divided I e → A ((c:ℝ)/(C/e)) = 0 := by
  intro c hc
  rw [div_div_eq_mul_div, mul_comm (c:ℝ), ← Nat.cast_mul]
  exact hI _ (mt (r3_divided_support he c).mpr hc)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispFinal

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

theorem r3_truncated_le {F R D K e k M : ℕ} [NeZero e] (hR : 0 < R) (hD : 0 < D)
    (hK : R ≤ K * D) {s : ℤ} (hs : s ≠ 0)
    (I : Finset ℕ) (hu : ∀ c ∈ I, 0 < c)
    (a : ℕ → ℝ) (G : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 ≤ N)
    (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ))
    (hF : A ⊆ Icc 1 F) (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D))
    (hX : ∀ r ∈ P, ∀ r' ∈ P, (r.1 * r'.1).Coprime (r.2 * r'.2))
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1)
    (Y : ℕ → ℝ) (hy : ∀ σ ∈ Icc D (4*D^2), ⌊Y σ⌋₊ ≤ M)
    (hm : M ≤ 2^k) (hn : 4*F*B*K*(4*D^2) ≤ 2^k)
    {L : ℝ} (hl : 0 ≤ L)
    (hgeo : ∀ p ∈ r3Rows (r3J B A P s), ∀ t : ℤ, t = 1 ∨ t = -1 →
        ∀ u ∈ range (k+1), ∀ v ∈ range (k+1),
      let S := r3Bucket (Icc 1 ⌊Y p.2⌋₊) u
      let T := r3Bucket (r3Heights (r3J B A P s) p) v
      let b := r3DispRight (r3β B A P s ξ) p
      freqBox S (r3Width u) → freqBox T (r3Width v) →
      ‖r3GeoBox p.1 p.2 s t (2^k) I S T (r3GeoWeight e p.2 a G N t)
        (r3DispLeft e p.2 t) b‖ ≤ L * Real.sqrt (coeffSq S (r3DispLeft e p.2 t)) *
          Real.sqrt (coeffSq T b)) :
    ‖r3Truncated e ((2^k:ℕ):ℤ) s I a G N B A P ξ Y‖ ≤
      (N*(2*R)/e) * (2*((k:ℝ)+1)^2*(L*Real.sqrt M)) * (4*R*D) *
        Real.sqrt (r3Energy B F R D K) := by
  let J := r3J B A P s
  let β := r3β B A P s ξ
  have hsup := r3_support hR hD hK B A P s hF hP hX
  have hmod (p : ℕ × ℕ) (hp : p ∈ r3Rows J) :
      p.1 ∈ Icc 1 (4*R^2) ∧ p.2 ∈ Icc D (4*D^2) := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    obtain ⟨_, _, hρ, hσ, _⟩ := hsup j hj
    exact ⟨mem_Icc.mpr ⟨(pow_pos hR 2).trans_le (mem_Icc.mp hρ).1, (mem_Icc.mp hρ).2⟩, hσ⟩
  have hc : (r3Rows J).card ≤ (4*R*D)^2 := by
    apply r3_card_rows
    intro p hp
    obtain ⟨hρ,hσ⟩ := hmod p hp
    exact ⟨hρ, mem_Icc.mpr ⟨hD.trans_le (mem_Icc.mp hσ).1, (mem_Icc.mp hσ).2⟩⟩
  have hcs := r3_row_CS J β hc (r3_energy hR hD hK B A P hs hF hP hX ξ hξ)
  let Z := (N*(2*R)/e) * (2*((k:ℝ)+1)^2*(L*Real.sqrt M))
  rw [r3Truncated, r3_row_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ r3Rows J, Z * Real.sqrt (coeffSq (r3Heights J p) (r3DispRight β p)) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hρ,hσ⟩ := hmod p hp
      let T := r3Heights J p
      let S := Icc 1 ⌊Y p.2⌋₊
      let b := r3DispRight β p
      let X (t : ℤ) := r3GeoBox p.1 p.2 s t (2^k) I S T (r3GeoWeight e p.2 a G N t)
          (r3DispLeft e p.2 t) b
      have hT (n : ℕ) (h : n ∈ T) : 0 < n ∧ n ≤ 2^k := by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp h
        obtain ⟨h₀, h₁, _, hb, _⟩ := hsup j (mem_filter.mp hj).1
        exact ⟨h₀, h₁.trans ((Nat.mul_le_mul_left _ (mem_Icc.mp hb).2).trans hn)⟩
      have hS (m : ℕ) (h : m ∈ S) : m ≤ 2^k :=
        (mem_Icc.mp h).2.trans ((hy _ hσ).trans hm)
      have hcS : S.card ≤ M := by simpa only [S, Nat.card_Icc, Nat.add_sub_cancel] using hy _ hσ
      have hbox (t : ℤ) (ht : t = 1 ∨ t = -1) :
          ‖X t‖ ≤ ((k:ℝ)+1)^2 * (L*Real.sqrt M*Real.sqrt (coeffSq T b)) := by
        refine (r3_geo_dyads_le p.1 p.2 s t (2^k) I S T _ e b hS
          (fun n h => (hT n h).2) hl (fun u hu v hv => hgeo p hp t ht u hu v hv
            (r3_bucket_box (fun _ h => (mem_Icc.mp h).1) u)
            (r3_bucket_box (fun n h => (hT n h).1) v))).trans ?_
        gcongr
      have hρ₀ := (mem_Icc.mp hρ).1
      have hσ₀ := hD.trans_le (mem_Icc.mp hσ).1
      rw [r3_truncated_row hρ₀ hσ₀ s (2^k) I T hu a G N Y β, norm_mul]
      refine (mul_le_mul (r3_norm_le hN (mem_Icc.mp hρ).2 e)
        ((norm_add_le (X 1) (X (-1))).trans (add_le_add (hbox 1 (Or.inl rfl))
          (hbox (-1) (Or.inr rfl)))) (norm_nonneg _) (by positivity)).trans_eq ?_
      unfold Z T b
      ring
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc _ (4*R*D:ℝ)]
      push_cast at hcs
      exact mul_le_mul_of_nonneg_left hcs (by unfold Z; positivity)
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispBound

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

def r3OffCost (F B R D K C e k M d : ℕ) (I : Finset ℕ)
    (G : 𝓢(ℝ, ℂ)) (N W Z L : ℝ) : ℝ :=
  let Q : ℕ := 4*D^2 * (2*C)
  64 * (F:ℝ) * B^2 * R^2 * D^2 *
      ((2 * (W*N*‖𝓕 (G : ℝ → ℂ) 0‖) / e) *
        r3Tau (2^k * r3Height B F R D K)) +
    (64 * (F:ℝ) * B^2 * R^2 * D^2 *
        (I.card * (W * r3TailCost G d Q (((e*Q:ℕ):ℝ)/N) Z)) +
      (N*(2*R)/e) * (2*((k:ℝ)+1)^2*(L*Real.sqrt M)) * (4*R*D) *
        Real.sqrt (r3Energy B F R D K))

set_option maxHeartbeats 600000 in
theorem r3_full_square_le {F R D K C e k M X : ℕ} [NeZero e]
    (hR : 0 < R) (hD : 0 < D) (hK : R ≤ K * D) (hC : 0 < C)
    (I T : Finset ℕ) (hI : I ⊆ Icc C (2*C)) (hIe : ∀ c ∈ I, e.Coprime c)
    (hT : ∀ b ∈ T, b ≤ X) (a w : ℕ → ℝ)
    {W W' : ℝ} (hW : 0 ≤ W) (hW' : 0 ≤ W')
    (ha : ∀ c ∈ I, |a c| ≤ W) (hw' : ∀ b ∈ T, |w b| ≤ W')
    (G : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 < N)
    (hg : ∀ m : ℤ, G ((m : ℝ) / N) ≠ 0 → ∃ b ∈ T, m = b)
    (hw : ∀ b ∈ T, (w b : ℂ) = G ((b : ℝ) / N))
    (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ))
    (hF : A ⊆ Icc 1 F) (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D))
    (hX : ∀ r ∈ P, ∀ r' ∈ P, (r.1 * r'.1).Coprime (r.2 * r'.2))
    (he : ∀ p ∈ P, e.Coprime p.2)
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1)
    (d : ℕ) {Z : ℝ} (hz : 0 < Z) (Y : ℕ → ℝ)
    (hZ : ∀ σ ∈ Icc D (4*D^2), Z * (((e * (σ*(2*C)) : ℕ) : ℝ) / N) ≤ Y σ)
    (hy : ∀ σ ∈ Icc D (4*D^2), ⌊Y σ⌋₊ ≤ M)
    (hm : M ≤ 2^k) (hn : 4*F*B*K*(4*D^2) ≤ 2^k)
    {L : ℝ} (hl : 0 ≤ L)
    (hgeo : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ r3Rows (r3J B A P s),
        ∀ t : ℤ, t = 1 ∨ t = -1 → ∀ u ∈ range (k+1), ∀ v ∈ range (k+1),
      let S := r3Bucket (Icc 1 ⌊Y p.2⌋₊) u
      let T' := r3Bucket (r3Heights (r3J B A P s) p) v
      let b := r3DispRight (r3β B A P s ξ) p
      freqBox S (r3Width u) → freqBox T' (r3Width v) →
      ‖r3GeoBox p.1 p.2 s t (2^k) I S T' (r3GeoWeight e p.2 a G N t)
        (r3DispLeft e p.2 t) b‖ ≤ L * Real.sqrt (coeffSq S (r3DispLeft e p.2 t)) *
          Real.sqrt (coeffSq T' b)) :
    |r3SecondExponentialSquare B 1 (((2^k : ℕ):ℤ) * e) A (r3Congruent e I T) P ξ
      (fun v => a v.1 * w v.2)| ≤
      8 * (F : ℝ) * B * R * D * (r3Tau (B * (2 * R) * (2 * D)) : ℝ)^2 *
        (((2*C + 1) * (X / e + 1) : ℕ) : ℝ) * (W*W') +
      2 * r3OffCost F B R D K C e k M d I G N W Z L := by
  let V := r3Congruent e I T
  let Ψ := fun v : ℕ × ℕ => a v.1 * w v.2
  let H := ((2^k:ℕ):ℤ)
  have hH : H ≠ 0 := by unfold H; positivity
  have hI' (c : ℕ) (hc : c ∈ I) : 0 < c := hC.trans_le (mem_Icc.mp (hI hc)).1
  have hP' (p : ℕ × ℕ) (hp : p ∈ P) : 0 < p.2 := hD.trans_le (mem_Icc.mp (hP _ hp).2).1
  have hv (v : ℕ × ℕ) (hv : v ∈ V) :
      v.1 ≤ 2*C ∧ v.2 ≤ X ∧ v.2 ≡ v.1 [MOD e] := by
    obtain ⟨h,hm⟩ := mem_filter.mp hv
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    exact ⟨(mem_Icc.mp (hI h₁)).2, hT _ h₂, hm⟩
  have hΨ (v : ℕ × ℕ) (hv : v ∈ V) : |Ψ v| ≤ W*W' := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hv).1
    rw [show Ψ v = a v.1 * w v.2 from rfl, abs_mul]
    exact mul_le_mul (ha _ h₁) (hw' _ h₂) (abs_nonneg _) hW
  have hoff (s : ℤ) (hs : s = 1 ∨ s = -1) :
      ‖r3Off B (H*e) A V P ξ Ψ s‖ ≤ r3OffCost F B R D K C e k M d I G N W Z L := by
    have hs' : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
    rw [r3_off_split H s I T a w G hN (fun c hc => ⟨hI' c hc,hIe c hc⟩)
      hg hw B A P ξ (fun p hp => ⟨hP' p hp, he p hp⟩)]
    refine (norm_add_le _ _).trans (add_le_add
      (r3_zero_total hR hD hK hC hH hs I hI a hW ha G hN B A P hF hP hX ξ hξ) ?_)
    let z := r3Combined e H s I a G N B A P ξ r3Nonzero
    let z' := r3Truncated e H s I a G N B A P ξ Y
    exact (norm_le_norm_sub_add z z').trans (add_le_add
      (r3_total_tail hR hD hK hC H hs I hI a hW ha G hN B A P hF hP hX ξ hξ d hz Y hZ)
      (r3_truncated_le hR hD hK hs' I hI' a G hN.le B A P hF hP hX ξ hξ Y hy hm hn hl
        (hgeo s hs)))
  rw [← Real.norm_eq_abs, ← Complex.norm_real,
    r3_sq_eq B (H*e) A V P ξ Ψ (fun v hv => hI' _ (mem_product.mp (mem_filter.mp hv).1).1)
      hP' hX, two_mul (r3OffCost F B R D K C e k M d I G N W Z L), ← add_assoc]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (r3_diag hR hD B (H*e) A V P hF hP hv ξ Ψ hξ (mul_nonneg hW hW') hΨ)
    (hoff 1 (Or.inl rfl)))) (hoff (-1) (Or.inr rfl)))
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispBoxes

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

def r5GeoCost (s : Bool) (N R e F B C k M j : ℕ) (δ L : ℝ) :=
  let D := r5WSize (!s) R
  let K := r5WSize s R
  8 * (F : ℝ) * B * R * D * (r3Tau (B * (2*R) * (2*D)) : ℝ)^2 *
      (((2*C+1) * ((3*N)/e + 1) : ℕ) : ℝ) * (1*1) +
    2 * r3OffCost F B R D K C e k M j (r5CSlot C e) r5DispersionSchwartzTest N 1 δ L

def r5GeoTest (e σ C N : ℕ) (t : ℤ) :=
  r3GeoWeight e σ (fun c => r5CW ((c:ℝ)/C)) r5DispersionSchwartzTest N t

variable {s : Bool} {N R e F B C k M : ℕ} {P : Finset (ℕ × ℕ)}
  {ξ : ℤ → ℕ × ℕ → ℂ} {δ L : ℝ} {Y : ℕ → ℝ}

theorem r5_physP_slots {H : ℕ} {r : ℕ × ℕ} (h : r ∈ r5PhysP s H R e) :
    r.1 ∈ Icc R (2*R) ∧ r.2 ∈ Icc (r5WSize (!s) R) (2*r5WSize (!s) R) := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp h).1
  obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp (mem_filter.mp h₁).1).1
  exact ⟨mem_Icc.mpr ⟨hl,hu.le⟩,mem_Icc.mpr (r5_wsize_bounds h₂)⟩

set_option maxHeartbeats 800000 in
theorem r5_smooth_geo (hr : 0 < R) (hn : 0 < N) [NeZero e] (hc : 0 < C)
    (hp : P ⊆ r5PhysP s (2^k) R e)
    (hx : ∀ p ∈ P, ∀ q ∈ P, (p.1*q.1).Coprime (p.2*q.2))
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1)
    (j : ℕ) (hδ : 0 < δ)
    (hY : ∀ σ ∈ Icc (r5WSize (!s) R) (4*(r5WSize (!s) R)^2),
      δ * (((e * (σ*(2*C)) : ℕ) : ℝ) / N) ≤ Y σ)
    (hy : ∀ σ ∈ Icc (r5WSize (!s) R) (4*(r5WSize (!s) R)^2), ⌊Y σ⌋₊ ≤ M)
    (hm : M ≤ 2^k) (hb : 4*F*B*r5WSize s R*(4*(r5WSize (!s) R)^2) ≤ 2^k)
    (hl : 0 ≤ L)
    (hgeo : ∀ t : ℤ, t = 1 ∨ t = -1 → ∀ p ∈ r3Rows (r3J B (Icc 1 F) P t),
        ∀ τ : ℤ, τ = 1 ∨ τ = -1 → ∀ u ∈ range (k+1), ∀ v ∈ range (k+1),
      let S := r3Bucket (Icc 1 ⌊Y p.2⌋₊) u
      let T := r3Bucket (r3Heights (r3J B (Icc 1 F) P t) p) v
      let b := r3DispRight (r3β B (Icc 1 F) P t ξ) p
      freqBox S (r3Width u) → freqBox T (r3Width v) →
      ‖r3GeoBox p.1 p.2 t τ (2^k) (r5CSlot C e) S T (r5GeoTest e p.2 C N τ)
        (r3DispLeft e p.2 τ) b‖ ≤ L * Real.sqrt (coeffSq S (r3DispLeft e p.2 τ)) *
          Real.sqrt (coeffSq T b)) :
    r5SmoothSquare (2^k) N e F B C P ξ ≤ r5GeoCost s N R e F B C k M j δ L := by
  have ha (c : ℕ) (_ : c ∈ r5CSlot C e) : |r5CW ((c:ℝ)/C)| ≤ 1 :=
    (abs_of_nonneg (r5_CW_unit _).1).le.trans (r5_CW_unit _).2
  have hw (b : ℕ) (_ : b ∈ r5MS N) : |r5Weight N b| ≤ 1 :=
    (abs_of_nonneg (r5_weight_nonneg _ _)).le.trans (r5DispersionTest_mem_unit _).2
  have hK : R ≤ r5WSize s R * r5WSize (!s) R := (r5_wsize_mul _ _).ge
  refine (le_abs_self _).trans ?_
  exact r3_full_square_le hr (r5_wsize_pos (!s) hr) hK hc (r5CSlot C e) (r5MS N)
    (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
    (fun _ h => (mem_Ioc.mp h).2) (fun c => r5CW ((c:ℝ)/C)) (r5Weight N)
    zero_le_one zero_le_one ha hw r5DispersionSchwartzTest (by exact_mod_cast hn)
    (r5_sample_support hn) (fun _ _ => rfl) B (Icc 1 F) P (Subset.refl _)
    (fun _ h => r5_physP_slots (hp h)) hx (fun _ h => (r5_physP_bounds (hp h)).2.2.2.2)
    ξ hξ j hδ Y hY hy hm hb hl hgeo

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispEnd

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

theorem r5_geoCost_nonneg (s : Bool) (N R e F B C k M j : ℕ) {δ L : ℝ}
    (hδ : 0 < δ) (hl : 0 ≤ L) : 0 ≤ r5GeoCost s N R e F B C k M j δ L := by
  have ht : 0 ≤ ∑' m : ℤ, (|(m:ℝ)|^2)⁻¹ := tsum_nonneg fun _ => by positivity
  have := apply_nonneg (SchwartzMap.seminorm ℝ (j + 2) 0) (𝓕 r5DispersionSchwartzTest)
  unfold r5GeoCost r3OffCost r3TailCost
  dsimp only
  positivity

set_option maxHeartbeats 1200000 in
theorem r5_good_geo {M N Q D R F B k J P : ℕ}
    {A A₀ : ℕ → ℝ} {ell : ℕ → ℕ → ℂ} {δ δ' : ℝ}
    (j j' : ℕ) (Y : ℕ → ℕ → ℕ → ℝ) (M' : ℕ → ℕ → ℕ) (L : ℕ → ℕ → ℝ)
    (hp : R4Physical (2^k) P M N A₀ A)
    (hsc : R4Scale (2^k) (r4X (2^k) N) Q D R)
    (hv : R4Lambda J D R (2^k) ell)
    (hf : 2*N ≤ Q*D*r4ZeroE (2^k) N*F)
    (hk : 0 < δ) (hb : δ * r5LengthCap M Q D R ≤ B) (hk' : 0 < δ') :
    let H : ℕ := 2^k
    let s := r5DispShort H N
    let T := r5WSize (!s) R
    let X := N*r5WSize s R
    20 ≤ X →
    4*F*B*r5WSize s R*(4*T^2) ≤ 2^k →
    (∀ e ∈ r4Aux H N, ∀ C ∈ r5Centers X, 0 ≤ L e C ∧ M' e C ≤ 2^k ∧
        ∀ σ ∈ Icc T (4*T^2), δ' * (((e * (σ*(2*C)) : ℕ) : ℝ) / N) ≤ Y e C σ ∧
          ⌊Y e C σ⌋₊ ≤ M' e C) →
    (∀ e ∈ r4Aux H N, ∀ [NeZero e], ∀ C ∈ r5Centers X,
        ∀ U ⊆ r5PhysP s H R e, (∀ r ∈ U, ∀ r' ∈ U, (r.1*r'.1).Coprime (r.2*r'.2)) →
        ∀ ξ : ℤ → ℕ × ℕ → ℂ, (∀ n ∈ r3SignedFrequencies B, ∀ r ∈ U, ‖ξ n r‖ ≤ 1) →
        ∀ t : ℤ, t = 1 ∨ t = -1 → ∀ p ∈ r3Rows (r3J B (Icc 1 F) U t),
        ∀ τ : ℤ, τ = 1 ∨ τ = -1 → ∀ u ∈ range (k+1), ∀ v ∈ range (k+1),
      let S := r3Bucket (Icc 1 ⌊Y e C p.2⌋₊) u
      let V := r3Bucket (r3Heights (r3J B (Icc 1 F) U t) p) v
      let b := r3DispRight (r3β B (Icc 1 F) U t ξ) p
      freqBox S (r3Width u) → freqBox V (r3Width v) →
      ‖r3GeoBox p.1 p.2 t τ H (r5CSlot C e) S V (r5GeoTest e p.2 C N τ)
        (r3DispLeft e p.2 τ) b‖ ≤ L e C * Real.sqrt (coeffSq S (r3DispLeft e p.2 τ)) *
          Real.sqrt (coeffSq V b)) →
    r5GoodCost H M N Q D R A ell ≤
      ∑ d ∈ r4Ds H D, ∑ e ∈ r4Aux H N,
        2*r5PhysCost s H M N Q D R d e F j (r5DispU H N) (r5DispV J D R) δ
          (r5SquareBound s H N R e
            (fun C => r5GeoCost s N R e F B C k (M' e C) j' δ' (L e C))) := by
  intro H s T X hx hB hY hgeo
  refine r5_good_cost_of_square j (fun e => r5SquareBound s H N R e
    (fun C => r5GeoCost s N R e F B C k (M' e C) j' δ' (L e C))) hp hsc hv hf hk hb ?_
  intro e he ξ hξ
  let : NeZero e := ⟨(r4_aux_pos he).ne'⟩
  refine r5_square_bound hsc.rpos hx
    (fun C hc => r5_geoCost_nonneg _ _ _ _ _ _ _ _ _ _ hk' (hY e he C hc).1) hξ ?_
  intro C hc U hu hcross hξ'
  obtain ⟨hl,hm,hy⟩ := hY e he C hc
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  exact r5_smooth_geo hsc.rpos hn (r5_centers_range hx hc).1 hu hcross hξ' j' hk'
    (fun σ hσ => (hy σ hσ).1) (fun σ hσ => (hy σ hσ).2) hm hB hl
    (hgeo e he C hc U hu hcross ξ hξ')

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispParams

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r6DispF (N Q D E : ℕ) := ⌈2*(N:ℝ)/((Q:ℝ)*D*E)⌉₊
def r6DispB (M Q D R : ℕ) (δ : ℝ) := ⌈δ * r5LengthCap M Q D R⌉₊
def r6DispY (N e C : ℕ) (δ : ℝ) (σ : ℕ) : ℝ := δ * (((e * (σ*(2*C)) : ℕ) : ℝ) / N)
def r6DispM (N e C T : ℕ) (δ : ℝ) := ⌊r6DispY N e C δ (4*T^2)⌋₊

variable {H M N Q D R E e C : ℕ} {δ : ℝ}

theorem r6_f_lower (hq : 0 < Q) (hd : 0 < D) (he : 0 < E) (N : ℕ) :
    2*N ≤ Q*D*E*r6DispF N Q D E := by
  have hm := (div_le_iff₀ (show 0 < (Q:ℝ)*D*E by positivity)).mp
    (Nat.le_ceil (2*(N:ℝ)/((Q:ℝ)*D*E)))
  rw [mul_comm _ ((Q:ℝ)*D*E)] at hm
  change 2*(N:ℝ) ≤ (Q:ℝ)*D*E*r6DispF N Q D E at hm
  exact_mod_cast hm

theorem r6_f_upper (hq : 0 < Q) (hd : 0 < D) (he : 0 < E) (h₀ : Q*D*E ≤ N) :
    (r6DispF N Q D E:ℝ) ≤ 3*N/((Q:ℝ)*D*E) := by
  have h : (Q:ℝ)*D*E ≤ N := by exact_mod_cast h₀
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*(N:ℝ)/((Q:ℝ)*D*E))).le.trans ?_
  field_simp
  linarith

theorem r6_fb_upper (hn : 0 < N) (hm : N ≤ M) (hq : 0 < Q) (hd : 0 < D)
    (he : 0 < E) (h₀ : Q*D*E ≤ N) (hδ : 0 < δ) (R : ℕ) :
    (r6DispF N Q D E:ℝ) * r6DispB M Q D R δ ≤ 3*N + 96*δ*R^2 := by
  have hm' := hn.trans_le hm
  have h₁ : 1 ≤ (Q:ℝ)*D*E := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hq hd) he
  have h₂ : (N:ℝ) ≤ (E:ℝ)*M := by exact_mod_cast hm.trans (Nat.le_mul_of_pos_left _ he)
  have hb : (r6DispB M Q D R δ:ℝ) ≤ δ*r5LengthCap M Q D R + 1 :=
    (Nat.ceil_lt_add_one (by unfold r5LengthCap; positivity)).le
  refine (mul_le_mul (r6_f_upper hq hd he h₀) hb (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [mul_add,mul_one,add_comm]
  refine add_le_add (div_le_self (by positivity) h₁) ?_
  unfold r5LengthCap
  calc
    _ = (96*δ*R^2) * ((N:ℝ)/((E:ℝ)*M)) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr h₂)

theorem r6_Y_mono (N e C : ℕ) (hδ : 0 < δ) : Monotone (r6DispY N e C δ) := by
  intro x y h
  unfold r6DispY
  gcongr

theorem r6_T_size (s : Bool) (hr : 0 < R) :
    r5WSize s R ≤ R ∧ r5WSize (!s) R ≤ R ∧
      r5WSize s R * (r5WSize (!s) R)^2 ≤ R^2 := by
  have h (b : Bool) : r5WSize b R ≤ R := by cases b <;> simp [r5WSize]; exact hr
  refine ⟨h s,h (!s),?_⟩
  rw [sq,← mul_assoc,r5_wsize_mul,sq]
  exact Nat.mul_le_mul_left _ (h _)

theorem r6_second_length (s : Bool) (hn : 0 < N) (hr : 0 < R) (hδ : 0 < δ)
    (hc : C ≤ 3*(N*r5WSize s R)) :
    (r6DispM N e C (r5WSize (!s) R) δ : ℝ) ≤ 24*δ*e*R^2 := by
  unfold r6DispM r6DispY
  refine (Nat.floor_le (by positivity)).trans ?_
  have h : e*(4*(r5WSize (!s) R)^2*(2*C)) ≤ 24*e*R^2*N := by
    calc
      _ ≤ e*(4*(r5WSize (!s) R)^2*(2*(3*(N*r5WSize s R)))) := by gcongr
      _ = 24*e*(r5WSize s R*(r5WSize (!s) R)^2)*N := by ring
      _ ≤ _ := by gcongr; exact (r6_T_size s hr).2.2
  have h' : (↑(e*(4*(r5WSize (!s) R)^2*(2*C)):ℕ):ℝ) ≤ 24*e*R^2*N := by exact_mod_cast h
  calc
    _ ≤ δ * (24*e*R^2*N/(N:ℝ)) := by gcongr
    _ = _ := by field_simp

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispScales

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {H M N Q D R P J e : ℕ} {A A₀ : ℕ → ℝ} {δ : ℝ}

theorem r6_R2 (hH : (1:ℝ) ≤ H) (hp : R4Physical H P M N A₀ A)
    (hs : R4Scale H (r4X H N) Q D R) :
    (R:ℝ)^2 ≤ (H:ℝ)^(46/100:ℝ) := by
  have hx : 332/1000 ≤ r4X H N :=
    (hbSplit_admissible (by linarith [hp.exponent.1]) hp.exponent.2).1
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hs.rmax 2).trans ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  apply Real.rpow_le_rpow_of_exponent_le hH
  norm_num
  linarith

theorem r6_e_upper (hH : (1:ℝ) ≤ H) (he : e ∈ r4Aux H N) :
    (e:ℝ) ≤ 4*(H:ℝ)^(1/1000:ℝ) := by
  have h := r4_zero_aux_mem he
  have h₁ := Real.one_le_rpow hH (show 0 ≤ (1/1000:ℝ) by norm_num)
  have h₂ : (r4ZeroE H N:ℝ) ≤ 2*(H:ℝ)^(1/1000:ℝ) := by
    unfold r4ZeroE
    split
    · rw [Nat.cast_one]; linarith
    · unfold r4E
      refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
      have hh : (H:ℝ)^(4/1000000:ℝ) ≤ (H:ℝ)^(1/1000:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
      linarith
  have h₃ : (e:ℝ) ≤ 2*(r4ZeroE H N:ℝ) := by exact_mod_cast h.2
  linarith

theorem r6_freq_cap (hH : (1:ℝ) ≤ H) (hx : 2000 ≤ (H:ℝ)^(1/1000:ℝ))
    (hn : (N:ℝ) ≤ (H:ℝ)^(1/2:ℝ)) (hr : (R:ℝ)^2 ≤ (H:ℝ)^(46/100:ℝ))
    (_hd : 0 < δ) (hu : δ ≤ (H:ℝ)^(1/1000:ℝ)) :
    16 * (3*(N:ℝ) + 96*δ*R^2) * R^2 ≤ H := by
  have h : 0 < (H:ℝ) := zero_lt_one.trans_le hH
  have h₁ : δ*(R:ℝ)^2 ≤ (H:ℝ)^(1/2:ℝ) := by
    refine (mul_le_mul hu hr (sq_nonneg _) (by positivity)).trans ?_
    rw [← Real.rpow_add h]
    exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  calc
    _ ≤ 1584*(H:ℝ)^(1/2:ℝ) * (H:ℝ)^(46/100:ℝ) :=
      mul_le_mul (by linarith only [hn,h₁]) hr (sq_nonneg _) (by positivity)
    _ ≤ (H:ℝ)^(1/1000:ℝ)*(H:ℝ)^(1/2:ℝ)*(H:ℝ)^(46/100:ℝ) := by
      gcongr
      linarith
    _ ≤ _ := by
      rw [← Real.rpow_add h,← Real.rpow_add h]
      exact Real.rpow_le_self_of_one_le hH (by norm_num)

theorem r6_second_cap (hH : (1:ℝ) ≤ H) (hx : 2000 ≤ (H:ℝ)^(1/1000:ℝ))
    (hr : (R:ℝ)^2 ≤ (H:ℝ)^(46/100:ℝ)) (he : e ∈ r4Aux H N)
    (_hd : 0 < δ) (hu : δ ≤ (H:ℝ)^(1/1000:ℝ)) :
    24*δ*e*R^2 ≤ (H:ℝ) := by
  have h : 0 < (H:ℝ) := zero_lt_one.trans_le hH
  calc
    _ ≤ 24*(H:ℝ)^(1/1000:ℝ)*(4*(H:ℝ)^(1/1000:ℝ))*(H:ℝ)^(46/100:ℝ) := by
      have he' := r6_e_upper hH he
      gcongr
    _ = 96*(H:ℝ)^(1/1000:ℝ)*(H:ℝ)^(1/1000:ℝ)*(H:ℝ)^(46/100:ℝ) := by ring
    _ ≤ (H:ℝ)^(1/1000:ℝ)*(H:ℝ)^(1/1000:ℝ)*(H:ℝ)^(1/1000:ℝ)*(H:ℝ)^(46/100:ℝ) := by
      gcongr
      linarith
    _ ≤ _ := by
      repeat rw [← Real.rpow_add h]
      exact Real.rpow_le_self_of_one_le hH (by norm_num)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispSupport

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {H M N Q D R P E e ρ σ : ℕ} {A A₀ : ℕ → ℝ} {δ : ℝ}

theorem r6_level_scale (hH : (1:ℝ) ≤ H) (hp : R4Physical H P M N A₀ A)
    (hs : R4Scale H (r4X H N) Q D R) :
    (R:ℝ)*r5WSize (!(r5DispShort H N)) R ≤ (H:ℝ)^(242/1000:ℝ) := by
  have hx : 332/1000 ≤ r4X H N :=
    (hbSplit_admissible (by linarith [hp.exponent.1]) hp.exponent.2).1
  by_cases ht : Real.log N / Real.log H < 4399/10000
  · simp [r5DispShort,r5WSize,ht]
    exact hs.rmax.trans (Real.rpow_le_rpow_of_exponent_le hH (by linarith))
  · simp [r5DispShort,r5WSize,ht,← sq]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hs.rmax 2).trans ?_
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    apply Real.rpow_le_rpow_of_exponent_le hH
    simp [r4X,hbSplit,ht]
    linarith

theorem r6_level_cap (hH : (1:ℝ) ≤ H) (hx : 2000 ≤ (H:ℝ)^(1/1000:ℝ))
    (hp : R4Physical H P M N A₀ A) (hs : R4Scale H (r4X H N) Q D R)
    (he : e ∈ r4Aux H N) (hρ : ρ ≤ 4*R^2)
    (hσ : σ ≤ 4*(r5WSize (!(r5DispShort H N)) R)^2) :
    ((ρ*(e*σ):ℕ):ℝ)^2 ≤ (H:ℝ)/4 := by
  let T := r5WSize (!(r5DispShort H N)) R
  have h := zero_lt_one.trans_le hH
  have ht : ρ*(e*σ) ≤ 16*e*(R*T)^2 :=
    (Nat.mul_le_mul hρ (Nat.mul_le_mul_left e hσ)).trans_eq (by unfold T; ring)
  have hm := r6_level_scale hH hp hs
  have he' := r6_e_upper hH he
  have h₀ : ((ρ*(e*σ):ℕ):ℝ) ≤ 64*(H:ℝ)^(485/1000:ℝ) := by
    refine (Nat.cast_le.mpr ht).trans ?_
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    calc
      _ ≤ 16*(4*(H:ℝ)^(1/1000:ℝ))*((H:ℝ)^(242/1000:ℝ))^2 := by
        unfold T
        gcongr
      _ = _ := by
        rw [← Real.rpow_mul_natCast h.le, mul_assoc (16:ℝ), mul_assoc (4:ℝ), ← Real.rpow_add h]
        norm_num
        ring
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  calc
    _ ≤ (64*(H:ℝ)^(485/1000:ℝ))^2*4 := by gcongr
    _ = (128:ℝ)^2*((H:ℝ)^(485/1000:ℝ))^2 := by ring
    _ ≤ ((H:ℝ)^(1/1000:ℝ))^2*((H:ℝ)^(485/1000:ℝ))^2 := by gcongr; linarith
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast h.le, ← Real.rpow_mul_natCast h.le, ← Real.rpow_add h]
      exact Real.rpow_le_self_of_one_le hH (by norm_num)

theorem r6_height_cap (hH : (1:ℝ) ≤ H) (hx : 2000 ≤ (H:ℝ)^(1/1000:ℝ))
    (hp : R4Physical H P M N A₀ A) (hs : R4Scale H (r4X H N) Q D R)
    (h₀ : Q*D*E ≤ N) (he : 0 < E)
    (hd : 0 < δ) (hu : δ ≤ (H:ℝ)^(1/1000:ℝ)) (s : Bool) :
    4*r6DispF N Q D E*r6DispB M Q D R δ*r5WSize s R*(4*(r5WSize (!s) R)^2) ≤ H := by
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  let F := r6DispF N Q D E
  let B := r6DispB M Q D R δ
  have hf := r6_fb_upper hn hp.order hs.qpos hs.dpos he h₀ hd R
  have hv := (r6_T_size s hs.rpos).2.2
  have hx' : 16*((F:ℝ)*B)*((r5WSize s R:ℝ)*(r5WSize (!s) R:ℝ)^2) ≤ (H:ℝ) := by
    refine LE.le.trans ?_ (r6_freq_cap hH hx hp.half (r6_R2 hH hp hs) hd hu)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hf (by norm_num))
      (by exact_mod_cast hv) (by positivity) (by positivity)
  have hy : 16*(F*B)*(r5WSize s R*(r5WSize (!s) R)^2) ≤ H := by exact_mod_cast hx'
  refine le_trans (le_of_eq ?_) hy
  unfold F B
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispChoice

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

structure R6DispRanges (H M N Q D R : ℕ) (δ : ℝ) : Prop where
  nlarge : 20 ≤ N*r5WSize (r5DispShort H N) R
  f_lower : 2*N ≤ Q*D*r4ZeroE H N*r6DispF N Q D (r4ZeroE H N)
  f_upper : (r6DispF N Q D (r4ZeroE H N):ℝ) ≤ 3*N/((Q:ℝ)*D*r4ZeroE H N)
  first : δ*r5LengthCap M Q D R ≤ r6DispB M Q D R δ
  height : 4*r6DispF N Q D (r4ZeroE H N)*r6DispB M Q D R δ*r5WSize (r5DispShort H N) R*
    (4*(r5WSize (!(r5DispShort H N)) R)^2) ≤ H
  second : ∀ e ∈ r4Aux H N, ∀ C ∈ r5Centers (N*r5WSize (r5DispShort H N) R),
    r6DispM N e C (r5WSize (!(r5DispShort H N)) R) δ ≤ H
  level : ∀ e ∈ r4Aux H N, ∀ ρ ≤ 4*R^2, ∀ σ ≤ 4*(r5WSize (!(r5DispShort H N)) R)^2,
    ((ρ*(e*σ):ℕ):ℝ)^2 ≤ (H:ℝ)/4
  qde : Q*D*r4ZeroE H N ≤ N
  rmax : 2*R ≤ H

theorem r6_disp_ranges :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (A₀ A : ℕ → ℝ),
    R4Physical H P M N A₀ A → R4Scale H (r4X H N) Q D R →
    ∀ δ : ℝ, 0 < δ → δ ≤ (H:ℝ)^(1/1000:ℝ) → R6DispRanges H M N Q D R δ := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [r4_zero_scales,ht.eventually_ge_atTop 1,
    ht.eventually ((tendsto_rpow_atTop (show 0 < (1/1000:ℝ) by norm_num)).eventually_ge_atTop 2000),
    ht.eventually ((tendsto_rpow_atTop (show 0 < (1/1000000:ℝ) by norm_num)).eventually_ge_atTop 20)]
    with H hscale hH hx hy P M N Q D R A₀ A hp hs δ hd hu
  change (1:ℝ) ≤ H at hH
  change 2000 ≤ (H:ℝ)^(1/1000:ℝ) at hx
  change 20 ≤ (H:ℝ)^(1/1000000:ℝ) at hy
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  obtain ⟨hf,hr⟩ := hscale N Q D R hn hp.exponent hs
  have he := r4_zero_e_pos (by exact_mod_cast hH : 0 < H) N
  have hprod : 0 < Q*D*r4ZeroE H N := Nat.mul_pos (Nat.mul_pos hs.qpos hs.dpos) he
  have hf' : Q*D*r4ZeroE H N ≤ N := by
    exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith :
      1 ≤ (H:ℝ)^(1/1000000:ℝ))).trans hf
  have hn' : 20 ≤ N := by
    have h : (1:ℝ) ≤ ((Q*D*r4ZeroE H N:ℕ):ℝ) := by exact_mod_cast hprod
    exact_mod_cast hy.trans ((le_mul_of_one_le_left (by positivity) h).trans hf)
  have hx' := hn'.trans (Nat.le_mul_of_pos_right N (r5_wsize_pos (r5DispShort H N) hs.rpos))
  refine ⟨hx',r6_f_lower hs.qpos hs.dpos he N,r6_f_upper hs.qpos hs.dpos he hf',
    Nat.le_ceil _,r6_height_cap hH hx hp hs hf' he hd hu _,?_,?_,hf',hr⟩
  · intro e he' C hc
    have h := r6_second_length (e := e) _ hn hs.rpos hd (r5_centers_range hx' hc).2.2
    exact Nat.cast_le.mp (h.trans (r6_second_cap hH hx (r6_R2 hH hp hs) he' hd hu))
  · intro e he' ρ hρ σ hσ
    exact r6_level_cap hH hx hp hs he' hρ hσ

theorem r6_width_lt {k u : ℕ} (hu : u ∈ range (k+1)) : r3Width u < (2:ℝ)^k := by
  have h := mem_range.mp hu
  exact (half_lt_self (by positivity : (0:ℝ) < 2^u)).trans_le
    (pow_le_pow_right₀ (by norm_num) (by omega))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispRows

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {H M N Q D R F B e : ℕ} {s : Bool} {P : Finset (ℕ × ℕ)} {t : ℤ}
  {p : ℕ × ℕ} {δ : ℝ}

theorem r6_aux_prime (he : e ∈ r4Aux H N) : e = 1 ∨ Nat.Prime e := by
  unfold r4Aux at he
  split at he
  · exact Or.inl (mem_singleton.mp he)
  · exact Or.inr (mem_filter.mp he).2

theorem r6_P_arith {r : ℕ × ℕ} (hr : r ∈ r5PhysP s H R e) :
    Odd r.1 ∧ Odd r.2 ∧ r.1.Coprime e ∧ r.2.Coprime e := by
  obtain ⟨hu,h₁,h₂,_⟩ := mem_filter.mp hr
  obtain ⟨hr',hr''⟩ := mem_product.mp hu
  exact ⟨(mem_filter.mp (mem_filter.mp hr').1).2.1,r5_w_odd hr'',h₁,h₂⟩

theorem r6_rows_arith (hP : P ⊆ r5PhysP s H R e)
    (hp : p ∈ r3Rows (r3J B (Icc 1 F) P t)) :
    Odd p.1 ∧ Odd p.2 ∧ p.1.Coprime e ∧ p.2.Coprime e := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  obtain ⟨r, hr, hir⟩ := mem_biUnion.mp hi
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hir
  obtain ⟨q, _, rfl⟩ := mem_image.mp hk
  obtain ⟨_,hr₁,hr₂⟩ := mem_r3PhysicalModulusRows.mp hr
  obtain ⟨ho₁,ho₂,hc₁,hc₂⟩ := r6_P_arith (hP hr₁)
  obtain ⟨ho₁',ho₂',hc₁',hc₂'⟩ := r6_P_arith (hP hr₂)
  have hd : r.r₂.lcm r.r₂' ∣ r.r₂ * r.r₂' := Nat.lcm_dvd
    (dvd_mul_right _ _) (dvd_mul_left _ _)
  exact ⟨ho₁.mul ho₁',(ho₂.mul ho₂').of_dvd_nat hd,hc₁.mul_left hc₁',
    (hc₂.mul_left hc₂').of_dvd_left hd⟩

theorem r6_rows_ranges (hr : 0 < R)
    (hP : P ⊆ r5PhysP s H R e)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2))
    (hp : p ∈ r3Rows (r3J B (Icc 1 F) P t)) :
    p.1 ∈ Icc (R^2) (4*R^2) ∧ p.2 ∈ Icc (r5WSize (!s) R) (4*(r5WSize (!s) R)^2) ∧
    p.1.Coprime p.2 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  exact (r3_support hr (r5_wsize_pos (!s) hr) (r5_wsize_mul s R).ge B (Icc 1 F) P t
    (Subset.refl _) (fun r h => r5_physP_slots (hP h)) hx j hj).2.2

theorem r6_rows_level (h : R6DispRanges H M N Q D R δ) (he : e ∈ r4Aux H N)
    (hr : 0 < R) (hP : P ⊆ r5PhysP (r5DispShort H N) H R e)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2))
    (hp : p ∈ r3Rows (r3J B (Icc 1 F) P t))
    {z : ℕ} (hz : z = 1 ∨ z = e) :
    p.1.Coprime (z*p.2) ∧ ((p.1*(z*p.2):ℕ):ℝ)^2 ≤ (H:ℝ)/4 := by
  obtain ⟨h₁,h₂,hc⟩ := r6_rows_ranges hr hP hx hp
  have h₃ := (r6_rows_arith hP hp).2.2.1
  have hz' : z ≤ e := by rcases hz with rfl|rfl; exact r4_aux_pos he; exact le_rfl
  have hm := h.level e he p.1 (mem_Icc.mp h₁).2 p.2 (mem_Icc.mp h₂).2
  refine ⟨?_,le_trans ?_ hm⟩
  · rcases hz with rfl|rfl
    · simpa using hc
    · exact h₃.mul_right hc
  · gcongr

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispUnmask

-/
section
open Finset
open scoped ContDiff
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

def r6CompleteBox (H ρ σ e N C z : ℕ) (t τ : ℤ) (S T : Finset ℕ) (a b : ℕ → ℂ) :=
  r3GeoBox ρ (z*σ) t τ H (r3Divided (Icc C (2*C)) z) S T
    (r3GeoWeight e (z*σ) (fun c => r5CW ((c:ℝ)/((C:ℝ)/z)))
      r5DispersionSchwartzTest N τ) a b

theorem r6_complete_support {C z : ℕ} (hc : 0 < C) (hz : 0 < z) :
    ∀ c ∉ r3Divided (Icc C (2*C)) z, r5CW ((c:ℝ)/((C:ℝ)/z)) = 0 :=
  r3_box_support_shift (C := C) (A := r5CW) hz (fun _ => r5_CW_support_slot hc)

theorem r6_CW_complex : ContDiff ℝ ∞ (fun x => (r5CW x:ℂ)) :=
  Complex.ofRealCLM.contDiff.comp r5_CW_smooth

theorem r6_divided_one (I : Finset ℕ) : r3Divided I 1 = I := by
  ext c
  rw [r3_divided_support (by decide : 0 < 1),one_mul]

theorem r6_complete_one (H ρ σ e N C : ℕ) (t τ : ℤ) (S T : Finset ℕ) (a b : ℕ → ℂ) :
    r6CompleteBox H ρ σ e N C 1 t τ S T a b =
    r3GeoBox ρ σ t τ H (Icc C (2*C)) S T (r5GeoTest e σ C N τ) a b := by
  simp only [r6CompleteBox,r6_divided_one,one_mul,Nat.cast_one,div_one,r5GeoTest]

theorem r6_unmask {H N e ρ σ C : ℕ} {t τ : ℤ} {S T : Finset ℕ}
    {a b : ℕ → ℂ} {L : ℝ} (he : e ∈ r4Aux H N)
    (h : ∀ z : ℕ, z = 1 ∨ z = e →
      ‖r6CompleteBox H ρ σ e N C z t τ S T a b‖ ≤
      L * Real.sqrt (coeffSq S a) * Real.sqrt (coeffSq T b)) :
    ‖r3GeoBox ρ σ t τ H (r5CSlot C e) S T (r5GeoTest e σ C N τ) a b‖ ≤
    2*L * Real.sqrt (coeffSq S a) * Real.sqrt (coeffSq T b) := by
  have h₁ := h 1 (Or.inl rfl)
  rw [r6_complete_one] at h₁
  rcases r6_aux_prime he with rfl|hp
  · have hu : r5CSlot C 1 = Icc C (2*C) := by simp [r5CSlot]
    rw [hu]
    exact h₁.trans (by linarith only [h₁,norm_nonneg (r3GeoBox ρ σ t τ H
      (Icc C (2*C)) S T (r5GeoTest 1 σ C N τ) a b)])
  · rw [r5CSlot,r5GeoTest,r3_box_prime_physical hp]
    refine (norm_sub_le _ _).trans ((add_le_add h₁ (h e (Or.inr rfl))).trans_eq ?_)
    ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispFactor

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

def r6SpecFactor (k : ℕ) (P ρ C U V θ : ℝ) :=
  let m := k+1
  8 * (m:ℝ)^3 * (m+1:ℝ) * ((m:ℝ) + (k+(m:ℝ)) + 1) *
    (4 * max ((2^k*U*V)/P^2) (C^2/ρ))^θ *
    (Real.sqrt (1 + max P U / P) * Real.sqrt (1 + max P V / P))

theorem r6_factor_identity (k : ℕ) (D P ρ C U V θ : ℝ) (S T : Finset ℕ) (a b : ℕ → ℂ) :
    coefficientFactor D P U V (2^k*U*V) ρ C θ k (k+1) S T a b =
    (D * r6SpecFactor k P ρ C U V θ) * Real.sqrt (coeffSq S a) * Real.sqrt (coeffSq T b) := by
  unfold coefficientFactor r6SpecFactor
  ring

theorem r6_max_div_mono {P P' U : ℝ} (hP : 0 < P) (h : P ≤ P') (hu : 0 ≤ U) :
    max P' U / P' ≤ max P U / P := by
  have hP' := hP.trans_le h
  rw [← max_div_div_right hP'.le, ← max_div_div_right hP.le,
    div_self hP'.ne',div_self hP.ne']
  exact max_le_max le_rfl (div_le_div_of_nonneg_left hu hP h)

theorem r6_factor_mono {k : ℕ} {P P' ρ C C' U V θ : ℝ} (hP : 0 < P) (h : P ≤ P')
    (hρ : 0 < ρ) (hc : 0 < C') (hc' : C' ≤ C)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hθ : 0 ≤ θ) :
    r6SpecFactor k P' ρ C' U V θ ≤ r6SpecFactor k P ρ C U V θ := by
  have h₁ := r6_max_div_mono hP h hu
  have h₂ := r6_max_div_mono hP h hv
  have hP' := hP.trans_le h
  have hC := hc.trans_le hc'
  unfold r6SpecFactor
  dsimp only
  gcongr

theorem r6_factor_level {k ρ σ C z : ℕ} {U V θ : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) (hc : 0 < C) (hz : 0 < z)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hθ : 0 ≤ θ) :
    r6SpecFactor k (ρ*(z*σ):ℕ) ρ ((C:ℝ)/z) U V θ ≤
    r6SpecFactor k (ρ*σ:ℕ) ρ C U V θ := by
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast hz
  exact r6_factor_mono (by positivity)
    (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hz)))
    (by positivity) (by positivity) (div_le_self (by positivity) hz') hu hv hθ

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispSpectral

-/
section
open Finset MeasureTheory
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 850000 in
theorem r6_box_spectral {μ : ℕ → Measure Ω}
    {B B' : Ω → ℕ → ℂ} {t s : Ω → ℝ} {D U V θ : ℝ} {ρ σ e z C N k : ℕ} (t₀ τ : ℤ)
    (he : 0 < e) (hρ : 0 < ρ) (hσ : 0 < σ) (hC : 0 < C) (hN : 0 < N) (hz : 0 < z)
    (hB : onRay B t) (hB' : onRay B' t)
    (hL : ∀ j, spectralSieve (μ j) B (2^j * D) (2^(2*j)) (ρ*(z*σ):ℕ) U)
    (hR : ∀ j, spectralSieve (μ j) B' (2^j * D) (2^(2*j)) (ρ*(z*σ):ℕ) V)
    (hD : 0 ≤ D) (hθ : 0 ≤ θ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ θ) (ht : ∀ i, |t i| ≤ (2:ℝ)^θ + ((2:ℝ)^θ)⁻¹)
    {S T : Finset ℕ} (hS : freqBox S U) (hT : freqBox T V) (a b : ℕ → ℂ)
    (hF : ((ρ*(z*σ):ℕ):ℝ)^2 ≤ 2^k/4) (hU : U < (2:ℝ)^k) (hV : V < (2:ℝ)^k)
    (K : ℂ → Ω → ℂ) (hK : ∀ ξ j, AEStronglyMeasurable (K ξ) (μ j))
    {W : ℂ → ℝ} (hW : ∀ ξ, 0 ≤ W ξ) (hiW : Integrable W volume)
    (hb : ∀ ξ j, ∀ᵐ i ∂μ j, ‖K ξ i‖ ≤ W ξ / (2^j)^6 *
      (max 1 (bessel (2^k*U*V) (ρ*(z*σ):ℕ) ((C:ℝ)/z) ρ))^(s i))
    (htrace : ∀ ξ, ∀ m ∈ S, ∀ n ∈ T, geom ρ (z*σ) (τ*t₀)
       (fun w => 𝓕 (profile r6_CW_complex ((𝓕 r5DispersionSchwartzTest).smooth ⊤)
         (dualScale τ e σ C N U) (xScale ρ σ k C U V) w) ξ) m (2^k*n) =
       ∫ i, atom B B' (K ξ) m (2^k*n) i ∂Measure.sum μ) :
    ‖r6CompleteBox (2^k) ρ σ e N C z t₀ τ S T a b‖ ≤
      ((∫ ξ, W ξ)*D*r6SpecFactor k (ρ*σ:ℕ) ρ C U V θ) *
        Real.sqrt (coeffSq S a) * Real.sqrt (coeffSq T b) := by
  have hscale : xScale ρ (z*σ) k ((C:ℝ)/z) U V = xScale ρ σ k C U V ∧
      dualScale τ e (z*σ) ((C:ℝ)/z) N U = dualScale τ e σ C N U := by
    unfold xScale dualScale
    push_cast
    constructor <;> congr 1 <;> field_simp
  have h₀ := r3_box_spectral t₀ τ r5DispersionSchwartzTest r6_CW_complex _
    (r6_complete_support hC hz) zero_lt_one (by norm_num : (0:ℝ) < 2)
    (fun _ => r5_CW_support) he (by positivity) (by positivity : 0 < (N:ℝ)) hB hB'
    hL hR hD (by positivity) hθ hs ht hS hT a b k hF hU hV K hK hW hiW hb
    (by simp only [hscale.1,hscale.2]; exact htrace)
  rw [r6_factor_identity] at h₀
  have hn := integral_nonneg (μ := volume) hW
  have hv := r6_factor_level (k := k) hρ hσ hC hz
    (le_trans (by norm_num) hS.1) (le_trans (by norm_num) hT.1) hθ
  refine h₀.trans ?_
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (mul_nonneg hn hD))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispBound

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

variable {k M N Q D R e F B C u v : ℕ} {t τ : ℤ} {δ L : ℝ}
  {P : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {ξ : ℤ → ℕ × ℕ → ℂ}

theorem r6_height_support {s : Bool} {H : ℕ} (hr : 0 < R)
    (hP : P ⊆ r5PhysP s H R e)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2))
    {n : ℕ} (hn : n ∈ r3Heights (r3J B (Icc 1 F) P t) p) :
    n ≤ 4*F*B*r5WSize s R*p.2 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
  obtain ⟨hj',rfl⟩ := mem_filter.mp hj
  exact (r3_support hr (r5_wsize_pos (!s) hr) (r5_wsize_mul s R).ge B (Icc 1 F) P t
    (Subset.refl _) (fun r h => r5_physP_slots (hP h)) hx j hj').2.1

def r6LocalEstimate (k ρ σ e N C : ℕ) (t τ : ℤ) (U V : ℝ)
    (S T : Finset ℕ) (a b : ℕ → ℂ) (L : ℝ) : Prop :=
  ∀ z : ℕ, z = 1 ∨ z = e → 0 < z → ρ.Coprime (z*σ) →
    ((ρ*(z*σ):ℕ):ℝ)^2 ≤ 2^k/4 → U < (2:ℝ)^k → V < (2:ℝ)^k →
    freqBox S U → freqBox T V →
    ‖r6CompleteBox (2^k) ρ σ e N C z t τ S T a b‖ ≤
      L * Real.sqrt (coeffSq S a) * Real.sqrt (coeffSq T b)

set_option maxHeartbeats 700000 in
theorem r6_local_apply (h : R6DispRanges (2^k) M N Q D R δ)
    [NeZero e] (he : e ∈ r4Aux (2^k) N) (hr : 0 < R)
    (hP : P ⊆ r5PhysP (r5DispShort (2^k) N) (2^k) R e)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2))
    (hp : p ∈ r3Rows (r3J B (Icc 1 F) P t)) (hu : u ∈ range (k+1)) (hv : v ∈ range (k+1))
    (hl : 0 ≤ L) :
    let S := r3Bucket (Icc 1 ⌊r6DispY N e C δ p.2⌋₊) u
    let T := r3Bucket (r3Heights (r3J B (Icc 1 F) P t) p) v
    let a := r3DispLeft e p.2 τ
    let b := r3DispRight (r3β B (Icc 1 F) P t ξ) p
    (r3Width u ≤ r6DispY N e C δ p.2 →
      r3Width v ≤ (↑(4*F*B*r5WSize (r5DispShort (2^k) N) R*p.2:ℕ):ℝ) →
      r6LocalEstimate k p.1 p.2 e N C t τ (r3Width u) (r3Width v) S T a b L) →
    freqBox S (r3Width u) → freqBox T (r3Width v) →
    ‖r3GeoBox p.1 p.2 t τ (2^k) (r5CSlot C e) S T (r5GeoTest e p.2 C N τ) a b‖ ≤
      2*L * Real.sqrt (coeffSq S a) * Real.sqrt (coeffSq T b) := by
  intro S T a b hbox hS hT
  by_cases hs : S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hs,r3GeoBox,sum_empty,norm_zero]
    positivity
  by_cases ht : T.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ht]
    simp only [r3GeoBox,sum_empty,sum_const_zero,norm_zero]
    positivity
  obtain ⟨m,hm⟩ := hs
  obtain ⟨n,hn⟩ := ht
  have hm' := mem_Icc.mp (mem_filter.mp hm).1
  have hx' : 0 < ⌊r6DispY N e C δ p.2⌋₊ := hm'.1.trans hm'.2
  have h₁ := (hS.2 _ hm).1.le.trans ((Nat.cast_le.mpr hm'.2).trans
    (Nat.floor_le ((Nat.floor_pos.mp hx').trans' zero_le_one)))
  have h₂ := (hT.2 _ hn).1.le.trans (Nat.cast_le.mpr
    (r6_height_support hr hP hx (mem_filter.mp hn).1))
  apply r6_unmask he
  intro z hz
  have hz' : 0 < z := by rcases hz with rfl|rfl; decide; exact r4_aux_pos he
  obtain ⟨hcop,hlev⟩ := r6_rows_level h he hr hP hx hp hz
  exact hbox h₁ h₂ z hz hz' hcop (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hlev)
    (r6_width_lt hu) (r6_width_lt hv) hS hT

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispCosts

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r6OffCost (F B R D K e k M N : ℕ) (ε L : ℝ) :=
  64 * (F:ℝ) * B^2 * R^2 * D^2 *
      ((2 * (N*‖𝓕 (r5DispersionSchwartzTest : ℝ → ℂ) 0‖) / e) *
        r3Tau (2^k * r3Height B F R D K)) +
    (ε + ((N:ℝ)*(2*R)/e) * (2*((k:ℝ)+1)^2*(L*Real.sqrt M)) * (4*R*D) *
        Real.sqrt (r3Energy B F R D K))

def r6GeoCost (s : Bool) (N R e F B C k M : ℕ) (ε L : ℝ) :=
  let D := r5WSize (!s) R
  let K := r5WSize s R
  8 * (F : ℝ) * B * R * D * (r3Tau (B * (2*R) * (2*D)) : ℝ)^2 *
      (((2*C+1) * ((3*N)/e + 1) : ℕ) : ℝ) +
    2 * r6OffCost F B R D K e k M N ε L

def r6PhysCost (s : Bool) (H M N Q R d F : ℕ) (U V ε Z : ℝ) :=
  U^2 * V^2 * (
    r5CSCost (4*N*r5WSize s R) d M ((R:ℝ)*r5WSize (!s) R) ((Q:ℝ)*r5WSize s R)
      ((H:ℝ)/((M:ℝ)*N)) Z (Icc 1 F) (r4Band Q) (Ioc N (2*N)) (r5W s H R) + ε)

def r6DispCost (H M N Q D R J k T : ℕ) (δ : ℝ) (L : ℕ → ℕ → ℝ) :=
  let s := r5DispShort H N
  let F := r6DispF N Q D (r4ZeroE H N)
  let B := r6DispB M Q D R δ
  let ε : ℝ := 1/(H:ℝ)^T
  ∑ d ∈ r4Ds H D, ∑ e ∈ r4Aux H N,
    2*r6PhysCost s H M N Q R d F (r5DispU H N) (r5DispV J D R) ε
       (r5SquareBound s H N R e (fun C =>
         r6GeoCost s N R e F B C k (r6DispM N e C (r5WSize (!s) R) δ) ε (2*L e C)))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispSharp

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r6_secondary_sharp (s : Bool) {N R e C : ℕ} {δ : ℝ}
    (hn : 0 < N) (hδ : 0 < δ) (hc : C ≤ 3*(N*r5WSize s R)) :
    (r6DispM N e C (r5WSize (!s) R) δ : ℝ) ≤ 24*δ*e*R*r5WSize (!s) R := by
  unfold r6DispM r6DispY
  refine (Nat.floor_le (by positivity)).trans ?_
  have h : e*(4*(r5WSize (!s) R)^2*(2*C)) ≤ 24*e*R*r5WSize (!s) R*N := by
    calc
      _ ≤ e*(4*(r5WSize (!s) R)^2*(2*(3*(N*r5WSize s R)))) := by gcongr
      _ = 24*e*(r5WSize s R*r5WSize (!s) R)*r5WSize (!s) R*N := by ring
      _ = _ := by rw [r5_wsize_mul]
  have h' : (↑(e*(4*(r5WSize (!s) R)^2*(2*C)):ℕ):ℝ) ≤ 24*e*R*r5WSize (!s) R*N :=
    by exact_mod_cast h
  calc
    _ ≤ δ * (24*e*R*r5WSize (!s) R*N/(N:ℝ)) := by gcongr
    _ = _ := by field_simp

end
end Goldbach.Dyadic2k.HighModulus
end

