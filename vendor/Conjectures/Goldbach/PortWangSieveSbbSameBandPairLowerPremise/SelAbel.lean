import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.DualKernel
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileArrayDefs

/- JOrth -/
section

/-! Finite orthogonality for reciprocal phases. Both intervals can cross
zero and can be longer than the modulus. We record the multiplicities
separately before specializing to the positive frequency box. -/

open Finset Goldbach.Dyadic2k.HighModulus.BilateralLocal BB.Second
open scoped ComplexConjugate

namespace BB.Spectrum

private theorem card_progression {ι : Type} {r : ℕ} [NeZero r]
    (s : Finset ι) (t : ι → ℤ) (hti : Set.InjOn t ↑s)
    {U : ℝ} (hu : 0 ≤ U)
    (hs : ∀ i ∈ s, ∀ j ∈ s, (t i:ℝ) - (t j:ℝ) ≤ U)
    (he : ∀ i ∈ s, ∀ j ∈ s, (t i:ZMod r) = t j) :
    (s.card:ℝ) ≤ U/r + 1 := by
  have hr : 0 < r := NeZero.pos _
  rcases s.eq_empty_or_nonempty with h|h
  · subst s
    simp only [card_empty, Nat.cast_zero]
    positivity
  obtain ⟨m, hm, ht⟩ := s.exists_min_image t h
  let g : ι → ℕ := fun i => ((t i - t m)/(r:ℤ)).toNat
  have hg (i) (hi : i ∈ s) : (r:ℤ) * g i = t i - t m := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ r).mp (he m hm i hi)
    unfold g
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg (sub_nonneg.mpr (ht i hi)) (by positivity))]
    exact Int.mul_ediv_cancel' hd
  have ht' : s.card ≤ (range (⌊U/r⌋₊+1)).card := by
    apply card_le_card_of_injOn g
    · intro i hi
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      rw [le_div_iff₀ (by positivity), mul_comm]
      have : (r:ℝ) * (g i:ℝ) = (t i:ℝ) - t m := by exact_mod_cast hg i hi
      exact this.le.trans (hs i hi m hm)
    · intro i hi j hj hij
      exact hti hi hj (sub_left_inj.mp ((hg i hi).symm.trans
        ((congrArg (fun q : ℕ => (r:ℤ)*q) hij).trans (hg j hj))))
  rw [card_range] at ht'
  have hcast := Nat.cast_le (α := ℝ) |>.mpr ht'
  rw [Nat.cast_add, Nat.cast_one] at hcast
  exact hcast.trans (by gcongr; exact Nat.floor_le (by positivity))

private theorem parseval {r : ℕ} [NeZero r] (f : ZMod r → ℂ) :
    (∑ k : ZMod r, ‖∑ j : ZMod r, f j * ZMod.stdAddChar (k*j)‖^2) =
      (r:ℝ) * ∑ j : ZMod r, ‖f j‖^2 := by
  have pair (k j l : ZMod r) :
      f j * ZMod.stdAddChar (k*j) * conj (f l * ZMod.stdAddChar (k*l)) =
        (f j * conj (f l)) * ZMod.stdAddChar (k*(j-l)) := by
    rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  apply Complex.ofReal_injective
  simp only [← Complex.normSq_eq_norm_sq, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast, ← Complex.mul_conj, map_sum]
  simp only [sum_mul, mul_sum, pair]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp only [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar r),
    ZMod.card, sub_eq_zero, Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]
  simp [mul_comm]

private theorem transform_bound {ι : Type} {r : ℕ} [NeZero r]
    (S : Finset ι) (J : Finset ℤ) (κ : ι → ZMod r) (ρ : ℤ → ZMod r)
    (w : ℤ → ℂ) {C D : ℝ} (hc : 0 ≤ C)
    (hk : ∀ x : ZMod r, ((S.filter fun m => κ m = x).card : ℝ) ≤ C)
    (hj : ∀ x : ZMod r, ((J.filter fun j => ρ j = x).card : ℝ) ≤ D) :
    (∑ m ∈ S, ‖∑ j ∈ J, w j * ZMod.stdAddChar (κ m * ρ j)‖^2) ≤
      C * ((r:ℝ) * (D * ∑ j ∈ J, ‖w j‖^2)) := by
  let g : ZMod r → ℂ := fun x => ∑ j ∈ J with ρ j = x, w j
  let F : ZMod r → ℂ := fun t => ∑ x : ZMod r, g x * ZMod.stdAddChar (t*x)
  have hF (t : ZMod r) : (∑ j ∈ J, w j * ZMod.stdAddChar (t * ρ j)) = F t := by
    rw [← sum_fiberwise J ρ]
    refine sum_congr rfl ?_
    intro x _
    unfold g
    rw [sum_mul]
    exact sum_congr rfl (fun j hj => by rw [(mem_filter.mp hj).2])
  have hg : (∑ x, ‖g x‖^2) ≤ D * ∑ j ∈ J, ‖w j‖^2 := by
    rw [← sum_fiberwise J ρ, mul_sum]
    refine sum_le_sum ?_
    intro x _
    let E := J.filter (fun j => ρ j = x)
    calc
      _ ≤ (∑ j ∈ E, ‖w j‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
      _ ≤ (E.card:ℝ) * ∑ j ∈ E, ‖w j‖^2 := by
        simpa using sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℝ)) (fun j => ‖w j‖)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hj x) (by positivity)
  simp only [hF]
  calc
    _ ≤ C * ∑ t, ‖F t‖^2 := by
      rw [← sum_fiberwise_of_maps_to' (s := S) (t := univ) (g := κ)
        (fun m _ => mem_univ _) (fun t => ‖F t‖^2), mul_sum]
      refine sum_le_sum (fun x _ => ?_)
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hk x) (by positivity)
    _ ≤ _ := by
      unfold F
      rw [parseval]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity)) hc

private theorem inv_eq {r : ℕ} {x y : ZMod r} (hx : IsUnit x) (hy : IsUnit y)
    (h : x⁻¹ = y⁻¹) : x = y := by
  calc
    x = x * (y * y⁻¹) := by rw [ZMod.mul_inv_of_unit _ hy, mul_one]
    _ = y * (x * x⁻¹) := by rw [h]; ring
    _ = y := by rw [ZMod.mul_inv_of_unit _ hx, mul_one]

private theorem span {r : ℕ} {J : Finset ℤ} {Z : ℝ}
    (hJ : ∀ j ∈ J, r.Coprime j.natAbs ∧ |(j:ℝ)| ≤ Z)
    (i : ℤ) (hi : i ∈ J) (j : ℤ) (hj : j ∈ J) : (i:ℝ)-j ≤ 2*Z := by
  linarith [(abs_le.mp (hJ i hi).2).2, (abs_le.mp (hJ j hj).2).1]

private theorem j_bound {ι : Type} {r : ℕ} [NeZero r] {J : Finset ℤ} {K : Finset ι}
    {Z U : ℝ} {τ d : ℤ} (hτ : |τ| = 1) (hd : r.Coprime d.natAbs)
    (hJ : ∀ j ∈ J, r.Coprime j.natAbs ∧ |(j:ℝ)| ≤ Z)
    (t : ι → ℤ) (hi : Set.InjOn t ↑K)
    (hK : ∀ k ∈ K, ∀ l ∈ K, (t k:ℝ)-(t l:ℝ) ≤ U)
    (hz : 0 ≤ Z) (hu : 0 ≤ U) (w : ℤ → ℂ) :
    (∑ k ∈ K, ‖∑ j ∈ J, w j * phase r (τ*t k) (d*j)‖^2) ≤
      (U+r)*(2*Z/r+1)*(∑ j ∈ J, ‖w j‖^2) := by
  have hr : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos r
  have hτ' : IsUnit (τ:ZMod r) := by
    have ht : τ.natAbs = 1 := by exact_mod_cast (Int.natCast_natAbs τ).trans hτ
    rw [dual_unit, ht]
    exact Nat.coprime_one_left _
  have hd' : IsUnit (d:ZMod r) := (dual_unit _ _).mpr hd.symm
  have hj' (j) (hj : j ∈ J) : IsUnit ((d*j:ℤ):ZMod r) := by
    rw [Int.cast_mul]
    exact hd'.mul ((dual_unit _ _).mpr (hJ j hj).1.symm)
  let κ : ι → ZMod r := fun i => ((τ*t i:ℤ):ZMod r)
  let ρ : ℤ → ZMod r := fun j => ((d*j:ℤ):ZMod r)⁻¹
  have hk (x : ZMod r) : ((K.filter (fun i => κ i = x)).card:ℝ) ≤ U/r + 1 := by
    refine card_progression _ t (hi.mono (filter_subset _ _)) hu ?_ ?_
    · exact fun i h₁ j h₂ => hK i (mem_filter.mp h₁).1 j (mem_filter.mp h₂).1
    · intro i h₁ j h₂
      apply hτ'.mul_right_inj.mp
      rw [← Int.cast_mul, ← Int.cast_mul]
      exact (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm
  have hj (x : ZMod r) : ((J.filter (fun j => ρ j = x)).card:ℝ) ≤ 2*Z/r + 1 := by
    refine card_progression _ id (fun _ _ _ _ he => he) (by positivity) ?_ ?_
    · exact fun i h₁ j h₂ => span hJ i (mem_filter.mp h₁).1 j (mem_filter.mp h₂).1
    · intro i h₁ j h₂
      apply hd'.mul_right_inj.mp
      rw [← Int.cast_mul, ← Int.cast_mul]
      exact inv_eq (hj' i (mem_filter.mp h₁).1) (hj' j (mem_filter.mp h₂).1)
        ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
  simp only [phase_eq]
  apply (transform_bound K J κ ρ w (by positivity : 0 ≤ U/r+1) hk hj).trans_eq
  rw [← mul_assoc, div_add_one hr.ne', div_mul_cancel₀ _ hr.ne']
  ring

theorem jOrth_weighted {r : ℕ} [NeZero r] {J K : Finset ℤ} {Z U : ℝ} {τ d : ℤ}
    (hτ : |τ| = 1) (hd : r.Coprime d.natAbs)
    (hJ : ∀ j ∈ J, r.Coprime j.natAbs ∧ |(j:ℝ)| ≤ Z)
    (hK : ∀ k ∈ K, ∀ l ∈ K, (k:ℝ)-l ≤ U)
    (hz : 0 ≤ Z) (hu : 0 ≤ U) (w : ℤ → ℂ) :
    (∑ k ∈ K, ‖∑ j ∈ J, w j * phase r (τ*k) (d*j)‖^2) ≤
      (U+r)*(2*Z/r+1)*(∑ j ∈ J, ‖w j‖^2) :=
  j_bound hτ hd hJ id (fun _ _ _ _ he => he) hK hz hu w

private theorem j_card {r : ℕ} {J : Finset ℤ} {Z : ℝ}
    (hJ : ∀ j ∈ J, r.Coprime j.natAbs ∧ |(j:ℝ)| ≤ Z)
    (hz : 0 ≤ Z) : (J.card:ℝ) ≤ 2*Z+1 := by
  simpa only [Nat.cast_one, div_one] using
    card_progression (r := 1) J id (fun _ _ _ _ he => he)
      (by positivity : (0:ℝ) ≤ 2*Z) (span hJ) (fun _ _ _ _ => Subsingleton.elim _ _)

end BB.Spectrum

namespace BB.Second

theorem jOrth {r : ℕ} [NeZero r] {J : Finset ℤ} {S : Finset ℕ} {Z M : ℝ} {τ d : ℤ}
    (hτ : |τ| = 1) (hd : r.Coprime d.natAbs)
    (hJ : ∀ j ∈ J, r.Coprime j.natAbs ∧ |(j:ℝ)| ≤ Z)
    (hS : ∀ m ∈ S, (m:ℝ) ≤ 2*M) (hz : 0 ≤ Z) (hm : 0 ≤ M) :
    coeffSq S (fun m => ∑ j ∈ J, phase r (τ*m) (d*j)) ≤
      (2*M+r)*(2*Z/r+1)*(2*Z+1) := by
  have hs : ∀ k ∈ S, ∀ l ∈ S, ((k:ℤ):ℝ)-((l:ℤ):ℝ) ≤ 2*M := by
    intro k hk l _
    push_cast
    exact (sub_le_self _ (by positivity)).trans (hS k hk)
  have h := Spectrum.j_bound hτ hd hJ (fun k : ℕ => (k:ℤ))
    (fun _ _ _ _ he => Int.ofNat_injective he) hs hz (by positivity) (fun _ => 1)
  simp only [one_mul, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Spectrum.j_card hJ hz) (by positivity))

theorem jSingle {r : ℕ} [NeZero r] {J : Finset ℤ} {Z : ℝ} {τ d : ℤ}
    (hJ : ∀ j ∈ J, r.Coprime j.natAbs ∧ |(j:ℝ)| ≤ Z)
    (hz : 0 ≤ Z) (m : ℕ) :
    ‖∑ j ∈ J, phase r (τ*m) (d*j)‖ ≤ 2*Z+1 := by
  refine (norm_sum_le _ _).trans ?_
  simpa [phase_eq, AddChar.norm_apply] using Spectrum.j_card hJ hz

end BB.Second

end

/- SelAbelBase -/
section

/-! Discrete summation by parts over arbitrary sets of progression labels.
The profile variable may depend on both frequencies and the
factorization of the second frequency. -/

open Finset BB.Second BB.Spectrum Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ContDiff

noncomputable section
namespace BB.Profile

theorem fiber_card {n : ℕ} (hn : 0 < n) (I : Finset (ℕ × ℕ))
    (hi : ∀ a ∈ I, a.1 * a.2 = n) : I.card ≤ n.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro a ha
    exact Nat.mem_divisors.mpr ⟨⟨a.2,(hi a ha).symm⟩,hn.ne'⟩
  · intro a ha b hb he
    have h : a.1 * a.2 = b.1 * b.2 := (hi a ha).trans (hi b hb).symm
    have hp : 0 < a.1 := Nat.pos_of_dvd_of_pos ⟨a.2,(hi a ha).symm⟩ hn
    change a.1 = b.1 at he
    rw [←he] at h
    exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hp h)

namespace Parts

theorem regular_sum {ι : Type} {I : Finset ι} {f : ι → ℝ → ℂ} {R Z : ℝ}
    (hr : 0 ≤ R) (hz : 0 ≤ Z) (hi : (I.card:ℝ) ≤ Z) (hf : ∀ a ∈ I, Regular (f a) R) :
    Regular (fun x => ∑ a ∈ I, f a x) (R*Z) := by
  refine ⟨ContDiff.sum (fun a ha => (hf a ha).smooth), ?_, by positivity, ?_⟩
  · intro x hx
    by_contra h
    apply hx
    exact sum_eq_zero fun a ha => by
      by_contra hn
      exact h ((hf a ha).supp hn)
  · intro x n hn
    rw [iteratedDeriv_fun_sum (f:=f) (fun a ha => ((hf a ha).smooth.of_le
      (show (n:WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)).contDiffAt)]
    calc
      _ ≤ ∑ _a ∈ I, R := (norm_sum_le _ _).trans (sum_le_sum fun a ha => (hf a ha).bound x n hn)
      _ ≤ R*Z := by
        rw [sum_const,nsmul_eq_mul,mul_comm R]
        exact mul_le_mul_of_nonneg_right hi hr

variable {r s : ℕ} {ε : ℤ} {D : ℝ}

theorem summable_log {f : ℝ → ℂ} {R : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hd : 0 < D) (hf : Regular f R) (m n : ℕ) :
    Summable (fun c => geomTerm r s c ε (logTest D f) m n) := by
  have he : ∀ x < Real.exp (-60) * D, logTest D f x = 0 := by
    intro x hx
    unfold logTest
    split
    · rename_i hp
      by_contra hn
      exact (not_lt_of_ge (hf.supp hn).1)
        ((Real.log_lt_iff_lt_exp (div_pos hp hd)).mpr ((div_lt_iff₀ hd).mpr hx))
    · rfl
  obtain ⟨_,hc⟩ := geom_compact hr hs (show 0 < Real.exp (-60) * D by positivity) ε m n
  exact (hc _ he).1

theorem geom_sum {ι : Type} {I : Finset ι} {f : ι → ℝ → ℂ} {R : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hd : 0 < D) (hf : ∀ a ∈ I, Regular (f a) R)
    (ε : ℤ) (m n : ℕ) :
    ∑ a ∈ I, geom r s ε (logTest D (f a)) m n =
      geom r s ε (logTest D (fun x => ∑ a ∈ I, f a x)) m n := by
  unfold geom
  rw [←Summable.tsum_finsetSum (f:=fun a c => geomTerm r s c ε (logTest D (f a)) m n)
    (fun a ha => summable_log hr hs hd (hf a ha) m n)]
  apply tsum_congr
  intro c
  conv_lhs => enter [2,a]; rw [geomTerm_split]
  rw [←sum_mul, geomTerm_split r s c ε (logTest D (fun x => ∑ a ∈ I, f a x))]
  unfold logTest
  split <;> simp

theorem geom_sub {f g : ℝ → ℂ} {R : ℝ} (hr : 0 < r) (hs : 0 < s) (hd : 0 < D)
    (hf : Regular f R) (hg : Regular g R) (ε : ℤ) (m n : ℕ) :
    geom r s ε (logTest D f) m n - geom r s ε (logTest D g) m n =
      geom r s ε (logTest D (fun x => f x - g x)) m n := by
  unfold geom
  rw [←(summable_log (ε:=ε) hr hs hd hf m n).tsum_sub (summable_log hr hs hd hg m n)]
  apply tsum_congr
  intro c
  rw [geomTerm_split,geomTerm_split r s c ε (logTest D g),
    geomTerm_split r s c ε (logTest D (fun x => f x - g x)), ←sub_mul]
  unfold logTest
  split <;> simp

theorem telescope (F : ℤ → ℂ) {a b : ℤ} (hab : a ≤ b) :
    ∑ k ∈ Ico a b, (F k - F (k+1)) = F a - F b := by
  have h : ∑ k ∈ Ico a b, F (k+1) = ∑ k ∈ Ioc a b, F k := by
    apply sum_bij (fun i _ => i+1)
    · intro i hi
      simp only [mem_Ico,mem_Ioc] at hi ⊢
      omega
    · intro i _ j _ e
      omega
    · intro j hj
      exact ⟨j-1,by simp only [mem_Ioc,mem_Ico] at hj ⊢; omega,by omega⟩
    · intro i _
      rfl
  have hi : F b + ∑ k ∈ Ico a b, F k = F a + ∑ k ∈ Ioc a b, F k := by
    rw [←sum_insert (by simp : b ∉ Ico a b),←sum_insert (by simp : a ∉ Ioc a b),
      insert_right_Ico hab,insert_left_Ioc hab]
  rw [sum_sub_distrib,h]
  linear_combination hi

theorem abel (F z : ℤ → ℂ) {a b : ℤ} {I : Finset ℤ} (hi : I ⊆ Icc a b) :
    ∑ j ∈ I, z j * F j =
      (∑ j ∈ I, z j) * F b +
      ∑ k ∈ Ico a b, (∑ j ∈ I with j ≤ k, z j) * (F k - F (k+1)) := by
  simp only [sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s:=Ico a b),←sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨hl,hu⟩ := mem_Icc.mp (hi hj)
  rw [←sum_filter, show (Ico a b).filter (fun k => j ≤ k) = Ico j b by
    ext x; simp only [mem_filter,mem_Ico]; omega,←mul_sum,telescope F hu]
  ring

end Parts
end BB.Profile
end

end

/- SelAbel -/
section

/-! Combining the orthogonal progression sums with a variable array of tests. -/

open Finset BB.Second BB.Spectrum Goldbach.Dyadic2k.HighModulus.BilateralLocal

noncomputable section
namespace BB.Profile

namespace Parts

def packet (S T : Finset ℕ) (Y : Finset ℤ) (z : ℕ → ℤ → ℂ) (W : ℕ → ℕ → ℂ) :=
  ∑ m ∈ S, ∑ n ∈ T, (∑ j ∈ Y, z m j) * W m n

theorem break_sum (S T : Finset ℕ) (z : ℕ → ℤ → ℂ) (W : ℤ → ℕ → ℕ → ℂ)
    {Y : Finset ℤ} {J : ℕ} (hY : Y ⊆ Icc (-(J:ℤ)) J) :
    ∑ m ∈ S, ∑ n ∈ T, ∑ j ∈ Y, z m j * W j m n =
    packet S T Y z (W J) + ∑ k ∈ Ico (-(J:ℤ)) J,
      packet S T (Y.filter fun j => j ≤ k) z (fun m n => W k m n - W (k+1) m n) := by
  simp only [packet]
  conv_lhs =>
    enter [2,m,2,n]
    rw [abel (fun j => W j m n) (z m) hY]
  simp only [sum_add_distrib]
  rw [sum_comm_cycle (s:=S) (t:=T) (u:=Ico (-(J:ℤ)) J)]

def labelSet (r J : ℕ) := (Icc (-(J:ℤ)) J).filter (fun j => r.Coprime j.natAbs)
def phaseRow (r : ℕ) (τ d : ℤ) (m : ℕ) (j : ℤ) := phase r (τ*m) (d*j)

def price (H r s J : ℕ) (δ D M N : ℝ) : ℝ :=
  max 1 D⁻¹ * (H:ℝ)^(1/4+δ:ℝ) * Real.sqrt (M*N/((r*s:ℕ):ℝ)) *
    ((2*(J:ℝ)+1) + Real.sqrt (N/((r*s:ℕ):ℝ)) *
      Real.sqrt ((2*M+r)*(2*(J:ℝ)/r+1)*(2*(J:ℝ)+1)))

theorem charge {H r s L J : ℕ} [NeZero r] {δ D M N R : ℝ} {ε τ d : ℤ}
    {S T : Finset ℕ} (h : ArrayAt H δ)
    (hr : Odd r) (hs : Odd s) (hrs : r.Coprime s)
    (hL : 0 < L) (hLH : L ≤ H) (hP : ((r*s : ℕ) : ℝ) ≤ (H:ℝ)^(1/2:ℝ))
    (hcop : L.Coprime (r*s)) (hε : |ε| = 1) (hτ : |τ| = 1) (hd : r.Coprime d.natAbs)
    (hD : (H:ℝ)^(-(9:ℝ)) ≤ D) (hD' : D ≤ (H:ℝ)^(δ/80:ℝ))
    (hM : M ≤ (H:ℝ)^10) (hN : N ≤ (H:ℝ)^10) (hS : freqBox S M) (hT : freqBox T N)
    {Y : Finset ℤ} (hY : Y ⊆ labelSet r J) (G : ℕ → ℕ → ℝ → ℂ)
    (hR : 0 ≤ R) (hG : ∀ m ∈ S, ∀ n ∈ T, Regular (G m n) R) :
    ‖packet S T Y (phaseRow r τ d) (fun m n => geom r s ε (logTest D (G m n)) m (L*n))‖ ≤
      R * price H r s J δ D M N := by
  have hk (j : ℤ) (hj : j ∈ Y) : r.Coprime j.natAbs ∧ |(j:ℝ)| ≤ J := by
    obtain ⟨hp,hc⟩ := mem_filter.mp (hY hj)
    exact ⟨hc, abs_le.mpr (by exact_mod_cast mem_Icc.mp hp)⟩
  have hm : 0 ≤ M := by linarith [hS.1]
  let b := fun m => ∑ j ∈ Y, phaseRow r τ d m j
  have hsng : ∀ m ∈ S, ‖b m‖ ≤ 2*(J:ℝ)+1 :=
    fun m _ => jSingle hk (Nat.cast_nonneg _) m
  have hor := jOrth (S:=S) hτ hd hk (fun m h => (hS.2 m h).2) (Nat.cast_nonneg _) hm
  apply (h r s L hr hs hrs hL hLH hP hcop ε hε D M N hD hD' hM hN S T hS hT
    G R hR hG b _ (by positivity) hsng).trans
  unfold price
  simp only [←mul_assoc]
  gcongr
  exact hor

theorem finish {J : ℕ} {T₀ R Z c : ℝ} (hr : 0 ≤ R) (hz : 0 ≤ Z)
    (hc : 0 ≤ c) (hJ : (J:ℝ)*T₀ ≤ 10^12) (x : ℂ) (f : ℤ → ℂ)
    (hx : ‖x‖ ≤ R*Z*c) (hf : ∀ i ∈ Ico (-(J:ℤ)) J, ‖f i‖ ≤ R*T₀*Z*c) :
    ‖x + ∑ i ∈ Ico (-(J:ℤ)) J, f i‖ ≤ 10^14*R*Z*c := by
  have hcard : ((Ico (-(J:ℤ)) J).card:ℝ) = 2*(J:ℝ) := by
    exact_mod_cast (show (Ico (-(J:ℤ)) J).card = 2*J by rw [Int.card_Ico]; omega)
  apply (norm_add_le _ _).trans
  apply (add_le_add hx ((norm_sum_le _ _).trans (sum_le_sum hf))).trans
  rw [sum_const,nsmul_eq_mul,hcard]
  calc
    _ = (1+2*((J:ℝ)*T₀)) * (R*Z*c) := by ring
    _ ≤ 10^14 * (R*Z*c) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end Parts

open Parts

theorem ArrayAt.abel {H r s L J : ℕ} [NeZero r] {δ D M N R Z T₀ : ℝ} {ε τ d : ℤ}
    {S T : Finset ℕ} (h : ArrayAt H δ)
    (hr : Odd r) (hs : Odd s) (hrs : r.Coprime s)
    (hL : 0 < L) (hLH : L ≤ H) (hP : ((r*s : ℕ) : ℝ) ≤ (H:ℝ)^(1/2:ℝ))
    (hcop : L.Coprime (r*s)) (hε : |ε| = 1) (hτ : |τ| = 1) (hd : r.Coprime d.natAbs)
    (hD : (H:ℝ)^(-(9:ℝ)) ≤ D) (hD' : D ≤ (H:ℝ)^(δ/80:ℝ))
    (hM : M ≤ (H:ℝ)^10) (hN : N ≤ (H:ℝ)^10) (hS : freqBox S M) (hT : freqBox T N)
    (I : ℕ → Finset (ℕ × ℕ)) (F : ℕ → ℕ → ℕ × ℕ → ℤ → ℝ → ℂ)
    (hR : 0 ≤ R) (hZ : 0 ≤ Z) (hI : ∀ n ∈ T, ((I n).card:ℝ) ≤ Z)
    (hT₀ : 0 ≤ T₀) (hJ : (J:ℝ)*T₀ ≤ 10^12)
    (hF : ∀ m ∈ S, ∀ n ∈ T, ∀ a ∈ I n, ∀ j ∈ Icc (-(J:ℤ)) J,
      Regular (F m n a j) R ∧
      (j < J → Regular (fun x => F m n a j x - F m n a (j+1) x) (R*T₀))) :
    ‖∑ m ∈ S, ∑ n ∈ T, ∑ a ∈ I n,
        ∑ j ∈ (Icc (-(J:ℤ)) J).filter (fun j => r.Coprime j.natAbs),
          phase r (τ*m) (d*j) * geom r s ε (logTest D (F m n a j)) m (L*n)‖ ≤
      10^14 * R * Z * max 1 D⁻¹ * (H:ℝ)^(1/4+δ:ℝ) * Real.sqrt (M*N/((r*s:ℕ):ℝ)) *
        ((2*J+1) + Real.sqrt (N/((r*s:ℕ):ℝ)) *
          Real.sqrt ((2*M+r)*(2*(J:ℝ)/r+1)*(2*J+1)))
    := by
  have hp : 0 < H := hL.trans_le hLH
  have hd₀ : 0 < D := lt_of_lt_of_le (by positivity) hD
  let Y := labelSet r J
  let z := phaseRow r τ d
  let G := fun (j : ℤ) (m n : ℕ) (x : ℝ) => ∑ a ∈ I n, F m n a j x
  let W := fun (j : ℤ) (m n : ℕ) => geom r s ε (logTest D (G j m n)) m (L*n)
  have hy : Y ⊆ Icc (-(J:ℤ)) J := filter_subset _ _
  have hG (j : ℤ) (hj : j ∈ Icc (-(J:ℤ)) J) (m : ℕ) (hm : m ∈ S)
      (n : ℕ) (hn : n ∈ T) : Regular (G j m n) (R*Z) :=
    regular_sum hR hZ (hI n hn) (fun a ha => (hF m hm n hn a ha j hj).1)
  have hre :
      (∑ m ∈ S, ∑ n ∈ T, ∑ a ∈ I n, ∑ j ∈ Y,
        z m j * geom r s ε (logTest D (F m n a j)) m (L*n)) =
      ∑ m ∈ S, ∑ n ∈ T, ∑ j ∈ Y, z m j * W j m n := by
    refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [←mul_sum]
    exact congrArg (z m j * ·) (Parts.geom_sum hr.pos hs.pos hd₀
      (f:=fun a => F m n a j) (fun a ha => (hF m hm n hn a ha j (hy hj)).1) ε _ _)
  let c := Parts.price H r s J δ D M N
  have hc : 0 ≤ c := by unfold c Parts.price; positivity
  have hb : ‖packet S T Y z (W J)‖ ≤ R*Z*c :=
    charge h hr hs hrs hL hLH hP hcop hε hτ hd hD hD' hM hN hS hT
      (Subset.refl _) (G J) (by positivity) (hG J (mem_Icc.mpr ⟨by omega, le_rfl⟩))
  have hu (i : ℤ) (hi : i ∈ Ico (-(J:ℤ)) J) :
      ‖packet S T (Y.filter (fun j => j ≤ i)) z (fun m n => W i m n - W (i+1) m n)‖ ≤
        R*T₀*Z*c := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    have h₃ := mem_Icc.mpr (show -(J:ℤ) ≤ i ∧ i ≤ J from ⟨h₁,h₂.le⟩)
    have h₄ := mem_Icc.mpr (show -(J:ℤ) ≤ i+1 ∧ i+1 ≤ J by omega)
    let Δ := fun (m n : ℕ) (x : ℝ) => G i m n x - G (i+1) m n x
    have hΔ (m : ℕ) (hm : m ∈ S) (n : ℕ) (hn : n ∈ T) : Regular (Δ m n) (R*T₀*Z) := by
      simp only [Δ,G,←sum_sub_distrib]
      exact regular_sum (by positivity) hZ (hI n hn)
        (f:=fun a x => F m n a i x - F m n a (i+1) x)
        (fun a ha => (hF m hm n hn a ha i h₃).2 h₂)
    have heq : packet S T (Y.filter (fun j => j ≤ i)) z (fun m n => W i m n - W (i+1) m n) =
        packet S T (Y.filter (fun j => j ≤ i)) z (fun m n =>
          geom r s ε (logTest D (Δ m n)) m (L*n)) := by
      refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
      exact congrArg (_ * ·) (geom_sub hr.pos hs.pos hd₀ (hG i h₃ m hm n hn)
        (hG (i+1) h₄ m hm n hn) ε _ _)
    rw [heq]
    exact charge h hr hs hrs hL hLH hP hcop hε hτ hd hD hD' hM hN hS hT
      (filter_subset _ _) Δ (by positivity) hΔ
  refine (le_of_eq (congrArg norm (hre.trans (break_sum S T z W hy)))).trans ?_
  refine (finish hR hZ hc hJ _ _ hb hu).trans_eq ?_
  unfold c Parts.price
  ring

end BB.Profile
end

end
