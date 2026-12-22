import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part037


/- Source module R9LocalChar

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped Classical

variable {ι : Type} {q : ℕ} {f : ι → ℂ}

def r9Twist (f : ι → ℂ) (n : ι → ℕ) (χ : DirichletCharacter ℂ q) :=
  ∑' i, χ (n i) * f i

def r9Cong (f : ι → ℂ) (n : ι → ℕ) (d q : ℕ) :=
  ∑' i, if (n i)^4 ≡ d^4 [MOD q] then f i else 0

theorem r9_twist_abs (hf : Summable (fun i => ‖f i‖)) (n : ι → ℕ)
    (χ : DirichletCharacter ℂ q) :
    Summable (fun i => ‖χ (n i) * f i‖) ∧ ‖r9Twist f n χ‖ ≤ ∑' i, ‖f i‖ := by
  have h (i : ι) : ‖χ (n i) * f i‖ ≤ ‖f i‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hf
  exact ⟨hs,(norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum h hf)⟩

theorem r9_fourth_count [Fact q.Prime] :
    ((univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ^4 = 1)).card ≤ 4 := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  refine le_trans ?_ ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 4 (1:ℂ)))
  apply card_le_card_of_injOn (fun χ => χ g.val)
  · intro χ hχ
    rw [mem_coe,Multiset.mem_toFinset,Polynomial.mem_nthRoots (by decide : 0 < (4:ℕ)),
      ← MulChar.pow_apply_coe,(mem_filter.mp hχ).2,MulChar.one_apply g.isUnit]
  · exact fun χ _ ψ _ h => (MulChar.eq_iff hg χ ψ).mpr h

theorem r9_twisted_orthogonality [NeZero q] {d : ℕ} (hd : d.Coprime q) (m : ℕ) (z : ℂ) :
    (∑ χ : DirichletCharacter ℂ q, χ ((↑(d^4:ℕ):ZMod q)⁻¹) * ((χ^4) m * z)) =
      (q.totient:ℂ) * (if m^4 ≡ d^4 [MOD q] then z else 0) := by
  have hu : IsUnit (↑(d^4:ℕ):ZMod q) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hd.pow_left _)
  have he (χ : DirichletCharacter ℂ q) : (χ^4) m = χ (↑(m^4:ℕ)) := by
    rw [MulChar.pow_apply' _ (by decide : (4:ℕ) ≠ 0),Nat.cast_pow,map_pow]
  simp_rw [he,← mul_assoc]
  rw [← sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
  have heq : ((↑(d^4:ℕ) : ZMod q) = ↑(m^4:ℕ)) ↔ m^4 ≡ d^4 [MOD q] :=
    eq_comm.trans (ZMod.natCast_eq_natCast_iff _ _ _)
  simp only [heq]
  split <;> simp

theorem r9_twisted_formula [NeZero q] {d : ℕ} (hd : d.Coprime q)
    (hf : Summable (fun i => ‖f i‖)) (n : ι → ℕ) :
    (q.totient:ℂ) * r9Cong f n d q =
      ∑ χ : DirichletCharacter ℂ q, χ ((↑(d^4:ℕ):ZMod q)⁻¹) * r9Twist f n (χ^4) := by
  let g (χ : DirichletCharacter ℂ q) (i : ι) :=
    χ ((↑(d^4:ℕ):ZMod q)⁻¹) * ((χ^4) (n i) * f i)
  have hs (χ : DirichletCharacter ℂ q) (_ : χ ∈ univ) : Summable (g χ) :=
    (r9_twist_abs hf n (χ^4)).1.of_norm.mul_left _
  unfold r9Cong r9Twist
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  exact tsum_congr (fun i => (r9_twisted_orthogonality hd (n i) (f i)).symm)

theorem r9_cong_bound [Fact q.Prime] {d : ℕ} (hd : d.Coprime q)
    (hf : Summable (fun i => ‖f i‖)) (n : ι → ℕ) {U : ℝ} (hU : 0 ≤ U)
    (ht : ∀ χ : DirichletCharacter ℂ q, χ^4 ≠ 1 → ‖r9Twist f n (χ^4)‖ ≤ U) :
    ‖r9Cong f n d q‖ ≤ U + 4 * (∑' i, ‖f i‖) / (q.totient:ℝ) := by
  have hp : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (Fact.out : q.Prime).pos
  let S := ∑' i, ‖f i‖
  have hS : 0 ≤ S := tsum_nonneg fun _ => norm_nonneg _
  rw [← mul_le_mul_iff_right₀ hp,← Complex.norm_natCast (n := q.totient),← norm_mul,
    r9_twisted_formula hd hf n]
  simp only [Complex.norm_natCast,mul_add,mul_div_cancel₀ _ hp.ne']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q, (U + if χ^4 = 1 then S else 0) := by
      apply sum_le_sum
      intro χ hχ
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      split
      · exact (r9_twist_abs hf n (χ^4)).2.trans (le_add_of_nonneg_left hU)
      · rw [add_zero]
        exact ht χ (by assumption)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
        card_univ,← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (by exact_mod_cast r9_fourth_count (q := q)) hS)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9LocalBlock

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {N : ℕ} {a : ℕ → R8Pair → ℂ} {W : ℕ → ℕ → ℝ} {T : ℝ}

def r9Test (a : ℕ → R8Pair → ℂ) (W : ℕ → ℕ → ℝ) (X : ℕ) (v : R8Factors N) :=
  (W X (r8Number v):ℂ) * r8Dirichlet a v

theorem r9_test_norm (ha : R8Absolute N a) (hW : R8Window T W) (hT : 1 ≤ T)
    {σ : ℝ} (hs : T < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 0 < X →
      Summable (fun v : R8Factors N => ‖r9Test a W X v‖) ∧
      ∑' v : R8Factors N, ‖r9Test a W X v‖ ≤ C*(X:ℝ)^σ := by
  let g (v : R8Factors N) := ‖r8Dirichlet a v‖ / (r8Number v:ℝ)^σ
  have hg : Summable g := ha.global (lt_of_le_of_lt hT hs)
  obtain ⟨A,hA,hw⟩ := hW σ hs
  have hp : 0 ≤ ∑' v, g v := tsum_nonneg fun _ => by dsimp [g]; positivity
  refine ⟨A*(∑' v, g v),by positivity,?_⟩
  intro X hX
  have hb (v : R8Factors N) : ‖r9Test a W X v‖ ≤ (A*(X:ℝ)^σ)*g v := by
    rw [r9Test,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (hw X _ hX (r8_number_pos v)) (norm_nonneg _)).trans_eq ?_
    rw [Real.div_rpow (by positivity) (by positivity)]
    unfold g
    ring
  have h' := hg.mul_left (A*(X:ℝ)^σ)
  have hh := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb h'
  refine ⟨hh,(hh.tsum_le_tsum hb h').trans_eq ?_⟩
  rw [tsum_mul_left,mul_right_comm]

theorem r9_amplifier_eq {j X d : ℕ}
    (hf : Summable (fun v : R8Factors N => ‖r9Test a W X v‖)) :
    r8Amplifier N a W j X d =
      ∑ q ∈ r8Primes j, r9Cong (r9Test a W X) (r8Number (N := N)) d q := by
  let g (q : ℕ) (v : R8Factors N) :=
    if (r8Number v)^4 ≡ d^4 [MOD q] then r9Test a W X v else 0
  have hg (q : ℕ) (_ : q ∈ r8Primes j) : Summable (g q) := by
    apply Summable.of_norm_bounded hf
    intro v
    unfold g
    split <;> simp
  unfold r8Amplifier r9Cong
  rw [← Summable.tsum_finsetSum hg]
  apply tsum_congr
  intro v
  unfold g
  rw [← sum_filter,sum_const,nsmul_eq_mul,r8AmpRow,r8Hits,r9Test,mul_assoc]

theorem r9_prime_card (j : ℕ) : (r8Primes j).card ≤ 2^j := by
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Ico,pow_succ]
  omega

theorem r9_phi {j q : ℕ} (hq : q ∈ r8Primes j) :
    (2:ℝ)^j / 2 ≤ (q.totient:ℝ) := by
  obtain ⟨hu,hp⟩ := mem_filter.mp hq
  rw [Nat.totient_prime hp,div_le_iff₀ (by norm_num)]
  exact_mod_cast (show 2^j ≤ (q-1)*2 by have := (mem_Ico.mp hu).1; have := hp.two_le; omega)

theorem r9_block_bound {j X d : ℕ}
    (hf : Summable (fun v : R8Factors N => ‖r9Test a W X v‖))
    (hd : ∀ q ∈ r8Primes j, d.Coprime q)
    {U : ℝ} (hU : 0 ≤ U)
    (ht : ∀ q ∈ r8Primes j, ∀ χ : DirichletCharacter ℂ q, χ^4 ≠ 1 →
      ‖r9Twist (r9Test a W X) (r8Number (N := N)) (χ^4)‖ ≤ U) :
    ‖r8Amplifier N a W j X d‖ ≤ (2:ℝ)^j * U + 8*(∑' v : R8Factors N, ‖r9Test a W X v‖) := by
  let S := ∑' v : R8Factors N, ‖r9Test a W X v‖
  have hS : 0 ≤ S := tsum_nonneg fun _ => norm_nonneg _
  rw [r9_amplifier_eq hf]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ r8Primes j, (U + 4*S / ((2:ℝ)^j/2)) := by
      apply sum_le_sum
      intro q hq
      letI : Fact q.Prime := ⟨(mem_filter.mp hq).2⟩
      refine (r9_cong_bound (hd q hq) hf _ hU (ht q hq)).trans ?_
      exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity) (r9_phi hq))
    _ ≤ (2:ℝ)^j * (U + 4*S / ((2:ℝ)^j/2)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast r9_prime_card j) (by positivity)
    _ = _ := by
      change _ = _ + 8*S
      field_simp
      ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9LocalMean

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {N : ℕ} {a : ℕ → R8Pair → ℂ} {W : ℕ → ℕ → ℝ} {T : ℝ}

def R9TwistEstimate (N : ℕ) (a : ℕ → R8Pair → ℂ) (W : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∀ q ∈ r8Primes j,
    ∀ χ : DirichletCharacter ℂ q, χ^4 ≠ 1 →
      ‖r9Twist (r9Test a W (r9Height j)) (r8Number (N := N)) (χ^4)‖ ≤ C * (q:ℝ)^(15/2+ε:ℝ)

theorem r9_height_scale (j : ℕ) {η T : ℝ} (hη : 0 < η) (hT : 1 ≤ T) :
    (2:ℝ)^j * ((2:ℝ)^j)^(15/2+η) ≤ (r9Height j:ℝ)^(T+η) := by
  have hp : (0:ℝ) < 2 := by norm_num
  rw [mul_comm,← Real.rpow_add_one (by positivity),r9Height,Nat.cast_pow,Nat.cast_ofNat,
    ← Real.rpow_natCast_mul hp.le,← Real.rpow_natCast_mul hp.le]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h₁ : (17:ℝ)*j ≤ 2*(r9Index j:ℝ) := by
    exact_mod_cast (show 17*j ≤ 2*(r9Index j) by unfold r9Index; omega)
  have h₂ : (j:ℝ) ≤ r9Index j := by
    exact_mod_cast (show j ≤ r9Index j by unfold r9Index; omega)
  nlinarith only [h₁,mul_le_mul_of_nonneg_right h₂ hη.le,
    mul_le_mul_of_nonneg_left hT (show 0 ≤ (r9Index j:ℝ) by positivity)]

theorem r9_height_coprime {j q : ℕ} (hj : 2 ≤ j) (hq : q ∈ r8Primes j) :
    (r9Height j).Coprime q := by
  have hp := (mem_filter.mp hq).2
  have hh : 2 < q := by
    have he := Nat.pow_lt_pow_of_lt (by decide : 1 < (2:ℕ)) (show 1 < j by omega)
    rw [pow_one] at he
    exact he.trans_le (mem_Ico.mp (mem_filter.mp hq).1).1
  have hc : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => hh.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h))
  exact hc.pow_left _

theorem r9_mean_of_twist (ha : R8Absolute N a) (hW : R8Window T W) (hT : 1 ≤ T)
    (ht : R9TwistEstimate N a W) {d : ℕ → ℕ}
    (hd : ∀ j, 2 ≤ j → ∀ q ∈ r8Primes j, (d (r9Height j)).Coprime q) :
    R9Mean N a W T d := by
  intro η hη
  obtain ⟨C,hC,ht'⟩ := ht η hη
  obtain ⟨A,hA,hw⟩ := r9_test_norm ha hW hT (show T < T+η by linarith)
  let B := C * (2:ℝ)^(15/2+η)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B+8*A,by positivity,?_⟩
  filter_upwards [ht',eventually_ge_atTop 2] with j hj hj'
  obtain ⟨hs,hn⟩ := hw _ (r9_height_pos j)
  let U := B * ((2:ℝ)^j)^(15/2+η)
  have hu (q : ℕ) (hq : q ∈ r8Primes j) (χ : DirichletCharacter ℂ q) (hχ : χ^4 ≠ 1) :
      ‖r9Twist (r9Test a W (r9Height j)) (r8Number (N := N)) (χ^4)‖ ≤ U := by
    have hp : (q:ℝ) ≤ 2 * (2:ℝ)^j := by
      rw [mul_comm,← pow_succ]
      exact_mod_cast (mem_Ico.mp (mem_filter.mp hq).1).2.le
    refine (hj q hq χ hχ).trans ?_
    unfold U B
    rw [mul_assoc,← Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hp (by positivity)) hC
  refine (r9_block_bound hs (hd j hj') (show 0 ≤ U by unfold U; positivity) hu).trans ?_
  unfold U
  rw [add_mul,mul_left_comm,mul_assoc 8]
  exact add_le_add (mul_le_mul_of_nonneg_left (r9_height_scale j hη hT) hB)
    (mul_le_mul_of_nonneg_left hn (by norm_num))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9LocalLine

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open MeasureTheory

def r9Line (σ t : ℝ) := (σ:ℂ)+(t:ℂ)*Complex.I
def r9Exp (x : ℕ) (s : ℂ) := Complex.exp ((Real.log x:ℂ)*s)

@[simp] theorem r9_line_re (σ t : ℝ) : (r9Line σ t).re = σ := by simp [r9Line]
@[simp] theorem r9_line_im (σ t : ℝ) : (r9Line σ t).im = t := by simp [r9Line]

theorem r9_exp_norm {x : ℕ} (hx : 0 < x) (s : ℂ) : ‖r9Exp x s‖ = (x:ℝ)^s.re := by
  rw [r9Exp,Complex.norm_exp,Real.rpow_def_of_pos (by positivity)]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

structure R9Mellin (W : ℕ → ℕ → ℝ) (K : ℝ → ℂ) : Prop where
  int : Integrable K
  inversion : ∀ X n : ℕ, 0 < X → 0 < n →
    (W X n:ℂ) = ∫ t : ℝ, K t * r9Exp X (r9Line 5 t) * r9Exp n (-r9Line 5 t)

variable {N q X : ℕ} {a : ℕ → R8Pair → ℂ} {W : ℕ → ℕ → ℝ} {K : ℝ → ℂ}

def r9LTerm (a : ℕ → R8Pair → ℂ) (χ : DirichletCharacter ℂ q) (s : ℂ) (v : R8Factors N) :=
  χ (r8Number v) * r8Dirichlet a v * r9Exp (r8Number v) (-s)

def r9L (N : ℕ) (a : ℕ → R8Pair → ℂ) (χ : DirichletCharacter ℂ q) (s : ℂ) :=
  ∑' v : R8Factors N, r9LTerm a χ s v

def r9Abs (N : ℕ) (a : ℕ → R8Pair → ℂ) (σ : ℝ) :=
  ∑' v : R8Factors N, ‖r8Dirichlet a v‖ / (r8Number v:ℝ)^σ

theorem r9_abs_pos (N : ℕ) (a : ℕ → R8Pair → ℂ) (σ : ℝ) : 0 ≤ r9Abs N a σ :=
  tsum_nonneg (fun _ => by positivity)

theorem r9_term_norm (a : ℕ → R8Pair → ℂ) (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) (v : R8Factors N) :
    ‖r9LTerm a χ (r9Line σ t) v‖ ≤ ‖r8Dirichlet a v‖ / (r8Number v:ℝ)^σ := by
  rw [r9LTerm,norm_mul,norm_mul,r9_exp_norm (r8_number_pos _),Complex.neg_re,r9_line_re,
    Real.rpow_neg (by positivity),div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))
    (by positivity)

theorem r9_l_bound (ha : R8Absolute N a) (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) : ‖r9L N a χ (r9Line σ t)‖ ≤ r9Abs N a σ := by
  have h := ha.global hσ
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (r9_term_norm a χ σ t) h
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (r9_term_norm a χ σ t) h)

theorem r9_mellin_twist (hK : R9Mellin W K) (ha : R8Absolute N a)
    (χ : DirichletCharacter ℂ q) (hX : 0 < X) :
    r9Twist (r9Test a W X) (r8Number (N := N)) χ =
      ∫ t : ℝ, K t * r9L N a χ (r9Line 5 t) * r9Exp X (r9Line 5 t) := by
  let F (v : R8Factors N) (t : ℝ) :=
    K t * r9LTerm a χ (r9Line 5 t) v * r9Exp X (r9Line 5 t)
  let B (v : R8Factors N) := ‖r8Dirichlet a v‖ / (r8Number v:ℝ)^(5:ℝ)
  have hs : Summable B := ha.global (by norm_num : (1:ℝ) < 5)
  have hm (v : R8Factors N) (t : ℝ) :
      ‖F v t‖ ≤ ‖K t‖ * B v * (X:ℝ)^(5:ℝ) := by
    unfold F
    rw [norm_mul,norm_mul,r9_exp_norm hX,r9_line_re]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (r9_term_norm a χ 5 t v) (norm_nonneg _)) (by positivity)
  have hi (v : R8Factors N) : Integrable (F v) := by
    apply ((hK.int.norm.mul_const (B v)).mul_const ((X:ℝ)^(5:ℝ))).mono' _
      (ae_of_all _ (hm v))
    have hf : Continuous (fun t : ℝ => r9LTerm a χ (r9Line 5 t) v) := by
      unfold r9LTerm r9Exp r9Line; fun_prop
    have hx : Continuous (fun t : ℝ => r9Exp X (r9Line 5 t)) := by unfold r9Exp r9Line; fun_prop
    exact (hK.int.aestronglyMeasurable.mul hf.aestronglyMeasurable).mul hx.aestronglyMeasurable
  have hu : Summable (fun v => ∫ t : ℝ, ‖F v t‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      ((hs.mul_left (∫ t : ℝ, ‖K t‖)).mul_right ((X:ℝ)^(5:ℝ)))
    intro v
    refine (integral_mono (hi v).norm
      ((hK.int.norm.mul_const (B v)).mul_const ((X:ℝ)^(5:ℝ))) (hm v)).trans_eq ?_
    rw [integral_mul_const,integral_mul_const]
  calc
    _ = ∑' v, ∫ t : ℝ, F v t := by
      apply tsum_congr
      intro v
      rw [r9Test,hK.inversion X _ hX (r8_number_pos _),← integral_mul_const,← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun t => by dsimp [F,r9LTerm]; ring)
    _ = _ := by
      rw [integral_tsum_of_summable_integral_norm hi hu]
      apply integral_congr_ae
      exact ae_of_all _ (fun t => by simp only [F,r9L,tsum_mul_right,tsum_mul_left])

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9LocalShift

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open MeasureTheory
open scoped Topology
open BilateralLocal.Petersson.Window

structure R9Regular (δ : ℝ) (Φ : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ Φ {z : ℂ | z.re ∈ Set.Icc (-δ) 5}
  decay : ∃ g : ℝ → ℝ, Integrable g ∧ Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) ∧
    ∀ t σ : ℝ, σ ∈ Set.Icc (-δ) 5 → ‖Φ (r9Line σ t)‖ ≤ g t

def r9Rot (z : ℂ) := 5+z*Complex.I

theorem r9_rot_line (x y : ℝ) : r9Rot (r9Line x y) = r9Line (5-y) x := by
  simp only [r9Rot,r9Line,Complex.ofReal_sub,Complex.ofReal_ofNat,add_mul,mul_assoc,Complex.I_mul_I]
  ring

theorem R9Regular.shift {δ : ℝ} {Φ : ℂ → ℂ} (h : R9Regular δ Φ)
    (hδ : 0 < δ) {X : ℕ} (hX : 0 < X) :
    (∫ t : ℝ, Φ (r9Line 5 t) * r9Exp X (r9Line 5 t)) =
      ∫ t : ℝ, Φ (r9Line (-δ) t) * r9Exp X (r9Line (-δ) t) := by
  let F (z : ℂ) := Φ (r9Rot z) * r9Exp X (r9Rot z)
  let A := 5+δ
  have hA : 0 ≤ A := by unfold A; linarith
  have hrot : Differentiable ℂ r9Rot := by unfold r9Rot; fun_prop
  have hd : DifferentiableOn ℂ F {z : ℂ | z.im ∈ Set.Icc 0 A} := by
    apply DifferentiableOn.mul
    · apply h.hol.comp hrot.differentiableOn
      intro z hz
      obtain ⟨h₁,h₂⟩ := (show 0 ≤ z.im ∧ z.im ≤ 5+δ from hz)
      show (r9Rot z).re ∈ Set.Icc (-δ) 5
      simp [r9Rot]
      constructor <;> linarith
    · unfold r9Exp r9Rot
      fun_prop
  obtain ⟨g,hg,ht,hb,hbnd⟩ := h.decay
  have hb' (x y : ℝ) (hy : y ∈ Set.Icc 0 A) :
      ‖F (r9Line x y)‖ ≤ g x * (X:ℝ)^(5:ℝ) := by
    have hy' : 5-y ∈ Set.Icc (-δ) 5 := by
      unfold A at hy
      constructor <;> linarith [hy.1,hy.2]
    unfold F
    rw [r9_rot_line,norm_mul,r9_exp_norm hX,r9_line_re]
    exact mul_le_mul (hbnd x _ hy')
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hy'.2) (by positivity)
      ((norm_nonneg _).trans (hbnd x _ hy'))
  have hi (y : ℝ) (hy : y ∈ Set.Icc 0 A) : Integrable (fun t : ℝ => F (r9Line t y)) := by
    have hc : Continuous (fun t : ℝ => F (r9Line t y)) :=
      hd.continuousOn.comp_continuous (f := fun t : ℝ => r9Line t y)
        (by unfold r9Line; fun_prop) (fun t => by show (r9Line t y).im ∈ Set.Icc 0 A; simpa)
    exact (hg.mul_const _).mono' hc.aestronglyMeasurable (ae_of_all _ (fun t => hb' t y hy))
  have hz : Integrable (fun t : ℝ => F t) := by simpa [r9Line] using hi 0 ⟨le_rfl,hA⟩
  have he := integral_horizontal_strip_eq F hA hd hz (hi A ⟨hA,le_rfl⟩)
    (fun t => g t*(X:ℝ)^(5:ℝ)) hb' (by simpa using ht.mul_const ((X:ℝ)^(5:ℝ)))
    (by simpa using hb.mul_const ((X:ℝ)^(5:ℝ)))
  have h₀ (t : ℝ) : r9Rot t = r9Line 5 t := by simp [r9Rot,r9Line]
  have h₁ (t : ℝ) : r9Rot ((t:ℂ)+(A:ℂ)*Complex.I) = r9Line (-δ) t := by
    change r9Rot (r9Line t A) = _
    rw [r9_rot_line,show 5-A = -δ by unfold A; ring]
  simpa only [F,h₀,h₁] using he

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9LocalEquation

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open MeasureTheory

variable {q N : ℕ} {a : ℕ → R8Pair → ℂ} {W : ℕ → ℕ → ℝ} {K : ℝ → ℂ}

 
 
def R9Functional (N : ℕ) (a : ℕ → R8Pair → ℂ) (K : ℝ → ℂ)
    (χ : DirichletCharacter ℂ q) (δ C : ℝ) : Prop :=
  ∃ (Φ : ℂ → ℂ) (B : ℝ → ℂ), R9Regular δ Φ ∧ Integrable B ∧
    (∫ t : ℝ, ‖B t‖) ≤ C*(q:ℝ)^(15*(1/2+δ)) ∧
    (∀ t : ℝ, Φ (r9Line 5 t) = K t * r9L N a χ (r9Line 5 t)) ∧
    (∀ t : ℝ, Φ (r9Line (-δ) t) = B t * conj (r9L N a χ (r9Line (1+δ) t)))

 

 
def R9Equations (N : ℕ) (a : ℕ → R8Pair → ℂ) (K : ℝ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ C : ℝ, 0 < δ ∧ δ ≤ ε ∧ 0 ≤ C ∧
    ∀ᶠ q : ℕ in atTop, q.Prime → ∀ χ : DirichletCharacter ℂ q, χ^4 ≠ 1 →
      R9Functional N a K (χ^4) δ C

theorem R9Functional.bound {χ : DirichletCharacter ℂ q} {δ C : ℝ} (hδ : 0 < δ)
    (h : R9Functional N a K χ δ C) (ha : R8Absolute N a) (hK : R9Mellin W K)
    {X : ℕ} (hX : 0 < X) :
    ‖r9Twist (r9Test a W X) (r8Number (N := N)) χ‖ ≤
      C * r9Abs N a (1+δ) * (q:ℝ)^(15*(1/2+δ)) := by
  obtain ⟨Φ,B,hΦ,hB,hC,hr,hl⟩ := h
  rw [r9_mellin_twist hK ha χ hX]
  simp_rw [← hr]
  rw [hΦ.shift hδ hX]
  simp_rw [hl]
  calc
    _ ≤ ∫ t : ℝ, ‖B t‖ * r9Abs N a (1+δ) := by
      apply norm_integral_le_of_norm_le (hB.norm.mul_const _)
      apply ae_of_all
      intro t
      rw [norm_mul,norm_mul,Complex.norm_conj,r9_exp_norm hX,r9_line_re]
      apply (mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hX) (by linarith : -δ ≤ 0))).trans
      exact mul_le_mul_of_nonneg_left (r9_l_bound ha χ (by linarith) t) (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_mul_const,mul_right_comm C]
      exact mul_le_mul_of_nonneg_right hC (r9_abs_pos _ _ _)

theorem R9Equations.twists (h : R9Equations N a K) (ha : R8Absolute N a)
    (hK : R9Mellin W K) : R9TwistEstimate N a W := by
  intro ε hε
  obtain ⟨δ,C,hδ,hδε,hC,hq⟩ := h (ε/15) (by positivity)
  let A := C * r9Abs N a (1+δ)
  have hA : 0 ≤ A := mul_nonneg hC (r9_abs_pos _ _ _)
  obtain ⟨m,hm⟩ := eventually_atTop.mp hq
  refine ⟨A,hA,?_⟩
  filter_upwards [eventually_ge_atTop m] with j hj
  intro q hq χ hχ
  obtain ⟨h₀,hp⟩ := mem_filter.mp hq
  have hmq : m ≤ q := hj.trans ((Nat.lt_two_pow_self (n := j)).le.trans (mem_Ico.mp h₀).1)
  refine ((hm q hmq hp χ hχ).bound hδ ha hK (r9_height_pos j)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.pos) (by linarith)) hA

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9LocalDensity

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open MeasureTheory
open scoped FourierTransform SchwartzMap

def r9Phase (y t : ℝ) := Complex.exp (((y*t:ℝ):ℂ)*Complex.I)

theorem r9_phase_norm (y t : ℝ) : ‖r9Phase y t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

structure R9Density (g K : ℝ → ℂ) : Prop where
  int : Integrable K
  inv : ∀ y : ℝ, g y = ∫ t : ℝ, K t * r9Phase y t

def r9Dilate (b : ℝ) (K : ℝ → ℂ) (t : ℝ) := (b:ℂ) * K (b*t)

theorem r9_dilate_integrable {K : ℝ → ℂ} (hK : Integrable K) {b : ℝ} (hb : 0 < b) :
    Integrable (r9Dilate b K) := (hK.comp_mul_left' hb.ne').const_mul _

theorem r9_dilate_integral (K : ℝ → ℂ) {b : ℝ} (hb : 0 < b) (y : ℝ) :
    (∫ t : ℝ, r9Dilate b K t * r9Phase y t) =
      ∫ t : ℝ, K t * r9Phase (y/b) t := by
  calc
    _ = (b:ℂ) * ∫ t : ℝ, (fun t => K t * r9Phase (y/b) t) (b*t) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun t => by
        simp only [r9Dilate,r9Phase,mul_assoc,div_mul_eq_mul_div]
        congr 4
        field_simp)
    _ = _ := by
      rw [Measure.integral_comp_mul_left (fun t => K t * r9Phase (y/b) t) b,abs_of_pos (inv_pos.mpr hb),Complex.real_smul,
        Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hb.ne'),one_mul]

def r9DensityKernel (g : ℝ → ℂ) := r9Dilate (1/(2*Real.pi)) (𝓕 g)

theorem r9_density_fourier {g : ℝ → ℂ} (hc : Continuous g)
    (hi : Integrable g) (hf : Integrable (𝓕 g)) : R9Density g (r9DensityKernel g) := by
  refine ⟨r9_dilate_integrable hf (by positivity),?_⟩
  intro y
  rw [r9DensityKernel,r9_dilate_integral _ (by positivity)]
  have he := (hi.fourierInv_fourier_eq hf (hc.continuousAt (x := y))).symm
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at he
  refine he.trans (integral_congr_ae (ae_of_all _ ?_))
  intro t
  dsimp only
  rw [smul_eq_mul,mul_comm]
  unfold r9Phase
  rw [show -2*Real.pi*t*(-y) = (y/(1/(2*Real.pi)))*t by rw [one_div,div_inv_eq_mul]; ring]

theorem R9Density.mellin {g K : ℝ → ℂ} {W : ℕ → ℕ → ℝ} (h : R9Density g K)
    (hW : ∀ X n : ℕ, 0 < X → 0 < n →
      (W X n:ℂ) = g (Real.log ((X:ℝ)/n)) * (Real.exp (5*Real.log ((X:ℝ)/n)):ℂ)) :
    R9Mellin W K := by
  refine ⟨h.int,?_⟩
  intro X n hX hn
  rw [hW X n hX hn,h.inv,← integral_mul_const]
  apply integral_congr_ae
  refine ae_of_all _ (fun t => ?_)
  simp only [r9Phase,r9Line,r9Exp,Complex.ofReal_exp,Real.log_div (by positivity : (X:ℝ) ≠ 0)
    (by positivity : (n:ℝ) ≠ 0),mul_assoc,← Complex.exp_add]
  congr 2
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_ofNat]
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9LocalGammaFourier

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open MeasureTheory
open scoped FourierTransform

theorem r9_fourier_l1 {f : ℝ → ℂ} (hi : Integrable f) (hd : Differentiable ℝ f)
    (hi₁ : Integrable (deriv f)) (hd₁ : Differentiable ℝ (deriv f))
    (hi₂ : Integrable (deriv (deriv f))) : Integrable (𝓕 f) := by
  let C (g : ℝ → ℂ) := ∫ x, ‖g x‖
  have hb (g : ℝ → ℂ) (t : ℝ) : ‖𝓕 g t‖ ≤ C g :=
    VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ ℝ) g t
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hi
  apply (integrable_inv_one_add_sq.const_mul (C f + C (deriv (deriv f)))).mono'
    hc.aestronglyMeasurable
  apply ae_of_all
  intro t
  have h₂ := hb (deriv (deriv f)) t
  rw [Real.fourier_deriv hi₁ hd₁ hi₂,Real.fourier_deriv hi hd hi₁] at h₂
  simp only [smul_eq_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Complex.norm_I,mul_one,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos] at h₂
  have ht : |t| ≤ 2*Real.pi*|t| :=
    le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
  have hh : t^2*‖𝓕 f t‖ ≤ C (deriv (deriv f)) := by
    rw [← sq_abs t]
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) ht 2) (norm_nonneg _)) ?_
    rw [sq,mul_assoc]
    exact h₂
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < 1+t^2)]
  linarith only [hb f t,hh]

def r9Gamma (a x : ℝ) : ℂ := (Real.exp (r8GammaLog a x):ℂ)

theorem r9_gamma_int {a : ℝ} (ha : a < 0) : Integrable (r9Gamma a) := by
  have hδ : 0 < -a := neg_pos.mpr ha
  have hi := r8_decay_integrable.comp_mul_left' hδ.ne'
  have hc : Continuous (r9Gamma a) := by unfold r9Gamma r8GammaLog; fun_prop
  apply (hi.const_mul (Real.exp ((0 + -a - a)^2))).mono' hc.aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [r9Gamma,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    abs_mul,abs_of_pos hδ,← Real.exp_add,Real.exp_le_exp]
  simpa [sub_eq_add_neg] using r8_gamma_fine (show a + -a ≤ 0 by simp) x

theorem r9_gamma_deriv (a x : ℝ) :
    HasDerivAt (r9Gamma a)
      ((a:ℂ)*r9Gamma a x + (Real.pi:ℂ)*r9Gamma (a-1) x) x := by
  have h := ((hasDerivAt_id' x).const_mul a).sub
    ((hasDerivAt_id' x).neg.exp.const_mul Real.pi)
  have hh := h.exp.ofReal_comp
  have he : r8GammaLog (a-1) x = r8GammaLog a x + -x := by unfold r8GammaLog; ring
  change HasDerivAt (r9Gamma a) _ _ at hh
  refine hh.congr_deriv ?_
  rw [r9Gamma,r9Gamma,he,Real.exp_add]
  unfold r8GammaLog
  dsimp only [Pi.sub_apply,Pi.neg_apply]
  push_cast
  ring

theorem r9_gamma_smooth (a : ℝ) : Differentiable ℝ (r9Gamma a) :=
  fun x => (r9_gamma_deriv a x).differentiableAt

theorem r9_gamma_formula (a : ℝ) :
    deriv (r9Gamma a) = fun x => (a:ℂ)*r9Gamma a x + (Real.pi:ℂ)*r9Gamma (a-1) x :=
  funext fun x => (r9_gamma_deriv a x).deriv

theorem r9_gamma_d_int {a : ℝ} (ha : a < 0) : Integrable (deriv (r9Gamma a)) := by
  rw [r9_gamma_formula]
  exact ((r9_gamma_int ha).const_mul _).add
    ((r9_gamma_int (by linarith : a-1 < 0)).const_mul _)

theorem r9_gamma_density {a : ℝ} (ha : a < 0) :
    R9Density (r9Gamma a) (r9DensityKernel (r9Gamma a)) := by
  apply r9_density_fourier (r9_gamma_smooth a).continuous (r9_gamma_int ha)
  apply r9_fourier_l1 (r9_gamma_int ha) (r9_gamma_smooth a) (r9_gamma_d_int ha)
  · rw [r9_gamma_formula]
    exact ((r9_gamma_smooth a).const_mul _).add ((r9_gamma_smooth (a-1)).const_mul _)
  · have he : deriv (deriv (r9Gamma a)) = fun x =>
        (a:ℂ)*deriv (r9Gamma a) x + (Real.pi:ℂ)*deriv (r9Gamma (a-1)) x := by
      funext x
      conv_lhs => rw [r9_gamma_formula]
      exact ((((r9_gamma_smooth a x).hasDerivAt.const_mul (a:ℂ))).add
        ((r9_gamma_smooth (a-1) x).hasDerivAt.const_mul (Real.pi:ℂ))).deriv
    rw [he]
    exact ((r9_gamma_d_int ha).const_mul _).add
      ((r9_gamma_d_int (by linarith : a-1 < 0)).const_mul _)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9LocalConvolution

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open MeasureTheory

variable {ι : Type} [Fintype ι]

def r9Conv (P : (ι → ℝ) → ℂ) (g : ℝ → ℂ) (y : ℝ) :=
  ∫ z : ι → ℝ, P z * g (y-∑ i, z i)

def r9ConvKernel (P : (ι → ℝ) → ℂ) (K : ℝ → ℂ) (t : ℝ) :=
  ∫ z : ι → ℝ, P z * K t * r9Phase (-(∑ i, z i)) t

theorem r9_phase_add (x y t : ℝ) :
    r9Phase x t * r9Phase y t = r9Phase (x+y) t := by
  rw [r9Phase,r9Phase,r9Phase,← Complex.exp_add,add_mul,Complex.ofReal_add,add_mul]

theorem R9Density.conv {g K : ℝ → ℂ} (h : R9Density g K)
    {P : (ι → ℝ) → ℂ} (hp : Integrable P) :
    R9Density (r9Conv P g) (r9ConvKernel P K) := by
  let H (z : ι → ℝ) (t : ℝ) := P z * K t * r9Phase (-(∑ i, z i)) t
  have hi : Integrable (Function.uncurry H) (volume.prod volume) := by
    have hc : Continuous (fun p : (ι → ℝ) × ℝ => r9Phase (-(∑ i, p.1 i)) p.2) := by
      unfold r9Phase; fun_prop
    exact (hp.mul_prod h.int).mul_bdd hc.aestronglyMeasurable
      (ae_of_all _ fun _ => (r9_phase_norm _ _).le)
  refine ⟨hi.integral_prod_right,?_⟩
  intro y
  have hc : Continuous (fun p : (ι → ℝ) × ℝ => r9Phase y p.2) := by
    unfold r9Phase; fun_prop
  have hu : Integrable (Function.uncurry (fun z t => H z t * r9Phase y t)) (volume.prod volume) :=
    hi.mul_bdd hc.aestronglyMeasurable (ae_of_all _ fun _ => (r9_phase_norm _ _).le)
  change _ = ∫ t, (∫ z, H z t) * r9Phase y t
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap hu]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  rw [h.inv,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  dsimp only [H]
  rw [mul_assoc (P z * K t),r9_phase_add,neg_add_eq_sub,mul_assoc]

def r9GammaTail (b : ι → ℝ) (z : ι → ℝ) :=
  ∏ i, r9Gamma (b i-5/2) (z i)

theorem r9_tail_integrable {b : ι → ℝ} (h : ∀ i, b i < 5/2) :
    Integrable (r9GammaTail b) :=
  Integrable.fintype_prod (f := fun i => r9Gamma (b i-5/2)) (μ := fun _ => volume)
    (fun i => r9_gamma_int (sub_neg.mpr (h i)))

theorem r9_arch_conv (a : ℝ) (b : ι → ℝ) (y : ℝ) :
    (r8Mellin a b (2*y):ℂ) =
      (r9Conv (r9GammaTail b) (r9Gamma (a-5/2)) (2*y) / 2) * (Real.exp (5*y):ℂ) := by
  rw [r8Mellin,Complex.ofReal_div,Complex.ofReal_ofNat,← integral_complex_ofReal,
    r9Conv,div_mul_eq_mul_div,← integral_mul_const]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only [r8Integrand,r9GammaTail,r9Gamma]
  rw [← Complex.ofReal_prod,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Real.exp_sum,← Real.exp_add,← Real.exp_add]
  have he (i : ι) : r8GammaLog (b i-5/2) (z i) =
      r8GammaLog (b i) (z i) - 5/2*z i := by unfold r8GammaLog; ring
  simp_rw [he]
  rw [sum_sub_distrib,← Finset.mul_sum]
  congr 2
  unfold r8GammaLog
  ring

def r9ArchKernel (a : ℝ) (b : ι → ℝ) (t : ℝ) :=
  r9Dilate (1/2) (r9ConvKernel (r9GammaTail b) (r9DensityKernel (r9Gamma (a-5/2)))) t / 2

theorem r9_arch_density {a : ℝ} {b : ι → ℝ} (ha : a < 5/2) (hb : ∀ i, b i < 5/2) :
    R9Density (fun y => r9Conv (r9GammaTail b) (r9Gamma (a-5/2)) (2*y) / 2)
      (r9ArchKernel a b) := by
  have h := (r9_gamma_density (sub_neg.mpr ha)).conv (r9_tail_integrable hb)
  refine ⟨(r9_dilate_integrable h.int (by norm_num : (0:ℝ) < 1/2)).div_const _,?_⟩
  intro y
  simp only [r9ArchKernel,div_mul_eq_mul_div]
  rw [integral_div,r9_dilate_integral _ (by norm_num),← h.inv,show y/(1/2) = 2*y by ring]

theorem r9_arch_mellin {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1/2) (w : Finset (Fin 5)) :
    R9Mellin (r8RealWindow u w) (r9ArchKernel (4*u) (r8ArchRoot u w)) := by
  have ha : 4*u < 5/2 := by linarith
  have hb (i : r8ArchTail w) : r8ArchRoot u w i < 5/2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hu) ha
  exact (r9_arch_density ha hb).mellin (fun X n _ _ => r9_arch_conv _ _ _)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9LocalFiniteWindow

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff

def r9FiniteLog (y : ℝ) :=
  (r5DispersionTest (Real.exp (-y)):ℂ) * (Real.exp (-(5*y)):ℂ)

theorem r9_finite_log_compact : HasCompactSupport r9FiniteLog := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2:ℝ)) (b := 2))
  intro y hy
  have hn : r5DispersionTest (Real.exp (-y)) ≠ 0 := by
    intro hz
    exact hy (by simp [r9FiniteLog,hz])
  obtain ⟨h₁,h₂⟩ := r5DispersionTest_support hn
  have he : Real.exp y ≤ 2 := by
    rw [Real.exp_neg] at h₁
    have hi := (le_inv_comm₀ (show (0:ℝ) < 1/2 by norm_num) (Real.exp_pos y)).mp h₁
    norm_num at hi
    exact hi
  constructor <;> linarith [Real.add_one_le_exp y,Real.add_one_le_exp (-y)]

theorem r9_finite_log_smooth : ContDiff ℝ ∞ r9FiniteLog := by
  unfold r9FiniteLog
  exact (Complex.ofRealCLM.contDiff.comp
    (r5DispersionTest_contDiff.comp (f := fun y : ℝ => Real.exp (-y)) (by fun_prop))).mul
      (Complex.ofRealCLM.contDiff.comp (f := fun y : ℝ => Real.exp (-(5*y))) (by fun_prop))

def r9FiniteKernel := r9DensityKernel r9FiniteLog

theorem r9_finite_mellin : R9Mellin r5Weight r9FiniteKernel := by
  let g : 𝓢(ℝ,ℂ) := r9_finite_log_compact.toSchwartzMap r9_finite_log_smooth
  have hf : Integrable (𝓕 r9FiniteLog) := by
    change Integrable (𝓕 (g : ℝ → ℂ))
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 g).integrable
  apply (r9_density_fourier r9_finite_log_smooth.continuous g.integrable hf).mellin
  intro X n hX hn
  rw [r9FiniteLog,Real.exp_neg,Real.exp_log (by positivity),inv_div,mul_assoc,
    ← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one,mul_one]
  rfl

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9Local

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped UpperHalfPlane
open BilateralLocal BilateralLocal.Petersson

theorem R7Satake.weak {t : ℝ} (h : R7Satake t) : R9Satake t := by
  obtain ⟨α,β,hp,ht,hα,hβ⟩ := h
  have hh : (2:ℝ)^(7/64:ℝ) ≤ (2:ℝ)^(15/136:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  exact ⟨α,β,hp,ht,hα.trans hh,hβ.trans hh⟩

theorem r9_satake_of_power {α β : ℂ} {t : ℝ} (hp : α*β=1) (ht : α+β = (t:ℂ))
    {s : Finset (Fin 5)} (hi : r8Extreme α β ∈ s)
    (h : R8PowerEstimate (fun l => ‖r8Coeff (r8Second s (r8Fourth α β)) l‖)
      (15/34)) : R9Satake t := by
  refine ⟨α,β,hp,ht,?_⟩
  apply max_le_iff.mp
  rcases r8_fourth_cases hp (by rw [ht,Complex.conj_ofReal]) with ⟨ha,hb⟩|hx
  · rw [ha,hb,max_self]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  have hpow := h.root (x := ‖r8Fourth α β (r8Extreme α β)‖^2) zero_lt_one
    (fun l => by rw [one_mul]; exact r8_diagonal_power hx hi l)
  rw [r8_extreme_value, ← pow_mul] at hpow
  apply le_of_pow_le_pow_left₀ (show (4*2:ℕ) ≠ 0 by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num)]
  exact hpow.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
    push_cast
    norm_num))

def R9FiniteTransfer (N : ℕ) (t : ℝ) : Prop :=
  2 < |t| → ∃ (x : R8FourthSystem N t) (s : ℕ → Finset (Fin 5)),
    r8Extreme (x.α 2) (x.β 2) ∈ s 2 ∧
    (R8Absolute N (x.second s) → R8LogAbsolute N (x.second s) →
      R9Equations N (x.second s) r9FiniteKernel)

def R9ArchTransfer (N : ℕ) (t u : ℝ) : Prop :=
  0 < u → ∃ (x : R8FourthSystem N t) (s : ℕ → Finset (Fin 5)) (w : Finset (Fin 5)),
    0 ∈ w ∧ (R8Absolute N (x.second s) → R8LogAbsolute N (x.second s) →
      R9Equations N (x.second s) (r9ArchKernel (4*u) (r8ArchRoot u w)))

structure R9Transfer : Prop where
  hol : ∀ N k : ℕ, Odd N → 2 ≤ k → ∀ f : PeterssonCuspSpace N k, f ≠ 0 →
    ∀ t : ℝ, holEigen f t → R9FiniteTransfer N t
  maass : ∀ N : ℕ, Odd N → ∀ (f : ℍ → ℂ) (t u s : ℝ),
    R7Cusp N f t u s → R9FiniteTransfer N t ∧ R9ArchTransfer N t s

theorem R9FiniteTransfer.out {N : ℕ} {t : ℝ} (h : R9FiniteTransfer N t) (hN : Odd N) :
    R9Satake t := by
  rcases le_or_gt |t| 2 with ht|ht
  · exact (r8_satake_tempered ht).weak
  obtain ⟨x,s,hi,he⟩ := h ht
  have ha := x.absolute s
  have htw := (he ha (x.log_absolute s)).twists ha r9_finite_mellin
  have hmean := r9_mean_of_twist ha r8_finite_window le_rfl htw (d := id)
    (fun _ hj _ hq => r9_height_coprime hj hq)
  have hpow := r9_finite_mean hN hmean ha
  unfold R8FourthSystem.second at hpow
  exact r9_satake_of_power (α := x.α 2) (β := x.β 2) (s := s 2) (x.det (r8Two N hN)) x.trace hi hpow

theorem R9ArchTransfer.out {N : ℕ} {t u : ℝ} (h : R9ArchTransfer N t u) (hu : u < 1/2) :
    u ≤ 15/136 := by
  rcases le_or_gt u 0 with hv|hv
  · linarith
  obtain ⟨x,s,w,_,he⟩ := h hv
  have ha := x.absolute s
  have htw := (he ha (x.log_absolute s)).twists ha (r9_arch_mellin hv.le hu w)
  have hmean := r9_mean_of_twist ha (r8_real_window hv.le w) (le_max_left _ _) htw
    (d := fun _ => 1) (fun _ _ _ _ => Nat.coprime_one_left _)
  exact r9_arch_mean hv.le hmean ha

theorem r9_local_of_transfer (h : R9Transfer) : R9Local where
  hol N k hn hk f hf t he := (h.hol N k hn hk f hf t he).out hn
  maass N hn f t u s h' := by
    obtain ⟨h₁,h₂⟩ := h.maass N hn f t u s h'
    exact ⟨h₁.out hn,h₂.out h'.range.2⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9ZeroTrace

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R9MS
open scoped ContDiff
namespace R8Spectrum
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
  {r s : ℕ} {ε : ℤ} {B B' : Ω → ℕ → ℂ}

def waveSeries (p : R8Spectrum Ω) (B B' : Ω → ℕ → ℂ)
    (T : (ℝ → ℂ) → ℂ) (ε : ℤ) (m n : ℕ) : ℂ :=
  (∑' i : p.I, p.regularTerm B B' T ε m n (p.ord i)) +
  (∑ i : p.E, p.exceptionalTerm B B' T ε m n (p.exc i)) +
  (∫ i, p.regularTerm B B' T ε m n i ∂p.ν)

def R9WaveIdentity (p : R8Spectrum Ω) (B B' : Ω → ℕ → ℂ)
    (hs : 0 < s) (hrs : r.Coprime s) (ε : ℤ) : Prop :=
  ∀ (g : ℝ → ℂ) (a b : ℝ), ContDiff ℝ ∞ g → 0 < a → a ≤ b → (∀ x ∉ Icc a b, g x = 0) →
  ∀ m n : ℕ, 0 < m → 0 < n →
    p.waveSeries B B' (fun K => ∫ x in Icc a b, g x*K x) ε m n =
      r8MatrixSum r s ε (r9Profile g) m n -
        (if ε = 1 then 2*r9Correction hs hrs g a b m n -
          (r9Delta r m n / (Real.pi:ℂ))*r9J (fun x => g x * (x:ℂ)/2) a b 0 else 0)

theorem R9WaveIdentity.inversion [NeZero (r*s)] (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) (he : |ε| = 1) (j : p.Joint (r*s) ε B B')
    (hpet : ε = 1 → R9Petersson j.d (j.right he) hs hrs)
    (h : p.R9WaveIdentity B B' hs hrs ε) : Inversion (r:=r) (s:=s) j he := by
  intro Φ ht m n hm hn
  obtain ⟨g,a,b,hg,ha,hab,hg₀,heq⟩ := ht.inverse
  have hw := h g a b hg ha hab hg₀ m n hm hn
  rw [r9_geom_agree heq hr ε hm hn,r9_transform_agree heq]
  rw [← show r8Transform (r9Profile g) = _ from funext (r9_profile_transform ha hg₀)] at hw
  unfold series
  rw [add_assoc,add_assoc,← add_assoc (∑' i : p.I, _)]
  change _ = _ + p.waveSeries B B' (r8Transform (r9Profile g)) ε m n
  rw [hw]
  by_cases hp : ε = 1
  · rw [ite_eq_left hp,ite_eq_left hp]
    have hh := r9_hol_disk j.d (j.right he) hs hrs hr (hpet hp) hm hn ha hab hg.continuous hg₀
    unfold r9Profile
    rw [hh]
    ring
  · rw [if_neg hp,if_neg hp,sub_zero,zero_add]

end R8Spectrum

def R9Inputs (H : R9PairPredicate) : Prop :=
  ∀ r s : ℕ, Odd r → ∀ hs : Odd s, ∀ hrs : r.Coprime s,
    ∀ ε : ℤ, ∀ he : |ε| = 1, ∀ [NeZero (r*s)],
      ∃ D : R9System r s ε, let _ := D.mΩ; D.w.PairInput H ∧
        (ε = 1 → R8Spectrum.R9Petersson (D.e.joint he).d ((D.e.joint he).right he) hs.pos hrs) ∧
        D.p.R9WaveIdentity D.B D.B' hs.pos hrs ε

theorem R9Inputs.trace {H : R9PairPredicate} (h : R9Inputs H) : R9Trace H := by
  intro r s hr hs hrs ε he h0
  obtain ⟨D,hg,hp,hw⟩ := h r s hr hs hrs ε he
  let _ := D.mΩ
  exact ⟨D,hg,hw.inversion hr.pos hs.pos hrs he (D.e.joint he) hp⟩

theorem frozen_of_wave (hl : R9Local) (ht : R9Inputs FullPair) : Frozen :=
  frozen_of_weak_inversion hl (r9_trace_of_green (fun _ _ _ _ h => FullPair.greenPair h) ht.trace)

theorem frozen_of_equations (hl : R9Transfer) (ht : R9Inputs FullPair) : Frozen :=
  frozen_of_wave (r9_local_of_transfer hl) ht

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8Finite

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

theorem r8_matrix_finite {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (ε : ℤ) {Φ : ℝ → ℂ}
    (h : R8Test Φ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ M : ℕ, ∀ c > M, r8MatrixTerm r s c ε Φ m n = 0 := by
  obtain ⟨a,b,ha,_,hΦ⟩ := h.2
  let y := 4*Real.pi*Real.sqrt ((m:ℝ)*n)
  obtain ⟨M,hM⟩ := exists_nat_gt (y/(a*(s*Real.sqrt r)))
  refine ⟨M,?_⟩
  intro c hc
  have hc' : 0 < c := by omega
  have hy : y/((s*c:ℕ)*Real.sqrt r) < a := by
    rw [div_lt_iff₀ (by positivity)]
    have hl := (div_lt_iff₀ (by positivity : 0<a*(s*Real.sqrt r))).mp
      (hM.trans (by exact_mod_cast hc : (M:ℝ) < c))
    push_cast
    convert hl using 1
    ring
  have hz : Φ (y/((s*c:ℕ)*Real.sqrt r)) = 0 := by
    by_contra h0
    exact hy.not_ge (hΦ _ (by unfold y;positivity) h0).1
  unfold r8MatrixTerm
  split
  · dsimp only
    unfold y at hz
    rw [hz,zero_mul,zero_div]
  · rfl

theorem r8_matrix_cutoff {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (ε : ℤ) {Φ : ℝ → ℂ}
    (h : R8Test Φ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ M : ℕ, ∀ L ≥ M,
      r8MatrixSum r s ε Φ m n =
        ∑ c ∈ Finset.range (L+1), r8MatrixTerm r s c ε Φ m n := by
  obtain ⟨M,hM⟩ := r8_matrix_finite hr hs ε h hm hn
  refine ⟨M,fun L hL => tsum_eq_sum ?_⟩
  intro c hc
  rw [Finset.mem_range] at hc
  exact hM c (by omega)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9Height

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

  
theorem kloostermanSum_swap_args (q : ℕ) [NeZero q] (m n : ZMod q) :
    kloostermanSum q m n = kloostermanSum q n m := by
  let F (u : (ZMod q)ˣ) := ZMod.stdAddChar (m * (u : ZMod q) + n * (↑u⁻¹ : ZMod q))
  have hU : ∑ u : (ZMod q)ˣ, F u = ∑ u : (ZMod q)ˣ, F (u⁻¹) :=
    (Equiv.sum_comp (Equiv.inv ((ZMod q)ˣ)) F).symm
  calc
    _ = _ := hU
    _ = _ := by
      unfold kloostermanSum
      apply Finset.sum_congr rfl
      intro u _
      simp only [F, inv_inv, add_comm]

open Set
open scoped ContDiff
variable {r s m n : ℕ} (hs : 0 < s) (hrs : r.Coprime s)
    {a b : ℝ} {g : ℝ → ℂ}

def r9Main (ε : ℤ) (g : ℝ → ℂ) (m n : ℕ) (c : CrossCuspModulus r) :=
  crossCuspHeightArithmetic hs hrs m (ε*n) c / (r9Modulus s c:ℂ) *
    r9Profile g (r9Arg s m n c)

theorem r9_main_term (ε : ℤ) (g : ℝ → ℂ) (m n : ℕ) (c : CrossCuspModulus r) :
    r8MatrixTerm r s c.val ε (r9Profile g) m n = r9Main hs hrs ε g m n c := by
  have hc := Nat.mul_pos hs c.property.1
  letI : NeZero (s*c.val) := ⟨hc.ne'⟩
  unfold r8MatrixTerm r9Main crossCuspHeightArithmetic r9Arg r9Modulus
  rw [dif_pos hc.ne']
  dsimp only
  rw [r8_matrix_sum (hrs.mul_right c.property.2),kloostermanSum_swap_args,
    mul_comm ((s*c.val:ℕ):ℝ) (Real.sqrt r),mul_div_assoc]
  ring

theorem r9_matrix_support (ε : ℤ) (Φ : ℝ → ℂ) (m n : ℕ) :
    Function.support (fun c => r8MatrixTerm r s c ε Φ m n) ⊆ {c | 0 < c ∧ r.Coprime c} := by
  intro c h
  change r8MatrixTerm r s c ε Φ m n ≠ 0 at h
  unfold r8MatrixTerm at h
  split at h
  next hsc =>
    refine ⟨Nat.pos_of_ne_zero (right_ne_zero_of_mul hsc),?_⟩
    by_contra hh
    letI : NeZero (s*c) := ⟨hsc⟩
    dsimp only at h
    rw [r8_empty_sum (fun hh' => hh (Nat.coprime_mul_iff_right.mp hh').2),mul_zero,zero_div] at h
    exact h rfl
  · exact (h rfl).elim

theorem r9_main_sum (ε : ℤ) (g : ℝ → ℂ) (m n : ℕ) :
    r8MatrixSum r s ε (r9Profile g) m n = ∑' c, r9Main hs hrs ε g m n c := by
  unfold r8MatrixSum
  rw [← tsum_subtype_eq_of_support_subset (r9_matrix_support ε (r9Profile g) m n)]
  exact tsum_congr (r9_main_term hs hrs ε g m n)

theorem r9_main_summable (hr : 0 < r) (ε : ℤ) (hm : 0 < m) (hn : 0 < n)
    (hg : ContDiff ℝ ∞ g) (ha : 0 < a) (hab : a ≤ b) (h₀ : ∀ x ∉ Icc a b, g x = 0) :
    Summable (r9Main hs hrs ε g m n) := by
  have ht : R8Test (r9Profile g) :=
    ⟨(Complex.ofRealCLM.contDiff.mul hg).contDiffOn,a,b,ha,hab,fun x _ h => by
      by_contra hh
      exact h (by simp [r9Profile,h₀ x hh])⟩
  obtain ⟨M,hM⟩ := r8_matrix_finite hr hs ε ht hm hn
  have hsum : Summable (fun c => r8MatrixTerm r s c ε (r9Profile g) m n) :=
    summable_of_ne_finset_zero (s:=Finset.range (M+1)) (by
      intro c hc
      rw [Finset.mem_range] at hc
      exact hM c (by omega))
  exact (hsum.subtype (fun c => 0<c ∧ r.Coprime c)).congr (r9_main_term hs hrs ε g m n)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10Hankel

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap Topology UpperHalfPlane

noncomputable section

def kuzRadialTestPullback (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  g (2 * Real.pi * Real.sqrt t)

theorem kuzRadialTestPullback_sq (g : ℝ → ℂ) {v : ℝ} (hv : 0 ≤ v) :
    kuzRadialTestPullback g ((v / (2 * Real.pi)) ^ 2) = g v := by
  unfold kuzRadialTestPullback
  rw [Real.sqrt_sq (div_nonneg hv (by positivity))]
  congr 1
  field_simp [Real.pi_ne_zero]

theorem kuzRadialTestPullback_zero_above {g : ℝ → ℂ} {a b t : ℝ}
    (hSupp : ∀ x ∉ Icc a b, g x = 0) (ht : (b / (2 * Real.pi)) ^ 2 < t) :
    kuzRadialTestPullback g t = 0 := by
  apply hSupp
  intro hx
  have h := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    (by simpa [kuzRadialTestPullback, mul_comm] using hx.2 : Real.sqrt t * (2 * Real.pi) ≤ b)
  have ht' : 0 ≤ t := (sq_nonneg _).trans ht.le
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt ht'] at hh
  exact (not_le_of_gt ht) hh

theorem contDiff_kuzRadialTestPullback {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) {a b : ℝ}
    (ha : 0 < a) (hSupp : ∀ x ∉ Icc a b, g x = 0) :
    ContDiff ℝ ∞ (kuzRadialTestPullback g) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have hc : Continuous (fun u : ℝ => 2 * Real.pi * Real.sqrt u) := Real.continuous_sqrt.const_mul _
    have hSmall : ∀ᶠ u : ℝ in 𝓝 0, 2 * Real.pi * Real.sqrt u < a :=
      hc.continuousAt.eventually_lt continuousAt_const (by simpa using ha)
    filter_upwards [hSmall] with u hu
    exact hSupp _ (fun h => (not_le_of_gt hu) h.1)
  · have h : ContDiffAt ℝ ∞ Real.sqrt t := Real.contDiffAt_sqrt ht
    exact hg.contDiffAt.comp t (contDiffAt_const.mul h)

def kuzRadialTestInverse (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) {a b : ℝ} (ha : 0 < a)
    (hSupp : ∀ x ∉ Icc a b, g x = 0) : 𝓢(ℂ, ℂ) :=
  𝓕⁻ (kuzRadialFrequency (kuzRadialTestPullback g) (R := (b / (2 * Real.pi)) ^ 2) (sq_nonneg _)
    (contDiff_kuzRadialTestPullback hg ha hSupp) (fun _ ht => kuzRadialTestPullback_zero_above hSupp ht))

theorem kuzRadialTestInverse_eq_of_support {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) {a b l u : ℝ}
    (ha : 0 < a) (hl : 0 < l) (hSupp : ∀ x ∉ Icc a b, g x = 0) (hSupp' : ∀ x ∉ Icc l u, g x = 0) :
    kuzRadialTestInverse g hg ha hSupp = kuzRadialTestInverse g hg hl hSupp' := by
  unfold kuzRadialTestInverse
  congr 1

theorem kuzAbelSlice_kuzRadialTestInverse_cosine {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) {a b : ℝ}
    (ha : 0 < a) (hSupp : ∀ x ∉ Icc a b, g x = 0) {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hSub : Icc a b ⊆ Icc l u) (z : ℝ) :
    kuzAbelSlice (kuzRadialFromPlane (kuzRadialTestInverse g hg ha hSupp : ℂ → ℂ)) z =
      (Real.pi : ℂ)⁻¹ * ∫ x in l..u, g x * (Real.cos (x * z) : ℂ) := by
  let f := kuzRadialTestPullback g
  let R := (b / (2 * Real.pi)) ^ 2
  have hR : 0 ≤ R := sq_nonneg _
  have hf := contDiff_kuzRadialTestPullback hg ha hSupp
  have hCut : ∀ t > R, f t = 0 := fun _ ht => kuzRadialTestPullback_zero_above hSupp ht
  have hS : ∀ x ∈ Ioi (0 : ℝ), x ∉ Icc l u → f ((x / (2 * Real.pi)) ^ 2) = 0 := by
    intro x hx hx'
    change kuzRadialTestPullback g ((x / (2 * Real.pi)) ^ 2) = 0
    rw [kuzRadialTestPullback_sq g (le_of_lt hx)]
    exact hSupp x (fun h => hx' (hSub h))
  rw [show kuzAbelSlice (kuzRadialFromPlane (kuzRadialTestInverse g hg ha hSupp : ℂ → ℂ)) z = _ from
    kuzAbelSlice_inverseRadial_cosine_interval f hR hf hCut hl hlu hS z]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hlu] at hx
  dsimp only [f]
  rw [kuzRadialTestPullback_sq g (hl.le.trans hx.1)]

theorem integral_kuzRadialTestInverse_positive_tail {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    {a b : ℝ} (ha : 0 < a) (hSupp : ∀ x ∉ Icc a b, g x = 0) {v : ℝ} (hv : 0 ≤ v) :
    let P := kuzRadialTestInverse g hg ha hSupp
    let F (r : ℝ) := kuzRadialFromPlane (P : ℂ → ℂ) r * r9J0 (v * Real.sqrt r)
    (Real.pi : ℝ) • (∫ r in Ioi (1 : ℝ), F r) =
      g v - (Real.pi : ℝ) • ∫ r in Ioc (0 : ℝ) 1, F r := by
  have h := integral_kuzRadialFromPlane_positive_tail (kuzRadialTestPullback g)
    (R := (b / (2 * Real.pi)) ^ 2) (sq_nonneg _) (contDiff_kuzRadialTestPullback hg ha hSupp)
    (fun _ ht => kuzRadialTestPullback_zero_above hSupp ht) hv
  dsimp only at h
  rw [kuzRadialTestPullback_sq g hv] at h
  exact h

theorem kuzRadialTestInverse_eq_bessel_integral {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    {a b : ℝ} (ha : 0 < a) (hSupp : ∀ x ∉ Icc a b, g x = 0) (r : ℝ) :
    kuzRadialFromPlane (kuzRadialTestInverse g hg ha hSupp : ℂ → ℂ) r =
      (2 * Real.pi)⁻¹ • ∫ x in Icc a b, (x : ℂ) * (g x * r9J0 (x * Real.sqrt r)) := by
  let L := 2 * Real.pi
  have hL : 0 < L := by dsimp only [L]; positivity
  let F (s : ℝ) := kuzRadialTestPullback g s * r9J0 ((2 * Real.pi * Real.sqrt r) * Real.sqrt s)
  let G (x : ℝ) := (x : ℂ) * (g x * r9J0 (x * Real.sqrt r))
  have hF : kuzRadialFromPlane (kuzRadialTestInverse g hg ha hSupp : ℂ → ℂ) r =
      (Real.pi : ℝ) • ∫ s in Ioi (0 : ℝ), F s :=
    kuzRadialFromPlane_inverse_eq_hankel (kuzRadialTestPullback g) (sq_nonneg _)
      (contDiff_kuzRadialTestPullback hg ha hSupp) (fun _ ht => kuzRadialTestPullback_zero_above hSupp ht) r
  have hSub := MeasureTheory.integral_comp_rpow_Ioi_of_pos (g := F) (p := 2) (by norm_num)
  have hSq : (∫ x in Ioi (0 : ℝ), (2 * x : ℝ) • F (x ^ 2)) = ∫ s in Ioi (0 : ℝ), F s := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num] at hSub
    simpa only [Real.rpow_one, Real.rpow_two] using hSub
  have hPt (x : ℝ) (hx : 0 < x) : (2 * x : ℝ) • F (x ^ 2) = (2 / L : ℝ) • G (L * x) := by
    unfold F G kuzRadialTestPullback
    rw [Real.sqrt_sq hx.le]
    simp only [Complex.real_smul]
    have hArg : (2 * Real.pi * Real.sqrt r) * x = (L * x) * Real.sqrt r := by dsimp only [L]; ring
    rw [hArg, mul_assoc, ← mul_assoc (↑(2 / L) : ℂ), ← Complex.ofReal_mul]
    have he : (2 / L) * (2 * (Real.pi * x)) = 2 * x := by
      change (2 / (2 * Real.pi)) * (2 * (Real.pi * x)) = 2 * x
      field_simp [Real.pi_ne_zero]
    rw [he]
  have hG : (∫ x in Ioi (0 : ℝ), G x) = ∫ x in Icc a b, G x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · exact fun x hx => ha.trans_le hx.1
    · intro x hx
      simp only [G, hSupp x hx.2, zero_mul, mul_zero]
  rw [hF, ← hSq, setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) (fun x hx => hPt x hx), integral_smul,
    integral_comp_mul_left_Ioi G 0 hL, mul_zero, hG, smul_smul, smul_smul]
  congr 1
  dsimp only [L]
  field_simp [Real.pi_ne_zero]

theorem integral_kuzRadialTestInverse_disk {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    {a b : ℝ} (ha : 0 < a) (hSupp : ∀ x ∉ Icc a b, g x = 0) {v : ℝ} (hv : 0 < v) :
    let P := kuzRadialTestInverse g hg ha hSupp
    (Real.pi : ℝ) • (∫ r in Ioc (0 : ℝ) 1,
      kuzRadialFromPlane (P : ℂ → ℂ) r * r9J0 (v * Real.sqrt r)) =
      (2 / (v : ℂ)) * ∑' j : ℕ, (((2 * j + 1 : ℕ) : ℂ) * besselJ (2 * j + 1 : ℕ) (v : ℂ)) *
        ∫ x in Icc a b, g x * besselJ (2 * j + 1 : ℕ) (x : ℂ) := by
  let L := 2 * Real.pi
  have hL : 0 < L := by dsimp only [L]; positivity
  let P := kuzRadialTestInverse g hg ha hSupp
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let F (p : ℝ × ℝ) := (p.1 : ℂ) * (g p.1 * r9J0 (p.1 * Real.sqrt p.2)) *
    r9J0 (v * Real.sqrt p.2)
  have hF : Continuous F := by
    have hA : Continuous (fun p : ℝ × ℝ => p.1 * Real.sqrt p.2) := by fun_prop
    have hB : Continuous (fun p : ℝ × ℝ => v * Real.sqrt p.2) := by fun_prop
    exact ((Complex.continuous_ofReal.comp continuous_fst).mul
      ((hg.continuous.comp continuous_fst).mul (continuous_r9J0.comp hA))).mul (continuous_r9J0.comp hB)
  have hProd : Integrable F (μ.prod ν) := by
    have hI : IntegrableOn F (Icc a b ×ˢ Ioc (0 : ℝ) 1) :=
      (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono subset_rfl Ioc_subset_Icc_self)
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hI
  have hVal (r : ℝ) : kuzRadialFromPlane (P : ℂ → ℂ) r * r9J0 (v * Real.sqrt r) =
      L⁻¹ • ∫ x, F (x, r) ∂μ := by
    rw [kuzRadialTestInverse_eq_bessel_integral hg ha hSupp r, smul_mul_assoc, ← integral_mul_const]
  have hPt (x : ℝ) : (∫ r, F (x, r) ∂ν) =
      (4 / (v : ℂ)) * (g x * (((x : ℂ) * (v : ℂ) / 4) *
        ∫ r in (0 : ℝ)..1, r9J0 (x * Real.sqrt r) * r9J0 (v * Real.sqrt r))) := by
    simp only [F]
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_const_mul, intervalIntegral.integral_of_le (by norm_num)]
    let D := ∫ r, r9J0 (x * Real.sqrt r) * r9J0 (v * Real.sqrt r) ∂ν
    change (x : ℂ) * (g x * D) = (4 / (v : ℂ)) * (g x * (((x : ℂ) * (v : ℂ) / 4) * D))
    field_simp [Complex.ofReal_ne_zero.mpr hv.ne']
  change (Real.pi : ℝ) • (∫ r, kuzRadialFromPlane (P : ℂ → ℂ) r * r9J0 (v * Real.sqrt r) ∂ν) = _
  simp_rw [hVal]
  rw [integral_smul, smul_smul, ← integral_prod_symm F hProd, integral_prod F hProd]
  simp_rw [hPt, integral_const_mul]
  have hD := integral_r9J0_disk_eq_besselJOddCoefficients hg.continuous (U := b) ha hv
  change (∫ x, g x * (((x : ℂ) * (v : ℂ) / 4) *
    ∫ r in (0 : ℝ)..1, r9J0 (x * Real.sqrt r) * r9J0 (v * Real.sqrt r)) ∂μ) = _ at hD
  rw [hD]
  rw [Complex.real_smul]
  dsimp only [L]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hv.ne', Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  norm_num

theorem integral_kuzRadialTestInverse_positive_tail_eq_besselJOdd {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    {a b : ℝ} (ha : 0 < a) (hSupp : ∀ x ∉ Icc a b, g x = 0) {v : ℝ} (hv : 0 < v) :
    let P := kuzRadialTestInverse g hg ha hSupp
    (Real.pi : ℝ) • (∫ r in Ioi (1 : ℝ),
      kuzRadialFromPlane (P : ℂ → ℂ) r * r9J0 (v * Real.sqrt r)) =
      g v - (2 / (v : ℂ)) * ∑' j : ℕ,
        (((2 * j + 1 : ℕ) : ℂ) * besselJ (2 * j + 1 : ℕ) (v : ℂ)) *
          ∫ x in Icc a b, g x * besselJ (2 * j + 1 : ℕ) (x : ℂ) := by
  have h := integral_kuzRadialTestInverse_positive_tail hg ha hSupp hv.le
  simpa only [integral_kuzRadialTestInverse_disk hg ha hSupp hv] using h

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11PolarGeometry

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson

open Complex MeasureTheory Set

noncomputable section

def kuzRadialU (x y x' y' : ℝ) : ℝ := ((x - x') ^ 2 + (y - y') ^ 2) / (4 * y * y')

theorem kuzRadialU_eq (x y x' y' : ℝ) (hy : 0 < y) (hy' : 0 < y') :
    kuzRadialU x y x' y' = (cuspRadialArgument x y x' y' - 1) / 2 := by
  unfold kuzRadialU cuspRadialArgument
  field_simp [hy.ne', hy'.ne']
  ring

def kuzPolarV (w : ℝ) : ℝ := w + Real.sqrt (w ^ 2 + 1)

private theorem kuzPolar_root_gt_abs (w : ℝ) : |w| < Real.sqrt (w ^ 2 + 1) := by
  rw [← Real.sqrt_sq_eq_abs w]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

theorem kuzPolarV_pos (w : ℝ) : 0 < kuzPolarV w := by
  unfold kuzPolarV
  have := (neg_le_abs w).trans_lt (kuzPolar_root_gt_abs w)
  linarith

theorem kuzPolarV_inv (w : ℝ) : (kuzPolarV w)⁻¹ = -w + Real.sqrt (w ^ 2 + 1) := by
  have h := Real.sq_sqrt (show 0 ≤ w ^ 2 + 1 by positivity)
  field_simp [(kuzPolarV_pos w).ne']
  unfold kuzPolarV
  nlinarith

theorem kuzPolarV_sub_inv (w : ℝ) : kuzPolarV w - (kuzPolarV w)⁻¹ = 2 * w := by
  rw [kuzPolarV_inv, kuzPolarV]
  ring

theorem kuzPolarV_add_inv (w : ℝ) : kuzPolarV w + (kuzPolarV w)⁻¹ = 2 * Real.sqrt (w ^ 2 + 1) := by
  rw [kuzPolarV_inv, kuzPolarV]
  ring

theorem kuzPolarV_hasDerivAt (w : ℝ) :
    HasDerivAt kuzPolarV (1 + w / Real.sqrt (w ^ 2 + 1)) w := by
  have hs := (((hasDerivAt_id w).pow 2).add_const 1).sqrt (by positivity : w ^ 2 + 1 ≠ 0)
  convert (hasDerivAt_id w).add hs using 1
  · rfl
  · norm_num [Pi.pow_apply]
    field_simp [(Real.sqrt_pos.mpr (show 0 < w ^ 2 + 1 by positivity)).ne']

theorem kuzPolarV_range : Set.range kuzPolarV = Ioi 0 := by
  apply Subset.antisymm
  · rintro _ ⟨w, rfl⟩
    exact kuzPolarV_pos w
  · intro v hv
    let w := (v - v⁻¹) / 2
    have hPos : 0 < v := hv
    have hU : 0 ≤ (v + v⁻¹) / 2 := by positivity
    have hSq : ((v + v⁻¹) / 2) ^ 2 = w ^ 2 + 1 := by
      dsimp [w]
      field_simp [hPos.ne']
      ring
    refine ⟨w, ?_⟩
    rw [kuzPolarV, ← hSq, Real.sqrt_sq hU]
    dsimp [w]
    ring

theorem integral_kuzPolarV_substitute (F : ℝ → ℂ) :
    (∫ v in Ioi (0 : ℝ), F v) =
      ∫ w : ℝ, (1 + w / Real.sqrt (w ^ 2 + 1)) • F (kuzPolarV w) := by
  have hMono : Monotone kuzPolarV := by
    apply monotone_of_hasDerivAt_nonneg kuzPolarV_hasDerivAt
    intro w
    have hP : 0 < Real.sqrt (w ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have h : -1 ≤ w / Real.sqrt (w ^ 2 + 1) := by
      refine (le_div_iff₀ hP).mpr ?_
      linarith [(neg_le_abs w).trans_lt (kuzPolar_root_gt_abs w)]
    change 0 ≤ 1 + w / Real.sqrt (w ^ 2 + 1)
    linarith
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun w _ => (kuzPolarV_hasDerivAt w).hasDerivWithinAt) (hMono.monotoneOn univ) F
  rw [image_univ, kuzPolarV_range, setIntegral_univ] at h
  exact h

theorem integral_kuzPolarV_even {H : ℝ → ℂ} (hH : Integrable H) (hEven : Function.Even H) :
    (∫ w : ℝ, (1 + w / Real.sqrt (w ^ 2 + 1)) • H w) = ∫ w : ℝ, H w := by
  let A (w : ℝ) := w / Real.sqrt (w ^ 2 + 1)
  let O (w : ℝ) := A w • H w
  have hA : Continuous A := continuous_id.div (by fun_prop)
    (fun w => (Real.sqrt_pos.mpr (show 0 < w ^ 2 + 1 by positivity)).ne')
  have hO : Integrable O := by
    refine hH.mono ((hA.aestronglyMeasurable).smul hH.aestronglyMeasurable) ?_
    filter_upwards with w
    have hP : 0 < Real.sqrt (w ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hA' : ‖A w‖ ≤ 1 := by
      unfold A
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hP, div_le_one hP]
      exact (kuzPolar_root_gt_abs w).le
    change ‖A w • H w‖ ≤ _
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hA'
  have hZero : (∫ w : ℝ, O w) = 0 := by
    have hNeg (w : ℝ) : O (-w) = -O w := by
      simp only [O, A, hEven w, neg_sq, neg_div, neg_smul]
    have h := integral_neg_eq_self O (volume : Measure ℝ)
    simp_rw [hNeg, integral_neg] at h
    exact (neg_eq_self.mp h)
  change (∫ w : ℝ, (1 + A w) • H w) = _
  simp_rw [add_smul, one_smul]
  rw [integral_add hH hO, hZero, add_zero]

theorem kuz_commonHeight_radial {L x y v : ℝ} (hL : 0 < L) (hy : 0 < y) (hv : 0 < v)
    (hRadius : x ^ 2 + y ^ 2 = L ^ 2 * v ^ 2) (s : ℝ) :
    let W : ℂ := -(L : ℂ) ^ 2 / ((x : ℂ) + (y : ℂ) * I)
    let X := (2 * s * y * v - x) / v ^ 2
    kuzRadialU W.re W.im X y = s ^ 2 + ((v - v⁻¹) / 2) ^ 2 := by
  let Z : ℂ := (x : ℂ) + (y : ℂ) * I
  let W : ℂ := -(L : ℂ) ^ 2 / Z
  have hD : normSq Z = L ^ 2 * v ^ 2 := by
    simpa [Z, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two] using hRadius
  have hRe : W.re = -x / v ^ 2 := by
    change (-(L : ℂ) ^ 2 / Z).re = _
    rw [Complex.div_re, hD, ← Complex.ofReal_pow, ← Complex.ofReal_neg]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Z, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
      mul_one, add_zero, sub_zero, zero_add]
    field_simp [hL.ne', hv.ne']
    simp
  have hIm : W.im = y / v ^ 2 := by
    change (-(L : ℂ) ^ 2 / Z).im = _
    rw [Complex.div_im, hD, ← Complex.ofReal_pow, ← Complex.ofReal_neg]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Z, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
      mul_one, add_zero, sub_zero, zero_add]
    field_simp [hL.ne', hv.ne']
    simp
  change kuzRadialU W.re W.im ((2 * s * y * v - x) / v ^ 2) y = _
  rw [hRe, hIm, kuzRadialU]
  field_simp [hy.ne', hv.ne']
  ring

theorem kuz_polarPhase {L v : ℝ} (hv : 0 < v) (θ σ s : ℝ) :
    let x := L * v * Real.sin θ
    let y := L * v * Real.cos θ
    (-σ * x) + (2 * s * y * v - x) / v ^ 2 =
      L * (2 * s * Real.cos θ - (σ * v + v⁻¹) * Real.sin θ) := by
  dsimp only
  field_simp [hv.ne']
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11AngularKernel

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson

open Complex MeasureTheory Set

noncomputable section

theorem integral_kuzAngular_halfCircle (A B : ℝ) :
    (∫ θ in Ioo (-Real.pi / 2) (Real.pi / 2),
      (Real.cos (A * Real.cos θ + B * Real.sin θ) : ℂ)) =
      (Real.pi : ℝ) • r9J0 (Real.sqrt (A ^ 2 + B ^ 2)) := by
  let G (θ : ℝ) := (Real.cos (A * Real.cos θ + B * Real.sin θ) : ℂ)
  have hPer : Function.Periodic G Real.pi := by
    intro θ
    dsimp only [G]
    rw [Real.cos_add_pi, Real.sin_add_pi, mul_neg, mul_neg, ← neg_add, Real.cos_neg]
  have hC : Continuous G := by dsimp [G]; fun_prop
  have hShift := hPer.intervalIntegral_add_eq (-Real.pi / 2) 0
  rw [show -Real.pi / 2 + Real.pi = Real.pi / 2 by ring, zero_add] at hShift
  have hShift' := hPer.intervalIntegral_add_eq Real.pi 0
  rw [show Real.pi + Real.pi = 2 * Real.pi by ring, zero_add] at hShift'
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  change (∫ θ in -Real.pi / 2..Real.pi / 2, G θ) = _
  rw [hShift]
  have hDouble : (∫ θ in (0 : ℝ)..2 * Real.pi, G θ) = (2 : ℝ) • ∫ θ in (0 : ℝ)..Real.pi, G θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable 0 Real.pi)
      (hC.intervalIntegrable Real.pi (2 * Real.pi)), hShift', two_smul]
  let w : ℂ := ⟨A,B⟩
  have hw : ‖w‖ = Real.sqrt (A ^ 2 + B ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [w,pow_two]
  let F (θ : ℝ) := (Real.cos (‖w‖ * Real.cos θ) : ℂ)
  have hG (θ : ℝ) : G θ = F (θ - w.arg) := by
    dsimp only [G,F]
    rw [Real.cos_sub, mul_add, mul_left_comm ‖w‖, Complex.norm_mul_cos_arg,
      mul_left_comm ‖w‖, Complex.norm_mul_sin_arg, mul_comm _ w.re, mul_comm _ w.im]
  have h0 := r10_full_circle ‖w‖
  simp only [zero_mul,add_zero] at h0
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at h0
  have hShift2 := (hPer.nat_mul 2).intervalIntegral_add_eq (-Real.pi + w.arg) 0
  rw [Nat.cast_ofNat, zero_add, show -Real.pi + w.arg + 2 * Real.pi = Real.pi + w.arg by ring] at hShift2
  rw [hDouble] at hShift2
  rw [show G = (fun θ => F (θ - w.arg)) from funext hG] at hShift2
  rw [intervalIntegral.integral_comp_sub_right, add_sub_cancel_right, add_sub_cancel_right, show (∫ θ in -Real.pi..Real.pi, F θ) = _ from h0, hw, mul_smul] at hShift2
  rw [show G = (fun θ => F (θ - w.arg)) from funext hG]
  exact (smul_right_injective ℂ (by norm_num : (2 : ℝ) ≠ 0)) hShift2.symm
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SpecDiagLine

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped FourierTransform SchwartzMap
noncomputable section

def r11AffineDiag (c t : ℝ) := (c:ℂ) + (I/2) * t

theorem r11_affine_anti (c : ℝ) : AntilipschitzWith 2 (r11AffineDiag c) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro t u
  rw [dist_eq_norm,dist_eq_norm,r11AffineDiag,r11AffineDiag,add_sub_add_left_eq_sub,
    ← mul_sub,← Complex.ofReal_sub,norm_mul,norm_div,Complex.norm_I,Complex.norm_real]
  norm_num
  linarith

def r11SchwartzDiag (P : 𝓢(ℂ,ℂ)) (c : ℝ) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℝ
    ((Function.HasTemperateGrowth.const (c:ℂ)).add
      ((Function.HasTemperateGrowth.const (I/2)).mul Complex.ofRealCLM.hasTemperateGrowth))
    (r11_affine_anti c) P

theorem r11_schwartz_diag (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ)) (c t : ℝ) :
    r11SchwartzDiag P c t = kuzRadialFromPlane (P : ℂ → ℂ) (t^2/4 + c^2) := by
  change P (r11AffineDiag c t) = P (Real.sqrt (t^2/4 + c^2) : ℂ)
  apply hp
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_def,Complex.normSq_apply]
  congr 1
  simp [r11AffineDiag,Complex.mul_re,Complex.mul_im]
  ring

theorem r11_diagonal_fourier (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ)) (c u : ℝ) :
    (∫ t : ℝ, kuzRadialFromPlane (P : ℂ → ℂ) (t^2/4 + c^2) *
      Complex.exp (2*(Real.pi:ℂ)*I*(u:ℂ)*(t:ℂ))) = 𝓕 (r11SchwartzDiag P c) (-u) := by
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [r11_schwartz_diag P hp,smul_eq_mul,mul_comm]
  congr 2
  push_cast
  ring_nf

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SpecDiag

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped FourierTransform SchwartzMap
noncomputable section

theorem r11_diag_schwartz (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ)) (c : ℝ) :
    Integrable (fun u : ℝ => ∫ t : ℝ, kuzRadialFromPlane (P : ℂ → ℂ) (t^2/4+c^2) *
      Complex.exp (2*(Real.pi:ℂ)*I*(u:ℂ)*(t:ℂ))) ∧
    2 * (∫ u in Ioi (0:ℝ), ∫ t : ℝ, kuzRadialFromPlane (P : ℂ → ℂ) (t^2/4+c^2) *
      Complex.exp (2*(Real.pi:ℂ)*I*(u:ℂ)*(t:ℂ))) = kuzRadialFromPlane (P : ℂ → ℂ) (c^2) := by
  let F := r11SchwartzDiag P c
  have hf : Function.Even (F : ℝ → ℂ) := by
    intro t
    simp only [F,r11_schwartz_diag P hp,neg_sq]
  let G : 𝓢(ℝ,ℂ) := 𝓕 F
  have he : Function.Even (G : ℝ → ℂ) := by
    intro u
    rw [show (G : ℝ → ℂ) = 𝓕 (F : ℝ → ℂ) from SchwartzMap.fourier_coe F,fourier_eq_cosine_integral_of_even F.integrable hf,
      fourier_eq_cosine_integral_of_even F.integrable hf]
    simp only [mul_neg,Real.cos_neg]
  have hi (u : ℝ) : (∫ t : ℝ, kuzRadialFromPlane (P : ℂ → ℂ) (t^2/4+c^2) *
      Complex.exp (2*(Real.pi:ℂ)*I*(u:ℂ)*(t:ℂ))) = G u :=
    (r11_diagonal_fourier P hp c u).trans (he u)
  simp_rw [hi]
  refine ⟨G.integrable,?_⟩
  have h := fourierInv_eq_cosine_of_even G.integrable he 0
  rw [← SchwartzMap.fourierInv_coe,show (𝓕⁻ G : 𝓢(ℝ,ℂ)) = F from FourierTransform.fourierInv_fourier_eq F] at h
  simpa only [F,r11_schwartz_diag P hp,mul_zero,Real.cos_zero,Complex.ofReal_one,mul_one,
    zero_pow (by decide : 2 ≠ 0),zero_div,zero_add] using h.symm

theorem r11_spec_diagonal_int (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ)) :
    IntegrableOn (fun u : ℝ => ∫ t : ℝ, kuzRadialFromPlane (P : ℂ → ℂ) (t^2/4+1) *
      Complex.exp (2*(Real.pi:ℂ)*I*(u:ℂ)*(t:ℂ))) (Ioi 0) := by
  simpa only [one_pow] using ((r11_diag_schwartz P hp 1).1.integrableOn (s := Ioi 0))

theorem r11_spec_diagonal (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ)) :
    2 * (∫ u in Ioi (0:ℝ), ∫ t : ℝ, kuzRadialFromPlane (P : ℂ → ℂ) (t^2/4+1) *
      Complex.exp (2*(Real.pi:ℂ)*I*(u:ℂ)*(t:ℂ))) = kuzRadialFromPlane (P : ℂ → ℂ) 1 := by
  simpa only [one_pow] using (r11_diag_schwartz P hp 1).2

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SpecDiagPeriod

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap
open BilateralLocal.Petersson R10Petersson
noncomputable section

theorem r11_periodic_inner (f : ℝ → ℂ) (hf : Integrable f) (m : ℤ) (x : ℝ) :
    (∫ X in Ico (0:ℝ) 1, (∑' j : ℤ, f (X + (-x + (j:ℝ)))) * cuspPhase m X) =
      cuspPhase m x * ∫ X : ℝ, f X * cuspPhase m X := by
  have h := integral_periodized_shift_mul_cuspPhase f hf (-x) (-m)
  rw [neg_neg,show cuspPhase (-m) (-x) = cuspPhase m x by
    unfold cuspPhase
    push_cast
    ring_nf] at h
  exact h

theorem r11_periodic_diagonal (f : ℝ → ℂ) (hf : Integrable f) (m n : ℤ) :
    (∫ x in Ico (0:ℝ) 1, (∫ X in Ico (0:ℝ) 1,
        (∑' j : ℤ, f (X + (-x + (j:ℝ)))) * cuspPhase m X) * cuspPhase (-n) x) =
      if m = n then ∫ X : ℝ, f X * cuspPhase m X else 0 := by
  simp_rw [r11_periodic_inner f hf]
  have h (x : ℝ) (A : ℂ) :
      cuspPhase m x * A * cuspPhase (-n) x = cuspPhase (m-n) x * A := by
    rw [mul_right_comm]
    unfold cuspPhase
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  simp_rw [h]
  simp only [integral_mul_const,integral_cuspPhase,sub_eq_zero]
  split <;> simp

def r11DiagProfile (P : 𝓢(ℂ,ℂ)) (d y v t : ℝ) : ℂ :=
  kuzRadialFromPlane (P : ℂ → ℂ) ((t^2 + (y-v)^2)/(4*y*v)+d)

theorem r11_diag_profile_int (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ))
    {d y v : ℝ} (hd : 0 ≤ d) (hy : 0 < y) (hv : 0 < v) :
    Integrable (r11DiagProfile P d y v) := by
  let c := Real.sqrt ((y-v)^2/(4*y*v)+d)
  have h : r11DiagProfile P d y v = fun t : ℝ => r11SchwartzDiag P c (t / Real.sqrt (y*v)) := by
    funext t
    rw [r11DiagProfile,r11_schwartz_diag P hp,div_pow,Real.sq_sqrt (by positivity)]
    unfold c
    rw [Real.sq_sqrt (by positivity)]
    congr 1
    field_simp
    ring
  rw [h]
  exact (r11SchwartzDiag P c).integrable.comp_div (by positivity)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SpecDiagInner

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane
open BilateralLocal.Petersson R10Petersson
noncomputable section

def r11SpecKernel (P : 𝓢(ℂ,ℂ)) (ε : ℤ) (t : ℝ) : ℂ :=
  kuzRadialFromPlane (P : ℂ → ℂ) (t + if ε = 1 then 1 else 0)

def r11SpecRaw (k : ℝ → ℂ) (z : ℍ) (y X : ℝ) : ℂ :=
  ∑' j : ℤ, k ((cuspRadialArgument z.re z.im (X + (j:ℝ)) y-1)/2)

def r11SpecMode (k : ℝ → ℂ) (m : ℤ) (z : ℍ) (y : ℝ) : ℂ :=
  cuspRadialHorizontalProfile (fun r => k ((r - 1) / 2)) m z y

theorem r11_kernel_argument (P : 𝓢(ℂ,ℂ)) (ε : ℤ) (z : ℍ) {y : ℝ} (hy : 0 < y) (X : ℝ) :
    r11SpecKernel P ε ((cuspRadialArgument z.re z.im X y-1)/2) =
      r11DiagProfile P (if ε=1 then 1 else 0) y z.im (X - z.re) := by
  unfold r11SpecKernel r11DiagProfile cuspRadialArgument
  congr 2
  have hz := z.im_pos
  field_simp
  ring

theorem r11_spec_inner (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ))
    (ε m : ℤ) (z : ℍ) {y : ℝ} (hy : 0 < y) :
    (∫ X in Ico (0:ℝ) 1, r11SpecRaw (r11SpecKernel P ε) z y X * cuspPhase m X) =
      r11SpecMode (r11SpecKernel P ε) m z y := by
  let f (X : ℝ) := r11SpecKernel P ε ((cuspRadialArgument z.re z.im X y-1)/2)
  have hf : Integrable f := by
    have h := r11_diag_profile_int P hp (d:=if ε=1 then 1 else 0)
      (by split <;> norm_num) hy z.im_pos
    unfold f
    simp_rw [r11_kernel_argument P ε z hy,sub_eq_add_neg]
    exact h.comp_add_right (-z.re)
  have he := r11_periodic_inner f hf m 0
  rw [show cuspPhase m 0 = 1 by simp [cuspPhase],one_mul] at he
  simp only [neg_zero,zero_add] at he
  exact he

theorem r11_spec_mode_eq (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ))
    (ε m : ℤ) (z : ℍ) {y : ℝ} (hy : 0 < y) :
    r11SpecMode (r11SpecKernel P ε) m z y =
    cuspPhase m z.re * ∫ X : ℝ, r11DiagProfile P (if ε=1 then 1 else 0) y z.im X * cuspPhase m X := by
  rw [← r11_spec_inner P hp ε m z hy]
  have h := r11_diag_profile_int P hp (d:=if ε=1 then 1 else 0)
      (by split <;> norm_num) hy z.im_pos
  rw [← r11_periodic_inner _ h]
  unfold r11SpecRaw
  simp_rw [r11_kernel_argument P ε z hy]
  simp_rw [show ∀ X j : ℝ, X + j - z.re = X + (-z.re + j) from fun X j => by ring]

theorem r11_diag_scaled (P : 𝓢(ℂ,ℂ)) {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : 0 < u) :
    (∫ X : ℝ, r11DiagProfile P 1 (u/m) (u/m) X * cuspPhase m X) =
      (↑(u/m:ℝ):ℂ) * ∫ t : ℝ, kuzRadialFromPlane (P : ℂ → ℂ) (t^2/4+1) *
        Complex.exp (2*(Real.pi:ℂ)*I*(u:ℂ)*(t:ℂ)) := by
  let f (X : ℝ) := r11DiagProfile P 1 (u/m) (u/m) X * cuspPhase m X
  have hv : 0 < u/(m:ℝ) := by positivity
  have h := Measure.integral_comp_mul_left f (u/m)
  have he (t : ℝ) : f (u/m*t) = kuzRadialFromPlane (P : ℂ → ℂ) (t^2/4+1) *
        Complex.exp (2*(Real.pi:ℂ)*I*(u:ℂ)*(t:ℂ)) := by
    unfold f r11DiagProfile cuspPhase
    congr 2
    · field_simp
      ring
    · have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      push_cast
      field_simp
  simp_rw [he] at h
  rw [h,abs_of_pos (inv_pos.mpr hv),← Complex.real_smul,smul_smul,mul_inv_cancel₀ hv.ne',one_smul]
  
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SpecDecay

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane
open BilateralLocal.Petersson R10Petersson
noncomputable section

def r11SpecDecay (P : 𝓢(ℂ,ℂ)) : ℝ :=
  2 * (SchwartzMap.seminorm ℝ 4 0 P + SchwartzMap.seminorm ℝ 0 0 P)

theorem r11_spec_decay_nonneg (P : 𝓢(ℂ,ℂ)) : 0 ≤ r11SpecDecay P :=
  mul_nonneg (by norm_num) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))

theorem r11_spec_decay (P : 𝓢(ℂ,ℂ)) {t : ℝ} (ht : 0 ≤ t) :
    (1+t)^2 * ‖kuzRadialFromPlane (P : ℂ → ℂ) t‖ ≤ r11SpecDecay P := by
  let w : ℂ := (Real.sqrt t : ℂ)
  have h := SchwartzMap.norm_pow_mul_le_seminorm ℝ P 4 w
  have he : ‖w‖ ^ 4 = t^2 := by
    rw [show 4=2*2 by decide,pow_mul]
    simp [w,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt ht]
  rw [he] at h
  change (1+t)^2 * ‖P w‖ ≤ _
  unfold r11SpecDecay
  have h' := SchwartzMap.norm_le_seminorm ℝ P w
  nlinarith only [h,h',mul_nonneg (sq_nonneg (t-1)) (norm_nonneg (P w))]

theorem r11_spec_slice_le (P : 𝓢(ℂ,ℂ)) {d y v : ℝ} (hd : 0 ≤ d)
    (hy : 0 < y) (hv : 0 < v) (x : ℝ) :
    ‖r11DiagProfile P d y v x‖ ≤
      (r11SpecDecay P * (4/y)^2) * v^2 * (1 + (x/y)^2)⁻¹ := by
  let t := (x^2 + (y-v)^2)/(4*y*v)+d
  have ht : 0 ≤ t := by unfold t; positivity
  let B := 1 + (x/y)^2
  have hB : 1 ≤ B := le_add_of_nonneg_right (sq_nonneg _)
  have hpos : 0 < B := zero_lt_one.trans_le hB
  have hAB : B ≤ (4/y*v)*(1+t) := by
    unfold B t
    field_simp
    nlinarith only [sq_nonneg v,mul_nonneg hy.le hv.le,
      mul_nonneg (mul_nonneg hy.le hv.le) hd]
  have hC : B ≤ (4/y*v)^2 * (1+t)^2 := by
    rw [← mul_pow]
    nlinarith only [hAB,hB]
  rw [← div_eq_mul_inv,le_div_iff₀ hpos,mul_comm]
  refine (mul_le_mul_of_nonneg_right hC (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (r11_spec_decay P ht) (sq_nonneg (4/y*v))).trans_eq (by ring)

theorem r11_spec_mode_le (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ))
    (ε m : ℤ) {y : ℝ} (hy : 0 < y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, ‖r11SpecMode (r11SpecKernel P ε) m z y‖ ≤ C * z.im^2 := by
  let A := r11SpecDecay P * (4/y)^2
  let b (x : ℝ) := (1 + (x/y)^2)⁻¹
  have hb : Integrable b := integrable_inv_one_add_sq.comp_div hy.ne'
  have hA : 0 ≤ A := mul_nonneg (r11_spec_decay_nonneg P) (sq_nonneg _)
  refine ⟨A*(∫ x, b x),mul_nonneg hA (integral_nonneg (fun x => by unfold b; positivity)),fun z => ?_⟩
  rw [r11_spec_mode_eq P hp ε m z hy,norm_mul,cuspPhase_norm,one_mul]
  have H := hb.const_mul (A*z.im^2)
  refine (norm_integral_le_of_norm_le H ?_).trans_eq ?_
  · filter_upwards with x
    rw [norm_mul,cuspPhase_norm,mul_one]
    exact r11_spec_slice_le P (by split <;> norm_num) hy z.im_pos x
  · rw [integral_const_mul]
    ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11Decay

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set

def R11Decay (k : ℝ → ℂ) : Prop := ∃ C : ℝ, 0 ≤ C ∧
    ∀ x y : ℝ, ‖k (x^2 + y^2)‖ ≤ C * (1+x^2)⁻¹ * (1+y^2)⁻¹

theorem r11_decay (P : 𝓢(ℂ,ℂ)) (ε : ℤ) : R11Decay (r11SpecKernel P ε) := by
  refine ⟨r11SpecDecay P,r11_spec_decay_nonneg P,fun x y => ?_⟩
  let d : ℝ := if ε = 1 then 1 else 0
  have hd : 0 ≤ d := by unfold d; split <;> simp
  have h := r11_spec_decay P (show 0 ≤ x^2+y^2+d by positivity)
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans h
  rw [sq (1 + (x ^ 2 + y ^ 2 + d))] <;> gcongr <;> linarith [sq_nonneg x, sq_nonneg y]

theorem R11Decay.j {k : ℝ → ℂ} (h : R11Decay k) {f : ℝ → ℝ} (hf : ∀ t ≥ 0, 0 ≤ f t) :
    R11Decay (fun t => k t * r9J0 (f t)) := by
  obtain ⟨C,hC,hk⟩ := h
  refine ⟨C,hC,fun x y => ?_⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_r9J0_le_one (hf _ (by positivity)))).trans (hk x y)

theorem R11Decay.slice {k : ℝ → ℂ} (h : R11Decay k) (hk : Continuous k) (x : ℝ) :
    Integrable (fun y : ℝ => k (x^2+y^2)) := by
  obtain ⟨C,hC,hk'⟩ := h
  exact (integrable_inv_one_add_sq.const_mul (C*(1+x^2)⁻¹)).mono'
    (hk.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall (hk' x))

theorem R11Decay.plane {k : ℝ → ℂ} (h : R11Decay k) (hk : Continuous k) :
    Integrable (fun p : ℝ × ℝ => k (p.1^2+p.2^2)) ((volume : Measure ℝ).prod volume) := by
  obtain ⟨C,hC,hk'⟩ := h
  exact ((integrable_inv_one_add_sq.const_mul C).mul_prod integrable_inv_one_add_sq).mono'
    (hk.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun p => hk' p.1 p.2)

theorem r11_j_zero : r9J0 0 = 1 := by
  have h := r10_full_circle 0
  simp only [zero_mul,add_zero,Real.cos_zero,Complex.ofReal_one,setIntegral_const,
    Real.volume_real_Ioo_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos]),
    show Real.pi - -Real.pi = 2 * Real.pi by ring] at h
  exact (smul_right_injective ℂ (by positivity : 2 * Real.pi ≠ 0)) h.symm

theorem R11Decay.radial {k : ℝ → ℂ} (h : R11Decay k) (hk : Continuous k) :
    (∫ s : ℝ, ∫ w : ℝ, k (s ^ 2 + w ^ 2)) =
      (Real.pi : ℝ) • ∫ t in Ioi (0 : ℝ), k t := by
  simpa only [zero_mul,Real.cos_zero,Complex.ofReal_one,mul_one,r11_j_zero] using
    integral_kuzPlanarRadial_cosine_of_integrable (h.plane hk) le_rfl

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11OrbitalAngle

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson

open Complex MeasureTheory Set

noncomputable section

def kuzSign (sameSign : Bool) : ℝ := if sameSign then 1 else -1

def kuzOffset (sameSign : Bool) : ℝ := if sameSign then 1 else 0

def kuzOrbitalAngular (sameSign : Bool) (k : ℝ → ℂ) (L s v : ℝ) : ℂ :=
  ∫ θ in Ioo (-Real.pi / 2) (Real.pi / 2),
    k (s ^ 2 + ((v - v⁻¹) / 2) ^ 2) *
      (Real.cos (2 * Real.pi * L * (2 * s * Real.cos θ - (kuzSign sameSign * v + v⁻¹) * Real.sin θ)) : ℂ)

private theorem kuzOrbital_angle_radius (sameSign : Bool) {L : ℝ} (hL : 0 < L) (s w : ℝ) :
    Real.sqrt ((4 * Real.pi * L * s) ^ 2 +
      (-(2 * Real.pi * L) * (kuzSign sameSign * kuzPolarV w + (kuzPolarV w)⁻¹)) ^ 2) =
      4 * Real.pi * L * Real.sqrt (s ^ 2 + w ^ 2 + kuzOffset sameSign) := by
  have h : (4 * Real.pi * L * s) ^ 2 +
      (-(2 * Real.pi * L) * (kuzSign sameSign * kuzPolarV w + (kuzPolarV w)⁻¹)) ^ 2 =
      (4 * Real.pi * L) ^ 2 * (s ^ 2 + w ^ 2 + kuzOffset sameSign) := by
    cases sameSign
    · simp only [kuzSign, kuzOffset, Bool.false_eq_true, ↓reduceIte, neg_one_mul, add_zero]
      rw [show -kuzPolarV w + (kuzPolarV w)⁻¹ = -(kuzPolarV w - (kuzPolarV w)⁻¹) by ring,
        kuzPolarV_sub_inv]
      ring
    · simp only [kuzSign, kuzOffset, ↓reduceIte, one_mul, kuzPolarV_add_inv]
      linear_combination (4 * Real.pi * L) ^ 2 * (Real.sq_sqrt (show 0 ≤ w ^ 2 + 1 by positivity))
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 4 * Real.pi * L)]

theorem kuzOrbital_angular_radius_integral (sameSign : Bool) {k : ℝ → ℂ} (hk : Continuous k)
    (hCut : R11Decay k) {L : ℝ} (hL : 0 < L) (s : ℝ) :
    (∫ v in Ioi (0 : ℝ), kuzOrbitalAngular sameSign k L s v) =
      (Real.pi : ℝ) • ∫ w : ℝ,
        k (s ^ 2 + w ^ 2) * r9J0 (4 * Real.pi * L * Real.sqrt (s ^ 2 + w ^ 2 + kuzOffset sameSign)) := by
  let H (w : ℝ) :=
    k (s ^ 2 + w ^ 2) * r9J0 (4 * Real.pi * L * Real.sqrt (s ^ 2 + w ^ 2 + kuzOffset sameSign))
  have hH : Integrable H := by
    have hC : Continuous H := by
      dsimp only [H]
      exact (hk.comp (by fun_prop)).mul (continuous_r9J0.comp (by fun_prop))
    let f (t : ℝ) := 4 * Real.pi * L * Real.sqrt (t + kuzOffset sameSign)
    have hf : ∀ t ≥ 0, 0 ≤ f t := fun t _ => by unfold f; positivity
    have hInt := (hCut.j hf).slice (hk.mul (continuous_r9J0.comp (by unfold f; fun_prop))) s
    exact hInt
  have hEven : Function.Even H := by intro w; simp only [H, neg_sq]
  have hValue (w : ℝ) : kuzOrbitalAngular sameSign k L s (kuzPolarV w) = (Real.pi : ℝ) • H w := by
    unfold kuzOrbitalAngular
    rw [kuzPolarV_sub_inv, show 2 * w / 2 = w by ring, integral_const_mul]
    have hP (θ : ℝ) :
        2 * Real.pi * L * (2 * s * Real.cos θ - (kuzSign sameSign * kuzPolarV w + (kuzPolarV w)⁻¹) * Real.sin θ) =
          (4 * Real.pi * L * s) * Real.cos θ +
          (-(2 * Real.pi * L) * (kuzSign sameSign * kuzPolarV w + (kuzPolarV w)⁻¹)) * Real.sin θ := by ring
    simp_rw [hP]
    rw [integral_kuzAngular_halfCircle, kuzOrbital_angle_radius sameSign hL, mul_smul_comm]
  rw [integral_kuzPolarV_substitute]
  simp_rw [hValue, smul_comm _ (Real.pi : ℝ)]
  rw [integral_smul, integral_kuzPolarV_even hH hEven]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11HeightOrbital

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson

open Complex MeasureTheory Set

noncomputable section

def kuzHeightOrbitalRow (sameSign : Bool) (k : ℝ → ℂ) (L x y : ℝ) : ℂ :=
  let w : ℂ := -(L : ℂ) ^ 2 / ((x : ℂ) + (y : ℂ) * I)
  ∫ x' : ℝ, k (kuzRadialU w.re w.im x' y) *
    Complex.exp (((2 * Real.pi * ((-kuzSign sameSign) * x + x') : ℝ) : ℂ) * I)

private theorem integral_affine_real_pos (F : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x : ℝ, F x) = a • ∫ s : ℝ, F (a * s + b) := by
  let G (x : ℝ) := F (x + b)
  have hScale := Measure.integral_comp_mul_left G a
  have hShift : (∫ x : ℝ, G x) = ∫ x : ℝ, F x := integral_add_right_eq_self (μ := volume) F b
  rw [abs_of_pos (inv_pos.mpr ha), hShift] at hScale
  change (∫ s : ℝ, F (a * s + b)) = _ at hScale
  rw [hScale, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

theorem kuzHeightOrbitalRow_shifted (sameSign : Bool) (k : ℝ → ℂ)
    {L x y v : ℝ} (hL : 0 < L) (hy : 0 < y) (hv : 0 < v)
    (hRadius : x ^ 2 + y ^ 2 = L ^ 2 * v ^ 2) :
    kuzHeightOrbitalRow sameSign k L x y =
      (2 * y / v : ℝ) • ∫ s : ℝ,
        k (s ^ 2 + ((v - v⁻¹) / 2) ^ 2) *
          Complex.exp (((2 * Real.pi * ((-kuzSign sameSign) * x + (2 * s * y * v - x) / v ^ 2) : ℝ) : ℂ) * I) := by
  let w : ℂ := -(L : ℂ) ^ 2 / ((x : ℂ) + (y : ℂ) * I)
  let F (x' : ℝ) := k (kuzRadialU w.re w.im x' y) *
    Complex.exp (((2 * Real.pi * ((-kuzSign sameSign) * x + x') : ℝ) : ℂ) * I)
  have hAff (s : ℝ) : (2 * y / v) * s + (-x / v ^ 2) = (2 * s * y * v - x) / v ^ 2 := by
    field_simp [hv.ne']
    ring
  change (∫ x', F x') = _
  rw [integral_affine_real_pos F (by positivity : 0 < 2 * y / v) (-x / v ^ 2)]
  apply congrArg ((2 * y / v : ℝ) • ·)
  apply integral_congr_ae
  filter_upwards with s
  dsimp only [F, w]
  rw [hAff]
  have h := kuz_commonHeight_radial hL hy hv hRadius s
  dsimp only at h
  rw [h]

 
 
theorem kuzHeightOrbitalRow_polar (sameSign : Bool) (k : ℝ → ℂ) {L v θ : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hθ : 0 < Real.cos θ) :
    kuzHeightOrbitalRow sameSign k L (L * v * Real.sin θ) (L * v * Real.cos θ) =
      (2 * L * Real.cos θ : ℝ) • ∫ s : ℝ,
        k (s ^ 2 + ((v - v⁻¹) / 2) ^ 2) *
          Complex.exp (((2 * Real.pi * L * (2 * s * Real.cos θ -
            (kuzSign sameSign * v + v⁻¹) * Real.sin θ) : ℝ) : ℂ) * I) := by
  let x := L * v * Real.sin θ
  let y := L * v * Real.cos θ
  have hy : 0 < y := mul_pos (mul_pos hL hv) hθ
  have hRadius : x ^ 2 + y ^ 2 = L ^ 2 * v ^ 2 := by
    dsimp only [x, y]
    simp only [mul_pow]
    rw [← mul_add, Real.sin_sq_add_cos_sq, mul_one]
  have hScale : 2 * y / v = 2 * L * Real.cos θ := by
    dsimp only [y]
    field_simp [hv.ne']
  change kuzHeightOrbitalRow sameSign k L x y = _
  rw [kuzHeightOrbitalRow_shifted sameSign k hL hy hv hRadius, hScale]
  have hP (s : ℝ) : (-kuzSign sameSign) * x + (2 * s * y * v - x) / v ^ 2 =
      L * (2 * s * Real.cos θ - (kuzSign sameSign * v + v⁻¹) * Real.sin θ) :=
    kuz_polarPhase hv θ (kuzSign sameSign) s
  simp_rw [hP, mul_assoc]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11OrbitalSupport

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson

open Complex MeasureTheory Set

noncomputable section

def kuzOrbitalHeightCut (R : ℝ) : ℝ := 1 + 2 * Real.sqrt R

theorem kuzOrbitalHeightCut_pos (R : ℝ) : 0 < kuzOrbitalHeightCut R := by
  unfold kuzOrbitalHeightCut
  positivity

theorem kuzOrbitalHeightCut_mem {R v s : ℝ} (hv : 0 < v)
    (h : s ^ 2 + ((v - v⁻¹) / 2) ^ 2 ≤ R) :
    v ∈ Icc (kuzOrbitalHeightCut R)⁻¹ (kuzOrbitalHeightCut R) ∧
      s ∈ Icc (-Real.sqrt R) (Real.sqrt R) := by
  have h₁ : |s| ≤ Real.sqrt R := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((v - v⁻¹) / 2)])
  have h₂ : |(v - v⁻¹) / 2| ≤ Real.sqrt R := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])
  have h₃ : -2 * Real.sqrt R ≤ v - v⁻¹ ∧ v - v⁻¹ ≤ 2 * Real.sqrt R := by
    have hh := abs_le.mp h₂
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hCut : 1 ≤ kuzOrbitalHeightCut R := le_add_of_nonneg_right (by positivity)
  have hC := kuzOrbitalHeightCut_pos R
  refine ⟨?_, abs_le.mp h₁⟩
  rcases le_total 1 v with hV | hV
  · have hInv : v⁻¹ ≤ 1 := by simpa only [inv_one] using inv_anti₀ zero_lt_one hV
    have hInvCut : (kuzOrbitalHeightCut R)⁻¹ ≤ 1 := by
      simpa only [inv_one] using inv_anti₀ zero_lt_one hCut
    exact ⟨hInvCut.trans hV, by unfold kuzOrbitalHeightCut; linarith [h₃.2]⟩
  · have hInv : v⁻¹ ≤ kuzOrbitalHeightCut R := by unfold kuzOrbitalHeightCut; linarith [h₃.1]
    exact ⟨by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hv) hInv, hV.trans hCut⟩

def kuzOrbitalComplexIntegrand (sameSign : Bool) (k : ℝ → ℂ) (L s v θ : ℝ) : ℂ :=
  k (s ^ 2 + ((v - v⁻¹) / 2) ^ 2) *
    Complex.exp (((2 * Real.pi * L * (2 * s * Real.cos θ -
      (kuzSign sameSign * v + v⁻¹) * Real.sin θ) : ℝ) : ℂ) * I)

theorem kuzOrbitalComplexIntegrand_neg (sameSign : Bool) (k : ℝ → ℂ) (L s v θ : ℝ) :
    kuzOrbitalComplexIntegrand sameSign k L (-s) v (-θ) =
      k (s ^ 2 + ((v - v⁻¹) / 2) ^ 2) *
      Complex.exp (-(((2 * Real.pi * L * (2 * s * Real.cos θ -
        (kuzSign sameSign * v + v⁻¹) * Real.sin θ) : ℝ) : ℂ) * I)) := by
  unfold kuzOrbitalComplexIntegrand
  simp only [neg_sq, Real.cos_neg, Real.sin_neg, mul_neg]
  push_cast
  ring_nf

 
 
theorem kuzHeightOrbitalRow_polarJacobian (sameSign : Bool) (k : ℝ → ℂ) {L v phi : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hphi : phi ∈ Ioo (0 : ℝ) Real.pi) :
    (L * v : ℝ) • ((L * v * Real.sin phi)⁻¹ •
      kuzHeightOrbitalRow sameSign k L (L * v * Real.cos phi) (L * v * Real.sin phi)) =
      (2 * L : ℝ) • ∫ s : ℝ, kuzOrbitalComplexIntegrand sameSign k L s v (Real.pi / 2 - phi) := by
  let θ := Real.pi / 2 - phi
  have hp : 0 < Real.sin phi := Real.sin_pos_of_pos_of_lt_pi hphi.1 hphi.2
  have hCos : Real.cos θ = Real.sin phi := Real.cos_pi_div_two_sub phi
  have hSin : Real.sin θ = Real.cos phi := Real.sin_pi_div_two_sub phi
  have hθ : 0 < Real.cos θ := hCos ▸ hp
  rw [← hCos, ← hSin, kuzHeightOrbitalRow_polar sameSign k hL hv hθ, smul_smul, smul_smul]
  have hScale : (L * v) * (L * v * Real.cos θ)⁻¹ * (2 * L * Real.cos θ) = 2 * L := by
    field_simp [hL.ne', hv.ne', hθ.ne']
  rw [hScale]
  rfl

theorem integral_cuspPolar_quarterTurn (F : ℝ → ℂ) :
    (∫ phi in Ioo (0 : ℝ) Real.pi, F (Real.pi / 2 - phi)) =
      ∫ θ in Ioo (-Real.pi / 2) (Real.pi / 2), F θ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_comp_sub_left,
    show Real.pi / 2 - Real.pi = -Real.pi / 2 by ring, sub_zero,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]

theorem integrable_kuzOrbitalComplexIntegrand (sameSign : Bool) {k : ℝ → ℂ} (hk : Continuous k)
    (hCut : R11Decay k) (L : ℝ) :
    Integrable (fun p : ℝ × (ℝ × ℝ) => kuzOrbitalComplexIntegrand sameSign k L p.2.2 p.1 p.2.1)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod
        (((volume : Measure ℝ).restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).prod volume)) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let ν := (volume : Measure ℝ).restrict (Ioo (-Real.pi/2) (Real.pi/2))
  obtain ⟨C,hC,hk'⟩ := hCut
  have hθ : Integrable (fun _ : ℝ => (1:ℝ)) ν := by
    unfold ν; exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hV : Integrable (fun v : ℝ => 4 * C * (1 + v^2)⁻¹) μ :=
    (integrable_inv_one_add_sq.const_mul _).restrict
  refine (hV.mul_prod (hθ.mul_prod integrable_inv_one_add_sq)).mono' ?_ ?_
  · have hm : Measurable k := hk.measurable
    unfold kuzOrbitalComplexIntegrand
    exact (Measurable.mul (hm.comp (by fun_prop)) (Complex.continuous_exp.measurable.comp (by fun_prop))).aestronglyMeasurable
  filter_upwards with p
  obtain ⟨v,θ,x⟩ := p
  let w := (v-v⁻¹)/2
  have he : 1 + v^2 ≤ 4 * (1 + w^2) := by
    by_cases hv : v = 0
    · subst v; norm_num [w]
    have h : 4 * (1+w^2) = 2 + v^2 + (v⁻¹)^2 := by
      unfold w; field_simp; ring
    rw [h]; linarith [sq_nonneg v⁻¹]
  have hd : (1+w^2)⁻¹ ≤ 4 * (1 + v^2)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm]
    exact he
  simp only [kuzOrbitalComplexIntegrand,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,one_mul]
  refine (hk' x w).trans ?_
  exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ C * (1+x^2)⁻¹)).trans_eq (by ring)
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11HalfPolar

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson

open MeasureTheory Set

noncomputable section

def kuzHalfPolarDomain : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo (-Real.pi / 2) (Real.pi / 2)

def kuzPositiveHeightPlane : Set (ℝ × ℝ) := {p | 0 < p.2}

def kuzHalfPolar (L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (L * p.1 * Real.sin p.2, L * p.1 * Real.cos p.2)

private def kuzPolarAffine (L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (L * p.1, Real.pi / 2 - p.2)

private theorem kuzHalfPolar_eq (L : ℝ) (p : ℝ × ℝ) :
    kuzHalfPolar L p = dyadicClosureGlobalPolarCoord.symm (kuzPolarAffine L p) := by
  change _ = (L * p.1 * Real.cos (Real.pi / 2 - p.2), L * p.1 * Real.sin (Real.pi / 2 - p.2))
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  rfl

private theorem kuzPolarAffine_maps {L : ℝ} (hL : 0 < L) :
    MapsTo (kuzPolarAffine L) kuzHalfPolarDomain dyadicClosureGlobalPolarCoord.target := by
  intro p hp
  rw [dyadicClosureGlobalPolarCoordTarget]
  have hθ : p.2 ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := hp.2
  exact ⟨mul_pos hL hp.1, by
    change -Real.pi < Real.pi / 2 - p.2 ∧ Real.pi / 2 - p.2 < Real.pi
    exact ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩⟩

theorem kuzHalfPolar_injOn {L : ℝ} (hL : 0 < L) : InjOn (kuzHalfPolar L) kuzHalfPolarDomain := by
  intro p hp q hq he
  rw [kuzHalfPolar_eq, kuzHalfPolar_eq] at he
  have h := dyadicClosureGlobalPolarCoord.symm.injOn (kuzPolarAffine_maps hL hp) (kuzPolarAffine_maps hL hq) he
  apply Prod.ext
  · have h₁ : L * p.1 = L * q.1 := congrArg Prod.fst h
    exact mul_left_cancel₀ hL.ne' h₁
  · have h₂ : Real.pi / 2 - p.2 = Real.pi / 2 - q.2 := congrArg Prod.snd h
    linarith

theorem kuzHalfPolar_image {L : ℝ} (hL : 0 < L) : kuzHalfPolar L '' kuzHalfPolarDomain = kuzPositiveHeightPlane := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    have hθ : p.2 ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := hp.2
    change 0 < L * p.1 * Real.cos p.2
    exact mul_pos (mul_pos hL hp.1) (Real.cos_pos_of_mem_Ioo (by simpa only [neg_div] using hθ))
  · intro p hp
    have hp' : 0 < p.2 := hp
    have hpS : p ∈ dyadicClosureGlobalPolarCoord.source := by
      rw [dyadicClosureGlobalPolarCoordSource]
      exact Or.inr hp'.ne'
    let q := dyadicClosureGlobalPolarCoord p
    have hq : q ∈ dyadicClosureGlobalPolarCoord.target := dyadicClosureGlobalPolarCoord.map_source hpS
    rw [dyadicClosureGlobalPolarCoordTarget] at hq
    have hInv : dyadicClosureGlobalPolarCoord.symm q = p := dyadicClosureGlobalPolarCoord.left_inv hpS
    have hSin : 0 < Real.sin q.2 := by
      have hR : 0 < q.1 := hq.1
      have hEq : q.1 * Real.sin q.2 = p.2 := congrArg Prod.snd hInv
      exact pos_of_mul_pos_right (hEq ▸ hp') hR.le
    have hθ : 0 < q.2 := by
      by_contra! h
      exact hSin.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le h hq.2.1.le)
    let u := (q.1 / L, Real.pi / 2 - q.2)
    have hu : u ∈ kuzHalfPolarDomain := by
      have hu' : -Real.pi / 2 < Real.pi / 2 - q.2 ∧ Real.pi / 2 - q.2 < Real.pi / 2 :=
        ⟨by linarith [hq.2.2], by linarith⟩
      exact ⟨div_pos hq.1 hL, hu'⟩
    have hAffine : kuzPolarAffine L u = q := by
      apply Prod.ext
      · change L * (q.1 / L) = q.1
        field_simp [hL.ne']
      · change Real.pi / 2 - (Real.pi / 2 - q.2) = q.2
        ring
    exact ⟨u, hu, by rw [kuzHalfPolar_eq, hAffine, hInv]⟩

private def kuzPolarAffineD (L : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![L, 0; 0, -1]).toContinuousLinearMap

private theorem kuzPolarAffine_hasFDerivAt (L : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (kuzPolarAffine L) (kuzPolarAffineD L) p := by
  unfold kuzPolarAffineD
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul L).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_sub (Real.pi / 2))
  change HasFDerivAt (fun x : ℝ × ℝ => (L * x.1, Real.pi / 2 - x.2)) _ p
  convert h using 1
  apply ContinuousLinearMap.ext
  intro x
  apply Prod.ext <;> simp [ContinuousLinearMap.prod_apply]

def kuzHalfPolarD (L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (fderivPolarCoordSymm (kuzPolarAffine L p)).comp (kuzPolarAffineD L)

theorem kuzHalfPolar_hasFDerivAt (L : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (kuzHalfPolar L) (kuzHalfPolarD L p) p := by
  have h := (hasFDerivAt_polarCoord_symm (kuzPolarAffine L p)).comp p (kuzPolarAffine_hasFDerivAt L p)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (kuzHalfPolar_eq L))

theorem kuzHalfPolar_abs_det {L : ℝ} (hL : 0 < L) {p : ℝ × ℝ} (hp : p ∈ kuzHalfPolarDomain) :
    |(kuzHalfPolarD L p).det| = L ^ 2 * p.1 := by
  have hDet : (kuzPolarAffineD L).det = -L := by
    simp only [kuzPolarAffineD, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
    ring
  have hComp (A B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (A.comp B).det = A.det * B.det :=
    LinearMap.det_comp A.toLinearMap B.toLinearMap
  rw [kuzHalfPolarD, hComp, det_fderivPolarCoordSymm, hDet]
  change |(L * p.1) * -L| = _
  have hp₀ : 0 < p.1 := hp.1
  rw [abs_mul, abs_of_pos (mul_pos hL hp₀), abs_neg, abs_of_pos hL]
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11OrbitPlane

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
open Complex MeasureTheory Set
noncomputable section

theorem integral_kuzOrbitalAngular (sameSign : Bool) {k : ℝ → ℂ} (hk : Continuous k)
    (hCut : R11Decay k) {L : ℝ} (hL : 0 < L) :
    (∫ s : ℝ, ∫ v in Ioi (0 : ℝ), kuzOrbitalAngular sameSign k L s v) =
      (Real.pi ^ 2 : ℝ) • ∫ r in Ioi (0 : ℝ),
        k r * r9J0 (4 * Real.pi * L * Real.sqrt (r + kuzOffset sameSign)) := by
  let H (r : ℝ) := k r * r9J0 (4 * Real.pi * L * Real.sqrt (r + kuzOffset sameSign))
  have hC : Continuous H := hk.mul (continuous_r9J0.comp (by fun_prop))
  have hD : R11Decay H := hCut.j (f:=fun t => 4 * Real.pi * L * Real.sqrt (t + kuzOffset sameSign))
    (fun t _ => by positivity)
  simp_rw [kuzOrbital_angular_radius_integral sameSign hk hCut hL]
  change (∫ s : ℝ, (Real.pi : ℝ) • ∫ w : ℝ, H (s ^ 2 + w ^ 2)) = _
  rw [integral_smul, hD.radial hC, smul_smul, ← pow_two]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11OrbitalReflection

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson

open Complex Filter MeasureTheory Set

noncomputable section

def kuzOrbitalCosineIntegrand (sameSign : Bool) (k : ℝ → ℂ) (L s v θ : ℝ) : ℂ :=
  k (s ^ 2 + ((v - v⁻¹) / 2) ^ 2) *
    (Real.cos (2 * Real.pi * L * (2 * s * Real.cos θ -
      (kuzSign sameSign * v + v⁻¹) * Real.sin θ)) : ℂ)

private theorem kuzOrbitalComplex_reflect (sameSign : Bool) (k : ℝ → ℂ) (L s v θ : ℝ) :
    kuzOrbitalComplexIntegrand sameSign k L (-s) v (-θ) = kuzOrbitalComplexIntegrand sameSign k (-L) s v θ := by
  rw [kuzOrbitalComplexIntegrand_neg, kuzOrbitalComplexIntegrand]
  push_cast
  ring_nf

private theorem kuzOrbitalComplex_sum (sameSign : Bool) (k : ℝ → ℂ) (L s v θ : ℝ) :
    kuzOrbitalComplexIntegrand sameSign k L s v θ + kuzOrbitalComplexIntegrand sameSign k (-L) s v θ =
      (2 : ℂ) * kuzOrbitalCosineIntegrand sameSign k L s v θ := by
  unfold kuzOrbitalComplexIntegrand kuzOrbitalCosineIntegrand
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

private theorem integral_neg_halfCircle (F : ℝ → ℂ) :
    (∫ θ in Ioo (-Real.pi / 2) (Real.pi / 2), F (-θ)) =
      ∫ θ in Ioo (-Real.pi / 2) (Real.pi / 2), F θ := by
  have hLe : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hLe,
    intervalIntegral.integral_comp_neg,
    show -(Real.pi / 2) = -Real.pi / 2 by ring,
    show -(-Real.pi / 2) = Real.pi / 2 by ring,
    intervalIntegral.integral_of_le hLe, integral_Ioc_eq_integral_Ioo]

theorem integral_kuzOrbitalComplex_cosine (sameSign : Bool) {k : ℝ → ℂ} (hk : Continuous k)
    (hCut : R11Decay k) (L : ℝ) :
    (∫ v in Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi / 2) (Real.pi / 2), ∫ s : ℝ,
      kuzOrbitalComplexIntegrand sameSign k L s v θ) =
      ∫ v in Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi / 2) (Real.pi / 2), ∫ s : ℝ,
        kuzOrbitalCosineIntegrand sameSign k L s v θ := by
  let P := Ioo (-Real.pi / 2) (Real.pi / 2)
  let μ := (volume : Measure ℝ).restrict P
  have h1 := integrable_kuzOrbitalComplexIntegrand sameSign hk hCut L
  have h2 := integrable_kuzOrbitalComplexIntegrand sameSign hk hCut (-L)
  apply integral_congr_ae
  filter_upwards [h1.prod_right_ae, h2.prod_right_ae] with v hv hv'
  let G (p : ℝ × ℝ) := kuzOrbitalComplexIntegrand sameSign k L p.2 v p.1
  let U (p : ℝ × ℝ) := kuzOrbitalComplexIntegrand sameSign k (-L) p.2 v p.1
  let V (p : ℝ × ℝ) := kuzOrbitalCosineIntegrand sameSign k L p.2 v p.1
  change Integrable G (μ.prod volume) at hv
  change Integrable U (μ.prod volume) at hv'
  have hVU : V = fun p => (2 : ℂ)⁻¹ * (G p + U p) := by
    funext p
    dsimp only [G, U]
    rw [kuzOrbitalComplex_sum]
    change _ = (2 : ℂ)⁻¹ * (2 * V p)
    ring
  have hV : Integrable V (μ.prod volume) := by rw [hVU]; exact (hv.add hv').const_mul _
  have hU : (∫ p, U p ∂μ.prod volume) = ∫ p, G p ∂μ.prod volume := by
    rw [integral_prod _ hv', integral_prod _ hv]
    have hRow (θ : ℝ) : (∫ s : ℝ, U (θ, s)) = ∫ s : ℝ, G (-θ, s) := by
      calc
        _ = ∫ s : ℝ, G (-θ, -s) := by simp_rw [G, U, kuzOrbitalComplex_reflect]
        _ = _ := integral_neg_eq_self (fun s : ℝ => G (-θ, s)) volume
    simp_rw [hRow]
    exact integral_neg_halfCircle (fun θ => ∫ s : ℝ, G (θ, s))
  change (∫ θ, (∫ s : ℝ, G (θ, s)) ∂μ) = ∫ θ, (∫ s : ℝ, V (θ, s)) ∂μ
  rw [integral_integral hv, integral_integral hV, hVU, integral_const_mul, integral_add hv hv', hU]
  ring

private theorem integral_three_cycle {μ ν τ : Measure ℝ} [SFinite μ] [SFinite ν] [SFinite τ]
    {F : ℝ → ℝ → ℝ → ℂ}
    (hF : Integrable (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2) (μ.prod (ν.prod τ))) :
    (∫ x, (∫ y, (∫ z, F x y z ∂τ) ∂ν) ∂μ) = ∫ z, (∫ x, (∫ y, F x y z ∂ν) ∂μ) ∂τ := by
  let G (p : ℝ × (ℝ × ℝ)) := F p.1 p.2.1 p.2.2
  let H (p : (ℝ × ℝ) × ℝ) := F p.1.1 p.1.2 p.2
  have hAssoc := measurePreserving_prodAssoc μ ν τ
  have hHI : Integrable H ((μ.prod ν).prod τ) := hAssoc.integrable_comp_of_integrable hF
  calc
    _ = ∫ p, G p ∂μ.prod (ν.prod τ) := by
      rw [integral_prod G hF]
      apply integral_congr_ae
      filter_upwards [hF.prod_right_ae] with x hx
      exact (integral_prod _ hx).symm
    _ = ∫ p, H p ∂(μ.prod ν).prod τ := (hAssoc.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding G).symm
    _ = ∫ z, (∫ p, H (p, z) ∂μ.prod ν) ∂τ := integral_prod_symm H hHI
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hHI.prod_left_ae] with z hz
      exact integral_prod _ hz

 
 
theorem integral_kuzOrbitalComplex_j0 (sameSign : Bool) {k : ℝ → ℂ} (hk : Continuous k)
    (hCut : R11Decay k) {L : ℝ} (hL : 0 < L) :
    (∫ v in Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi / 2) (Real.pi / 2), ∫ s : ℝ,
      kuzOrbitalComplexIntegrand sameSign k L s v θ) =
      (Real.pi ^ 2 : ℝ) • ∫ r in Ioi (0 : ℝ),
        k r * r9J0 (4 * Real.pi * L * Real.sqrt (r + kuzOffset sameSign)) := by
  rw [integral_kuzOrbitalComplex_cosine sameSign hk hCut L]
  have h1 := integrable_kuzOrbitalComplexIntegrand sameSign hk hCut L
  have h2 := integrable_kuzOrbitalComplexIntegrand sameSign hk hCut (-L)
  have h : Integrable (fun p : ℝ × (ℝ × ℝ) =>
      kuzOrbitalCosineIntegrand sameSign k L p.2.2 p.1 p.2.1)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod
        (((volume : Measure ℝ).restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).prod volume)) := by
    apply ((h1.add h2).const_mul (2 : ℂ)⁻¹).congr
    filter_upwards [] with p
    change (2 : ℂ)⁻¹ * (kuzOrbitalComplexIntegrand sameSign k L _ _ _ +
      kuzOrbitalComplexIntegrand sameSign k (-L) _ _ _) = _
    rw [kuzOrbitalComplex_sum]
    ring
  rw [integral_three_cycle h]
  exact integral_kuzOrbitalAngular sameSign hk hCut hL

end
end Goldbach.Dyadic2k.HighModulus
end

