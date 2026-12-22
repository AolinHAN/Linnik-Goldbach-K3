import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part044


/- Source module R13LocalSupports

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {N : ℕ}

def r13Support (v : R8Factors N) : Finset (R8Good N) := v.val.image Prod.fst

def r13Pack (S : Finset (R8Good N)) (d : S → ℕ) : R8Factors N := by
  refine ⟨univ.image fun i : S => (i.val,d i),?_⟩
  intro i hi j hj he
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  obtain ⟨y,_,rfl⟩ := mem_image.mp hj
  have h : x = y := Subtype.ext (Subtype.ext he)
  rw [h]

theorem r13_pack_member (S : Finset (R8Good N)) (d : S → ℕ) (i : S) :
    (i.val,d i) ∈ (r13Pack S d).val := mem_image_of_mem _ (mem_univ i)

theorem r13_support_pack (S : Finset (R8Good N)) (d : S → ℕ) :
    r13Support (r13Pack S d) = S := by
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact x.property
  · intro hp
    exact mem_image_of_mem Prod.fst (r13_pack_member S d ⟨p,hp⟩)

theorem r13_pack_bijective (S : Finset (R8Good N)) :
    Function.Bijective (fun d : S → ℕ =>
      (⟨r13Pack S d,r13_support_pack S d⟩ : ↥(r13Support ⁻¹' {S}))) := by
  constructor
  · intro d e h
    have he : r13Pack S d = r13Pack S e := congrArg Subtype.val h
    funext i
    have hd := r13_pack_member S d i
    rw [he] at hd
    exact congrArg Prod.snd ((r13Pack S e).property hd (r13_pack_member S e i) rfl)
  · intro v
    have hv : r13Support v.val = S := v.property
    have hm (i : S) : ∃ n, (i.val,n) ∈ v.val.val := by
      have hi := (show S ⊆ r13Support v.val from hv.ge) i.property
      obtain ⟨⟨j,n⟩,hj,he⟩ := mem_image.mp hi
      exact ⟨n,by simpa only [show i.val = j from he.symm] using hj⟩
    choose d hd using hm
    refine ⟨d,Subtype.ext (Subtype.ext ?_)⟩
    change (r13Pack S d).val = v.val.val
    apply Subset.antisymm
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact hd _
    intro j hj
    have hs : j.1 ∈ S := hv ▸ mem_image_of_mem Prod.fst hj
    let i : S := ⟨j.1,hs⟩
    have he : (i.val,d i) = j := v.val.property (hd i) hj rfl
    exact he ▸ r13_pack_member S d i

theorem r13_pack_prod (S : Finset (R8Good N)) (d : S → ℕ) (f : R8Good N → ℕ → ℂ) :
    (∏ i ∈ (r13Pack S d).val, f i.1 i.2) = ∏ i : S, f i.val (d i) := by
  rw [r13Pack,Finset.prod_image]
  exact fun i _ j _ h => Subtype.ext (congrArg Prod.fst h)

theorem r13_prod_support (f : R8Good N → ℕ → ℂ) (g : R8Good N → ℂ)
    (h : ∀ p, HasSum (f p) (g p)) (S : Finset (R8Good N)) :
    (∑' v : ↥(r13Support ⁻¹' {S}), ∏ i ∈ v.val.val, f i.1 i.2) = ∏ p ∈ S, g p := by
  let e := Equiv.ofBijective _ (r13_pack_bijective S)
  rw [← e.tsum_eq]
  change (∑' d : S → ℕ, ∏ i ∈ (r13Pack S d).val, f i.1 i.2) = _
  simp_rw [r13_pack_prod]
  rw [(r13_has_sum_pi (f := fun i : S => f i.val) (g := fun i => g i.val)
    (fun i => h i.val)).tsum_eq,prod_coe_sort]

theorem r13_has_prod (f : R8Good N → ℕ → ℂ) (g : R8Good N → ℂ)
    (h : ∀ p, HasSum (f p) (g p)) {z : ℂ}
    (hs : HasSum (fun v : R8Factors N => ∏ i ∈ v.val, f i.1 i.2) z) :
    HasProd (fun p => 1 + g p) z := by
  apply hasProd_one_add_of_hasSum_prod
  exact (hs.tsum_fiberwise r13Support).congr_fun (fun S => (r13_prod_support f g h S).symm)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13LocalEuler

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {N q : ℕ} {B : ℝ} {s : ℂ} {a : ℕ → R8Pair → ℂ}

def R13Polynomial (N : ℕ) (a : ℕ → R8Pair → ℂ) (B : ℝ) : Prop :=
  ∀ p : R8Good N, ∀ i, ‖a p.1 i‖ ≤ (p.1:ℝ)^B

def r13Factor (a : ℕ → R8Pair → ℂ) (χ : DirichletCharacter ℂ q) (s : ℂ) (p : R8Good N) :=
  ∏ i, (1-a p.1 i*(χ p.1*r9Exp p.1 (-s)))⁻¹

theorem r13_scale (a : R8Pair → ℂ) (z : ℂ) (l : ℕ) :
    r8Coeff (fun i => a i*z) l = r8Coeff a l * z^l := by
  rw [r8Coeff,r8Coeff,sum_mul]
  exact sum_congr rfl fun d hd => by
    simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,(mem_piAntidiag.mp hd).1]

theorem R13Polynomial.prime_summable (h : R13Polynomial N a B)
    {σ : ℝ} (hσ : B+1 < σ) :
    Summable (fun z : R8Good N × ℕ => ‖r8Coeff (a z.1.1) (z.2+1)‖ / ((z.1.1:ℝ)^σ)^(z.2+1)) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _
    (r8_tempered_summable N 25 (show 1 < σ-B by linarith))
  rintro ⟨p,j⟩
  have hp : 0 < (p.1:ℝ) := by exact_mod_cast p.2.1.pos
  let z : ℂ := (((p.1:ℝ)^B:ℝ):ℂ)⁻¹
  have hz : ‖z‖ = ((p.1:ℝ)^B)⁻¹ := by
    unfold z; rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hh : ∀ i, ‖a p.1 i*z‖ ≤ 1 := by
    intro i
    rw [norm_mul,hz,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact h p i
  have hl := r8_coeff_unit hh (j+1)
  rw [r13_scale,norm_mul,norm_pow,hz,inv_pow,← div_eq_mul_inv,
    Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] at hl
  refine le_trans ?_ (div_le_div_of_nonneg_right hl (by positivity :
    0 ≤ ((p.1:ℝ)^(σ-B))^(j+1)))
  rw [Real.rpow_sub hp,div_pow]
  exact le_of_eq (by field_simp)

theorem R13Polynomial.summable (h : R13Polynomial N a B)
    {σ : ℝ} (hσ : B+1 < σ) :
    Summable (fun v : R8Factors N => ‖r8Dirichlet a v‖ / (r8Number v:ℝ)^σ) := by
  have hh := (r8_factor_summable (fun _ => by positivity) (h.prime_summable hσ)).subtype
    (fun v => Set.InjOn (fun i : R8Good N × ℕ => i.1.1) (v : Finset (R8Good N × ℕ)))
  refine hh.congr fun v => ?_
  simp only [Function.comp_apply,r8Dirichlet,r8Number,norm_prod,prod_div_distrib,Nat.cast_prod,Nat.cast_pow]
  rw [← Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [← Real.rpow_mul_natCast (by positivity),mul_comm,Real.rpow_natCast_mul (by positivity)]

theorem R13Polynomial.local_sum (h : R13Polynomial N a B) (χ : DirichletCharacter ℂ q)
    (hs : B+1 < s.re) (p : R8Good N) :
    HasSum (fun j : ℕ => r8Coeff (a p.1) (j+1) * (χ p.1*r9Exp p.1 (-s))^(j+1))
      (r13Factor a χ s p - 1) := by
  have hp : (1:ℝ) < p.1 := by exact_mod_cast p.2.1.one_lt
  have he (i : R8Pair) : ‖a p.1 i*(χ p.1*r9Exp p.1 (-s))‖ < 1 := by
    rw [norm_mul,norm_mul,r9_exp_norm p.2.1.pos,Complex.neg_re]
    refine lt_of_le_of_lt (mul_le_mul (h p i)
      (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)) (by positivity) (by positivity)) ?_
    rw [← Real.rpow_add (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
  have hl := (hasSum_nat_add_iff' 1).mpr (r13_local_prod (a p.1) _ he)
  have ho : r8Coeff (a p.1) 0 = 1 := r10_hom_zero _
  simpa only [r13Factor,Finset.sum_range_one,ho,pow_zero,mul_one] using hl

theorem r13_exp_number (v : R8Factors N) (s : ℂ) :
    r9Exp (r8Number v) s = ∏ i ∈ v.val, r9Exp i.1.1 s ^ (i.2+1) := by
  have hp (i : R8Good N × ℕ) (_ : i ∈ v.val) : (i.1.1:ℝ)^(i.2+1) ≠ 0 := by
    have := i.1.2.1.pos
    positivity
  rw [r9Exp,r8Number,Nat.cast_prod]
  simp_rw [Nat.cast_pow]
  rw [Real.log_prod hp,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  apply prod_congr rfl
  intro i _
  rw [Real.log_pow,Complex.ofReal_mul,Complex.ofReal_natCast,r9Exp,← Complex.exp_nat_mul,mul_assoc]

theorem r13_term_prod (a : ℕ → R8Pair → ℂ) (χ : DirichletCharacter ℂ q)
    (s : ℂ) (v : R8Factors N) : r9LTerm a χ s v =
      ∏ i ∈ v.val, r8Coeff (a i.1.1) (i.2+1) * (χ i.1.1*r9Exp i.1.1 (-s))^(i.2+1) := by
  rw [r9LTerm,r13_exp_number,r8Dirichlet,r8Number,Nat.cast_prod,map_prod]
  simp only [Nat.cast_pow,map_pow,mul_pow,prod_mul_distrib]
  ring

theorem R13Polynomial.product (h : R13Polynomial N a B) (χ : DirichletCharacter ℂ q)
    (hs : B+1 < s.re) :
    HasProd (r13Factor (N := N) a χ s) (r9L N a χ s) := by
  have hu : Summable (fun v : R8Factors N => r9LTerm a χ s v) := by
    apply Summable.of_norm_bounded (h.summable hs)
    intro v
    simpa only [show r9Line s.re s.im = s from Complex.re_add_im _] using
      r9_term_norm a χ s.re s.im v
  refine (r13_has_prod _ _ (h.local_sum χ hs) (hu.hasSum.congr_fun
    (fun v => (r13_term_prod a χ s v).symm))).congr_fun (fun p => ?_)
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13LocalTame

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open Complex
open scoped Classical

variable {N : ℕ} {a : ℕ → R8Pair → ℂ} {s : ℂ} {B : ℝ}

def r13Calm (a : ℕ → R8Pair → ℂ) (p : ℕ) :=
  if ∀ i, ‖a p i‖ ≤ 1 then a p else 0

def r13Positive (a : ℕ → R8Pair → ℂ) (p : ℕ) :=
  if ∀ i, ‖a p i‖ ≤ 1 then 0 else a p

theorem r13_calm_bound (a : ℕ → R8Pair → ℂ) (p : ℕ) (i : R8Pair) :
    ‖r13Calm a p i‖ ≤ 1 := by
  unfold r13Calm
  split
  · exact ‹∀ i, ‖a p i‖ ≤ 1› i
  · simp

theorem R13Polynomial.positive (h : R13Polynomial N a B) :
    R13Polynomial N (r13Positive a) B := by
  intro p i
  unfold r13Positive
  split
  · simp only [Pi.zero_apply,norm_zero]; positivity
  exact h p i

def r13RootInverse (N : ℕ) (a : ℕ → R8Pair → ℂ) (i : R8Pair) (s : ℂ) :=
  ∏' p : R8Good N, (1-r13Calm a p.1 i*r9Exp p.1 (-s))

def r13CalmInverse (N : ℕ) (a : ℕ → R8Pair → ℂ) (s : ℂ) :=
  ∏ i, r13RootInverse N a i s

theorem r13_root_local (N : ℕ) (a : ℕ → R8Pair → ℂ) (i : R8Pair) {u : ℝ} (hu : 1 < u) :
    HasProdLocallyUniformlyOn
      (fun (p : R8Good N) (s : ℂ) => 1-r13Calm a p.1 i*r9Exp p.1 (-s))
      (r13RootInverse N a i) {s : ℂ | u < s.re} := by
  have ht : Summable (fun p : R8Good N => 1 / (p.val:ℝ)^u) :=
    (Real.summable_one_div_nat_rpow.mpr hu).subtype _
  simp only [sub_eq_add_neg]
  refine Summable.hasProdLocallyUniformlyOn_one_add
    (isOpen_lt continuous_const continuous_re) ht (Eventually.of_forall ?_) ?_
  · intro p s hs
    have hp : 1 ≤ (p.1:ℝ) := by exact_mod_cast p.2.1.pos
    rw [norm_neg,norm_mul,r9_exp_norm p.2.1.pos,neg_re,one_div,← Real.rpow_neg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (r13_calm_bound _ _ _)).trans
      (Real.rpow_le_rpow_of_exponent_le hp (neg_le_neg (le_of_lt hs)))
  · intro p
    unfold r9Exp
    fun_prop

theorem r13_calm_diff (N : ℕ) (a : ℕ → R8Pair → ℂ) :
    DifferentiableOn ℂ (r13CalmInverse N a) {s : ℂ | 1 < s.re} := by
  apply DifferentiableOn.fun_finsetProd
  intro i _ s hs
  obtain ⟨u,hu,hu'⟩ := exists_between (show 1 < s.re from hs)
  have ho : IsOpen {z : ℂ | u < z.re} := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ (r13RootInverse N a i) {z : ℂ | u < z.re} := by
    apply (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
      (r13_root_local N a i hu)).differentiableOn _ ho
    apply Eventually.of_forall
    intro S
    apply DifferentiableOn.fun_finsetProd
    intro p _
    unfold r9Exp
    fun_prop
  exact (hd.differentiableAt (ho.mem_nhds hu')).differentiableWithinAt

theorem r13_calm_product (N : ℕ) (a : ℕ → R8Pair → ℂ) (hs : 1 < s.re) :
    HasProd (fun p : R8Good N => ∏ i, (1-r13Calm a p.1 i*r9Exp p.1 (-s)))
      (r13CalmInverse N a s) := by
  classical
  obtain ⟨u,hu,hu'⟩ := exists_between hs
  unfold r13CalmInverse
  generalize (univ : Finset R8Pair) = S
  induction S using Finset.induction with
  | empty => simp
  | insert i S hi ih =>
    simp only [prod_insert hi]
    exact ((r13_root_local N a i hu).hasProd hu').mul ih

theorem r13_one (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 :=
  congrFun DirichletCharacter.modOne_eq_one n

theorem r13_remove (a : ℕ → R8Pair → ℂ) (hs : 1 < s.re) (p : R8Good N) :
    r13Factor (r13Positive a) (1 : DirichletCharacter ℂ 1) s p =
      r13Factor a (1 : DirichletCharacter ℂ 1) s p *
        ∏ i, (1-r13Calm a p.1 i*r9Exp p.1 (-s)) := by
  simp only [r13Factor,r13_one,one_mul,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : ∀ i, ‖a p.1 i‖ ≤ 1
  · have hp : (1:ℝ) < p.1 := by exact_mod_cast p.2.1.one_lt
    have he : ‖a p.1 i*r9Exp p.1 (-s)‖ < 1 := by
      rw [norm_mul,r9_exp_norm p.2.1.pos,neg_re]
      exact (mul_le_of_le_one_left (by positivity) (h i)).trans_lt
        (Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith))
    have hn : 1-a p.1 i*r9Exp p.1 (-s) ≠ 0 := by
      intro he'
      rw [← sub_eq_zero.mp he',norm_one] at he
      exact lt_irrefl _ he
    simp [r13Positive,r13Calm,h,inv_mul_cancel₀ hn]
  rw [r13Positive,r13Calm,if_neg h,if_neg h]
  simp

def R13Continuation (N : ℕ) (a : ℕ → R8Pair → ℂ) : Prop :=
  ∃ (c : ℝ) (F : ℂ → ℂ), DifferentiableOn ℂ F {s : ℂ | 1 < s.re} ∧
    ∀ s : ℂ, c < s.re →
      HasProd (r13Factor (N := N) a (1 : DirichletCharacter ℂ 1) s) (F s)

theorem R13Continuation.positive (h : R13Continuation N a) : R13Continuation N (r13Positive a) := by
  obtain ⟨c,F,hf,he⟩ := h
  refine ⟨max c 1,_,hf.mul (r13_calm_diff N a),?_⟩
  intro s hs
  exact ((he s (max_lt_iff.mp hs).1).mul (r13_calm_product N a (max_lt_iff.mp hs).2)).congr_fun
    (r13_remove a (max_lt_iff.mp hs).2)

theorem R13Continuation.out (h : R13Continuation N a) (hb : R13Polynomial N a B) :
    R10HalfPlane N a := by
  obtain ⟨c,F,hf,he⟩ := h
  refine ⟨max c (B+1),F,hf,?_⟩
  intro s hs
  let χ := (1 : DirichletCharacter ℂ 1)
  have hσ := (max_lt_iff.mp hs).2
  have hu : Summable (fun v : R8Factors N => r9LTerm a χ s v) := by
    apply Summable.of_norm_bounded (hb.summable hσ)
    intro v
    simpa only [show r9Line s.re s.im = s from Complex.re_add_im _] using
      r9_term_norm a χ s.re s.im v
  rw [(he _ (max_lt_iff.mp hs).1).unique (hb.product χ hσ)]
  exact hu.hasSum.congr_fun fun _ => by simp only [r9LTerm,χ,r13_one,one_mul]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13LocalPositive

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped Classical

variable {N : ℕ} {a : ℕ → R8Pair → ℂ} {B : ℝ}

def R13Dichotomy (N : ℕ) (a : ℕ → R8Pair → ℂ) : Prop :=
  ∀ p : R8Good N, (∀ i, ‖a p.val i‖ ≤ 1) ∨ R8Positive (a p.val)

theorem R13Dichotomy.positive (h : R13Dichotomy N a) (p : R8Good N) :
    R8Positive (r13Positive a p.val) := by
  unfold r13Positive
  split
  · intro i; simp
  · exact (h p).resolve_left (by assumption)

theorem r13_coeff_positive {x : R8Pair → ℂ} (hx : R8Positive x) (k : ℕ) :
    r8Coeff x k = (‖r8Coeff x k‖:ℂ) := by
  rw [hx.coeff,r8Coeff,Complex.ofReal_sum]
  apply sum_congr rfl
  intro d _
  rw [Complex.ofReal_prod]
  exact prod_congr rfl fun i _ => by rw [Complex.ofReal_pow,← hx i]

theorem R13Dichotomy.global (h : R13Dichotomy N a) (v : R8Factors N) :
    r8Dirichlet (r13Positive a) v = (‖r8Dirichlet (r13Positive a) v‖:ℂ) := by
  rw [r8Dirichlet,norm_prod,Complex.ofReal_prod]
  exact prod_congr rfl fun i _ => r13_coeff_positive (h.positive i.1) _

theorem R13Continuation.absolute (h : R13Continuation N a)
    (hb : R13Polynomial N a B) (hd : R13Dichotomy N a) : R8Absolute N a := by
  have hp := (h.positive.out hb.positive).to_absolute hd.global
  intro σ hs
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _
    ((r8_tempered_summable N 25 hs).add (hp σ hs))
  rintro ⟨p,j⟩
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold r13Positive
  split
  · apply le_add_of_le_of_nonneg _ (norm_nonneg _)
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using
      r8_coeff_unit (show ∀ i, ‖a p.val i‖ ≤ 1 by assumption) (j+1)
  exact le_add_of_nonneg_left (by positivity)

def r13Square (α β : ℕ → ℂ) (p : ℕ) :=
  r8Second univ (r8Fourth (α p) (β p))

theorem r13_dichotomy {α β : ℕ → ℂ}
    (hd : ∀ p : R8Good N, α p.val * β p.val = 1)
    (hr : ∀ p : R8Good N, conj (α p.val+β p.val) = α p.val+β p.val) :
    R13Dichotomy N (r13Square α β) := by
  intro p
  rcases r8_fourth_cases (hd p) (hr p) with ⟨ha,hb⟩|h
  · left
    intro i
    refine (r8_second_le _ _ _).trans ?_
    simp [r8Rankin,r8_fourth_unit ha hb]
  exact Or.inr (h.second _)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13LocalGap

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open Complex
open scoped Topology

theorem r13_product_lower {ι : Type} {f : ι → ℂ} {z : ℂ} (h : HasProd f z) (hz : z ≠ 0) :
    ∀ᶠ i in cofinite, 1/4 < ‖f i‖ := by
  classical
  have ht : Tendsto (fun S : Finset ι => ‖∏ i ∈ S, f i‖) atTop (𝓝 ‖z‖) :=
    (show Tendsto (fun S : Finset ι => ∏ i ∈ S, f i) atTop (𝓝 z) from h).norm
  have hp := norm_pos_iff.mpr hz
  obtain ⟨S,hS⟩ := eventually_atTop.mp (ht.eventually
    (Ioo_mem_nhds (show ‖z‖/2 < ‖z‖ by linarith) (show ‖z‖ < 2*‖z‖ by linarith)))
  refine eventually_cofinite.mpr (S.finite_toSet.subset ?_)
  intro i hi
  by_contra hn
  have ht' := (hS (insert i S) (subset_insert _ _)).1
  rw [prod_insert (show i ∉ S from hn),norm_mul] at ht'
  have hu := (hS S (le_refl _)).2
  have hf : ‖f i‖ ≤ 1/4 := le_of_not_gt hi
  nlinarith [norm_nonneg (∏ j ∈ S, f j)]

theorem r13_separated {p : ℕ} (hp : 2 ≤ p) {x y : ℝ} (hxy : x+3 ≤ y) :
    4*(p:ℝ)^x < (p:ℝ)^y := by
  have hu : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hm : (4:ℝ) < (p:ℝ)^(3:ℝ) := by
    rw [show (p:ℝ)^(3:ℝ) = (p:ℝ)^3 by norm_cast]
    exact lt_of_lt_of_le (by norm_num : (4:ℝ) < 2^3)
      (pow_le_pow_left₀ (by norm_num) hu 3)
  refine lt_of_lt_of_le ?_
    (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (p:ℝ) by linarith) hxy)
  rw [Real.rpow_add (by positivity),mul_comm]
  exact mul_lt_mul_of_pos_left hm (by positivity)

theorem r13_gap {p : ℕ} (hp : 2 ≤ p) (a : R8Pair → ℂ) (X : ℝ) (u : Fin 26 → ℝ)
    (hu : ∀ j, X + 4*(j.val:ℝ) ≤ u j ∧ u j ≤ X + 4*(j.val:ℝ) + 1) :
    ∃ j, ∀ i, ‖a i‖ ≤ (p:ℝ)^(u j)/2 ∨ 2*(p:ℝ)^(u j) ≤ ‖a i‖ := by
  by_contra! h
  choose g hg hg' using h
  obtain ⟨j,k,hne,hgk⟩ := Fintype.exists_ne_map_eq_of_card_lt g
    (by simp [R8Pair])
  have hm (j k : Fin 26) (hjk : j < k) (he : g j = g k) : False := by
    have hi : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast (show j.val+1 ≤ k.val from hjk)
    have hs := r13_separated hp (show u j + 3 ≤ u k by linarith [(hu j).2,(hu k).1])
    have hh := hg' j
    rw [he] at hh
    linarith [hg k]
  rcases lt_or_gt_of_ne hne with hj|hj
  · exact hm _ _ hj hgk
  exact hm _ _ hj hgk.symm

theorem r13_large_denominator {a : R8Pair → ℂ} {w : ℂ}
    (h : ∀ i, ‖a i*w‖ ≤ 1/2 ∨ 2 ≤ ‖a i*w‖)
    (hp : 1/4 < ‖∏ i, (1-a i*w)⁻¹‖) (i : R8Pair) :
    ‖a i*w‖ ≤ 2^28 := by
  let f := fun j => ‖1-a j*w‖
  have hf (j : R8Pair) : 1/2 ≤ f j := by
    rcases h j with hj|hj
    · have he := norm_sub_norm_le (1:ℂ) (a j*w)
      rw [norm_one] at he
      unfold f; linarith
    · have he := norm_sub_norm_le (a j*w) 1
      rw [norm_one,norm_sub_rev] at he
      unfold f; linarith
  have hn : 0 < ∏ j, f j := prod_pos fun j _ => (show (0:ℝ) < 1/2 by norm_num).trans_le (hf j)
  rw [prod_inv_distrib,norm_inv,norm_prod,← one_div,div_lt_div_iff₀ (by norm_num) hn,
    one_mul,one_mul] at hp
  have hrest : (1/2:ℝ)^24 ≤ ∏ j ∈ univ.erase i, f j := by
    have hc : (univ.erase i).card = 24 := by simp [card_erase_of_mem,R8Pair]
    simpa only [prod_const,hc] using
      prod_le_prod₀ (s := univ.erase i) (fun _ _ => by norm_num : ∀ j ∈ univ.erase i,
        (0:ℝ) ≤ 1/2) (fun j _ => hf j)
  change (∏ j, f j) < 4 at hp
  rw [← mul_prod_erase _ _ (mem_univ i)] at hp
  have hm := mul_le_mul_of_nonneg_left hrest (show 0 ≤ f i by unfold f; positivity)
  have he := norm_sub_norm_le (a i*w) 1
  rw [norm_one,norm_sub_rev] at he
  change ‖a i*w‖-1 ≤ f i at he
  linarith

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13LocalNonzero

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open Complex
open scoped Topology

variable {N : ℕ} {a : ℕ → R8Pair → ℂ}

def R13Nontrivial (N : ℕ) (a : ℕ → R8Pair → ℂ) : Prop :=
  ∃ (c : ℝ) (F : ℂ → ℂ), DifferentiableOn ℂ F {s : ℂ | 1 < s.re} ∧
    (∃ z : ℂ, 1 < z.re ∧ F z ≠ 0) ∧ ∀ s : ℂ, c < s.re →
      HasProd (r13Factor (N := N) a (1 : DirichletCharacter ℂ 1) s) (F s)

theorem R13Nontrivial.cont (h : R13Nontrivial N a) : R13Continuation N a := by
  obtain ⟨c,F,hF,_,he⟩ := h
  exact ⟨c,F,hF,he⟩

theorem r13_nonvanish {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s : ℂ | 1 < s.re})
    (hne : ∃ z : ℂ, 1 < z.re ∧ F z ≠ 0) {x : ℝ} (hx : 1 ≤ x) :
    ∃ z : ℂ, x < z.re ∧ z.re < x+1 ∧ F z ≠ 0 := by
  by_contra! h
  obtain ⟨z,hz,hz'⟩ := hne
  let s := r9Line (x+1/2) 0
  have hs : 1 < s.re := by simp [s]; linarith
  have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  have he : F =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [continuous_re.continuousAt (x := s)
      (Ioo_mem_nhds (show x < s.re by simp [s]) (show s.re < x+1 by simp [s]; norm_num))]
      with w hw
    exact h w hw.1 hw.2
  exact hz' ((hF.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const) (convex_halfSpace_re_gt 1).isPreconnected hs he hz)

theorem r13_from_slots (a : ℕ → R8Pair → ℂ) (X : ℝ) (u : Fin 26 → ℂ)
    (hu : ∀ j, X + 4*(j.val:ℝ) ≤ (u j).re ∧ (u j).re ≤ X + 4*(j.val:ℝ) + 1)
    (p : R8Good N) (h : ∀ j, 1/4 < ‖r13Factor a (1 : DirichletCharacter ℂ 1) (u j) p‖)
    (i : R8Pair) : ‖a p.1 i‖ ≤ (p.1:ℝ)^(X+129) := by
  have hp : (2:ℝ) ≤ p.1 := by exact_mod_cast p.2.1.two_le
  have hp' : (0:ℝ) < p.1 := by linarith
  obtain ⟨j,hj⟩ := r13_gap p.2.1.two_le (a p.1) X (fun j => (u j).re) hu
  let w := r9Exp p.val (-(u j))
  have hw (i : R8Pair) : ‖a p.val i * w‖ = ‖a p.val i‖ / (p.val:ℝ)^(u j).re := by
    unfold w
    rw [norm_mul,r9_exp_norm p.2.1.pos,neg_re,Real.rpow_neg hp'.le,div_eq_mul_inv]
  have hh : 1/4 < ‖∏ k, (1-a p.val k*w)⁻¹‖ := by
    simpa only [r13Factor,r13_one,one_mul] using h j
  have hu' : ‖a p.val i*w‖ ≤ 2^28 := by
    apply r13_large_denominator _ hh
    intro k
    rw [hw,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    rcases hj k with hs|hs
    · exact Or.inl (by linarith)
    exact Or.inr hs
  rw [hw,div_le_iff₀ (by positivity)] at hu'
  have he : (2:ℝ)^28 ≤ (p.val:ℝ)^(28:ℝ) := by
    rw [show (p.val:ℝ)^(28:ℝ) = (p.val:ℝ)^28 by norm_cast]
    exact pow_le_pow_left₀ (by norm_num) hp _
  refine hu'.trans ((mul_le_mul_of_nonneg_right he (by positivity)).trans ?_)
  rw [← Real.rpow_add hp']
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  have hi : (j.val:ℝ) ≤ 25 := by exact_mod_cast (show j.val ≤ 25 by omega)
  linarith [(hu j).2]

theorem R13Nontrivial.polynomial (h : R13Nontrivial N a) :
    ∃ B : ℝ, R13Polynomial N a B := by
  obtain ⟨c,F,hF,hn,he⟩ := h
  let X := max c 1
  have hx : 1 ≤ X := le_max_right _ _
  have hc : c ≤ X := le_max_left _ _
  have hu (j : Fin 26) := r13_nonvanish hF hn
    (show 1 ≤ X+4*(j.val:ℝ) by exact hx.trans (le_add_of_nonneg_right (by positivity)))
  choose u hu₁ hu₂ hne using hu
  have ht : ∀ᶠ p : R8Good N in cofinite,
      ∀ j, 1/4 < ‖r13Factor a (1 : DirichletCharacter ℂ 1) (u j) p‖ := by
    refine eventually_all.mpr fun j => r13_product_lower (he _ ?_) (hne j)
    exact (hc.trans (le_add_of_nonneg_right (by positivity))).trans_lt (hu₁ j)
  have hv : ∀ᶠ p : R8Good N in cofinite, ∀ i, ‖a p.val i‖ ≤ (p.val:ℝ)^(X+129) :=
    ht.mono fun p hp => r13_from_slots a X u (fun j => ⟨(hu₁ j).le,(hu₂ j).le⟩) p hp
  let S := {p : R8Good N | ¬∀ i, ‖a p.val i‖ ≤ (p.val:ℝ)^(X+129)}
  have hs : S.Finite := eventually_cofinite.mp hv
  letI : Fintype S := hs.fintype
  obtain ⟨D,hD⟩ := Finite.bddAbove_range fun k : S × R8Pair => ‖a k.1.val.val k.2‖
  obtain ⟨n,hD'⟩ := pow_unbounded_of_one_lt D (show (1:ℝ) < 2 by norm_num)
  refine ⟨max (X+129) n,?_⟩
  intro p i
  have hp : (2:ℝ) ≤ p.1 := by exact_mod_cast p.2.1.two_le
  by_cases ht : p ∈ S
  · have hdi : ‖a p.val i‖ ≤ D := hD (Set.mem_range_self (f :=
      fun k : S × R8Pair => ‖a k.1.val.val k.2‖) (⟨p,ht⟩,i))
    refine (hdi.trans hD'.le).trans ((pow_le_pow_left₀ (by norm_num) hp n).trans ?_)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
  have hf : ∀ i, ‖a p.val i‖ ≤ (p.val:ℝ)^(X+129) := not_not.mp ht
  exact (hf i).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _))

theorem R13Nontrivial.absolute (h : R13Nontrivial N a) (hd : R13Dichotomy N a) :
    R8Absolute N a := by
  obtain ⟨_,hb⟩ := h.polynomial
  exact h.cont.absolute hb hd

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13Local

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped UpperHalfPlane
open BilateralLocal BilateralLocal.Petersson

def R13Twists {ι : Type} [Fintype ι] (N : ℕ) (a : ℕ → R8Pair → ℂ) (ρ : ι → ℂ) : Prop :=
  ∃ (b : R10Bad) (A : ℕ), ∀ᶠ q : ℕ in atTop, q.Prime → ∀ χ : DirichletCharacter ℂ q,
    χ^4 ≠ 1 → ∃ (H : ℂ → ℂ) (M : ℕ) (w : ℂ),
      Differentiable ℂ H ∧ R12Order H ∧ 0 < M ∧ M ≤ A*q^15 ∧ ‖w‖ ≤ 1 ∧
      (∃ c : ℝ, ∀ z : ℂ, c < z.re →
        HasProd (r13Factor (N := N) a (χ^4) z) (H z * r12Euler b (χ^4) z * (r12Gamma ρ z)⁻¹)) ∧
      (∀ z : ℂ, H z = w * r9Exp M (1/2-z) * conj (H (1-conj z)))

variable {N : ℕ} {t u : ℝ} {a : ℕ → R8Pair → ℂ} {ι : Type} [Fintype ι] {ρ : ι → ℂ}

theorem R13Twists.out (h : R13Twists N a ρ) (hn : R13Nontrivial N a) :
    R12Twists N a ρ := by
  obtain ⟨b,A,hq⟩ := h
  obtain ⟨B,hb⟩ := hn.polynomial
  refine ⟨b,A,?_⟩
  filter_upwards [hq] with q hq
  intro hp χ hχ
  obtain ⟨H,M,w,hH,ho,hm,hm',hw,⟨c,hc⟩,he⟩ := hq hp χ hχ
  refine ⟨⟨H,M,w,hH,ho,hm,hm',hw,⟨max c (B+1),?_⟩,he⟩⟩
  intro s hs
  exact (hc _ (max_lt_iff.mp hs).1).unique (hb.product _ (max_lt_iff.mp hs).2)

structure R13System (N : ℕ) (t : ℝ) where
  α : ℕ → ℂ
  β : ℕ → ℂ
  det : ∀ p : R8Good N, α p.1 * β p.1 = 1
  real : ∀ p : R8Good N, conj (α p.1+β p.1) = α p.1+β p.1
  trace : α 2+β 2 = (t:ℂ)
  ordinary : R13Nontrivial N (r13Square α β)

namespace R13System
variable (x : R13System N t)

theorem absolute : R8Absolute N (r13Square x.α x.β) :=
  x.ordinary.absolute (r13_dichotomy x.det x.real)

theorem finite (hN : Odd N) (hρ : ∀ i, -1 ≤ (ρ i).re)
    (h : R13Twists N (r13Square x.α x.β) ρ) : R9Satake t := by
  have ha := x.absolute
  have he := ((h.out x.ordinary).finite ha).out (S := fun _ => True) ha r11_finite_right
    (fun _ hd hd' _ => r11_compact_left hρ hd hd') ⟨1,zero_lt_one,fun _ _ _ => trivial⟩
  have htw := (r10_compact_equations hρ he).twists ha r9_finite_mellin
  have hmean := r9_mean_of_twist ha r8_finite_window le_rfl htw (d := id)
    (fun _ hj _ hq => r9_height_coprime hj hq)
  have hpow := r9_finite_mean hN hmean ha
  unfold r13Square at hpow
  exact r9_satake_of_power (α := x.α 2) (β := x.β 2) (s := univ)
    (x.det (r8Two N hN)) x.trace (mem_univ _) hpow

theorem arch (hu : 0 < u) (hu' : u < 1/2)
    (h : R13Twists N (r13Square x.α x.β) (r10ArchParameters u univ)) :
    u ≤ 15/136 := by
  have ha := x.absolute
  have he := (h.out x.ordinary).real ha (r11_right_no_pole hu.le hu' univ)
  have heq : r9ArchKernel (4*u) (r8ArchRoot u univ) =
      r11RealKernel (r10ArchParameters u univ) := funext (r11_real_mellin hu.le hu' univ)
  rw [← heq] at he
  have hf := he.out (S := fun δ => ∀ i, R10NoPole (r10ArchParameters u univ i) δ)
    ha (r11_real_right hu.le hu' univ) (fun _ _ _ hp => r11_real_left hp)
      (r11_choice (r10ArchParameters u univ))
  have htw := (r10_real_equations hf).twists ha (r9_arch_mellin hu.le hu' univ)
  have hmean := r9_mean_of_twist ha (r8_real_window hu.le univ) (le_max_left _ _) htw
    (d := fun _ => 1) (fun _ _ _ _ => Nat.coprime_one_left _)
  exact r9_arch_mean hu.le hmean ha

theorem both (hN : Odd N) (hu : 0 < u) (hu' : u < 1/2)
    (h : R13Twists N (r13Square x.α x.β) (r10ArchParameters u univ)) :
    R9Satake t ∧ u ≤ 15/136 := by
  have hv := x.arch hu hu' h
  refine ⟨x.finite hN ?_ h,hv⟩
  intro i
  cases i with
  | none => simp [r10ArchParameters]; linarith
  | some j =>
    have hb : r8ArchRoot u univ j ≤ 4*u := mul_le_mul_of_nonneg_right
      (sub_le_self _ (by positivity)) hu.le
    simp [r10ArchParameters]
    linarith

end R13System

def R13Finite (N : ℕ) (t : ℝ) : Prop :=
  2 < |t| → ∃ (x : R13System N t) (m : ℕ) (ρ : Fin m → ℂ),
    (∀ i, -1 ≤ (ρ i).re) ∧ R13Twists N (r13Square x.α x.β) ρ

def R13Real (N : ℕ) (t u : ℝ) : Prop :=
  ∃ x : R13System N t, R13Twists N (r13Square x.α x.β) (r10ArchParameters u univ)

structure R13Transfer : Prop where
  hol : ∀ N k : ℕ, Odd N → 2 ≤ k → ∀ f : PeterssonCuspSpace N k, f ≠ 0 →
    ∀ t : ℝ, holEigen f t → R13Finite N t
  maass : ∀ N : ℕ, Odd N → ∀ (f : ℍ → ℂ) (t u s : ℝ),
    R7Cusp N f t u s → (s = 0 → R13Finite N t) ∧ (0 < s → R13Real N t s)

theorem R13Finite.out (h : R13Finite N t) (hn : Odd N) : R9Satake t := by
  rcases le_or_gt |t| 2 with ht|ht
  · exact (r8_satake_tempered ht).weak
  obtain ⟨x,m,ρ,hρ,h'⟩ := h ht
  exact x.finite hn hρ h'

theorem r13_local_of_transfer (h : R13Transfer) : R9Local where
  hol N k hn hk f hf t he := (h.hol N k hn hk f hf t he).out hn
  maass N hn f t u s h' := by
    obtain ⟨h₁,h₂⟩ := h.maass N hn f t u s h'
    rcases h'.range.1.eq_or_lt with he|hs
    · exact ⟨(h₁ he.symm).out hn,by linarith⟩
    obtain ⟨x,hx⟩ := h₂ hs
    exact x.both hn hs h'.range.2 hx

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R12Kernel

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS
open scoped MatrixGroups
namespace R12

open R12Ortho

theorem scaled_orbit {r s m n : ℕ} {b d : ℤ}
    (hr : 0 < r) (hBez : (r:ℤ)*d - (s:ℤ)*b = 1)
    (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ))
    (ε : ℤ) (hm : 0 < m) (hn : 0 < n) {u : ℝ} (hu : 0 < u) :
    scaled (r11SpecW hr hBez) ε m n u (r11SpecOrbit (r*s) (r11SpecKernel P ε)) =
      r11SpecGeometric hr hBez P ε m hn u := by
  let K := r11SpecOrbit (r*s) (r11SpecKernel P ε)
  let A := r11SpecW hr hBez
  let f := pair A (u/m) (u/n) m (ε*n) K
  have hy : 0 < u/m := by positivity
  have hv : 0 < u/n := by positivity
  have hc : Continuous f := by
    have hZ : Continuous (fun p : ℝ × ℝ => circle (u/m) p.2) :=
      (continuous_horocycle hy).comp continuous_snd
    have hW : Continuous (fun p : ℝ × ℝ => A • circle (u/n) p.1) :=
      (continuous_const_smul A).comp ((continuous_horocycle hv).comp continuous_fst)
    exact ((r11_spec_orbit_continuous (r*s) P ε).comp (hZ.prodMk hW)).mul (character_cont _ _)
  have hi : Integrable f (dx.prod dx) := by
    rw [dx,Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
  have he (x y : ℝ) (hy : 0 < y) : circle y x = horocyclePoint x y hy :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (z:=⟨x,y⟩) hy
  unfold scaled
  rw [integral_prod _ hi,← r11_spec_orbit_geometric hr hBez P hp ε hm hn hu]
  simp only [pair,dx,A,K,f,character,he _ _ hy,he _ _ hv,← mul_assoc,integral_mul_const]

def Inputs : Prop :=
  ∀ r s : ℕ, ∀ hr : Odd r, ∀ hs : Odd s, r.Coprime s → ∀ [NeZero (r*s)], ∃ M : Maass r s,
    ∀ ε : ℤ, ∀ he : |ε| = 1, ∀ P : 𝓢(ℂ,ℂ), IsKuzRadial (P : ℂ → ℂ) →
      Pretrace (M.system hr hs he) (r11SpecKernel P ε)

theorem Inputs.project (h : Inputs) : R12ProjectedInputs := by
  intro r s hr hs hc h0
  obtain ⟨M,hM⟩ := h r s hr hs hc
  refine ⟨M,fun ε he P hp m n hm hn => ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hK := Pretrace.scaled_eq (M.system hr hs he) _ (r11_kcont P ε)
    (M.pair hr hs he) (hM ε he P hp) hm hn hu
  exact hK.symm.trans (scaled_orbit hr.pos (s:=s) (b:=M.b) (d:=M.d)
    (by simpa using M.hw) P hp ε hm hn hu)

end R12

theorem frozen_of_kernel_local (hl : R9Local) (ht : R12.Inputs) : Frozen :=
  frozen_of_height_local hl ht.project.out

theorem frozen_of_kernel (hl : R13Transfer) (ht : R12.Inputs) : Frozen :=
  frozen_of_kernel_local (r13_local_of_transfer hl) ht
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13Weak

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS R12
open scoped MatrixGroups Topology
namespace R13

variable {ι : Type} [MeasurableSpace ι] {μ : Measure ι}
  {H : ι → ℂ} {F : ι → ℍ → ℂ}

theorem normal_right (h : Diagonal μ H F) (hH : Measurable H)
    (hF : Measurable (Function.uncurry F)) (hc : ∀ i, Continuous (F i))
    (z : ℍ) : Continuous (block μ H F z) := by
  let D (w : ℍ) (i : ι) := ‖H i‖ * ‖F i w‖^2
  let B (w : ℍ) (i : ι) := rankOne (H i) (F i) z w
  have hB (w : ℍ) : Integrable (B w) μ := (h.normal hH hF).int z w
  have hD (w : ℍ) : Integrable (D w) μ := by
    obtain ⟨_,hk⟩ := h {w} (isCompact_singleton)
    exact (hk w (by simp)).1
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
  obtain ⟨C,hC⟩ := h K hK
  have hxK : x ∈ K := mem_of_mem_nhds hx
  have hxC := (hC x hxK).2
  have h0 : 0 ≤ C := (integral_nonneg (fun _ => by positivity)).trans hxC
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(4*(C+1))
  have hd : 0 < δ := by unfold δ; positivity
  let G (w : ℍ) (i : ι) := max (‖B w i-B x i‖ - δ*(D w i + D x i)) 0
  have hG (w) : Integrable (G w) μ :=
    (((hB w).sub (hB x)).norm.sub (((hD w).add (hD x)).const_mul δ)).pos_part
  have hlim : Tendsto (fun w => ∫ i, G w i ∂μ) (𝓝 x) (𝓝 0) := by
    have hb (w : ℍ) (i : ι) : ‖B w i‖ ≤ (1/δ)*D z i + δ*D w i := by
      simp only [B,D,rankOne,norm_mul,RCLike.norm_conj]
      field_simp
      nlinarith only [mul_nonneg (norm_nonneg (H i)) (sq_nonneg (‖F i z‖ - δ*‖F i w‖)),
        mul_nonneg (norm_nonneg (H i)) (mul_nonneg (norm_nonneg (F i z)) (mul_nonneg hd.le (norm_nonneg (F i w))))]
    have he (i : ι) : G x i = 0 := by
      simp only [G,sub_self,norm_zero,zero_sub]
      exact max_eq_right (neg_nonpos.mpr (by unfold D; positivity))
    rw [← integral_zero ι ℝ (μ:=μ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun i => (2/δ)*D z i)
      (Eventually.of_forall fun w => (hG w).aestronglyMeasurable)
      (Eventually.of_forall fun w => Eventually.of_forall fun i => ?_)
      ((hD z).const_mul _) (Eventually.of_forall fun i => ?_)
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (by unfold D; positivity)
      have hd2 : 2/δ = 1/δ + 1/δ := by ring
      rw [hd2]
      linarith only [norm_sub_le (B w i) (B x i),hb w i,hb x i]
    · change Tendsto (fun w => G w i) (𝓝 x) (𝓝 (0:ℝ))
      rw [← he i]
      have hc' : Continuous (fun w => G w i) := by
        unfold G B D rankOne
        fun_prop
      exact hc'.continuousAt
  have hev : ∀ᶠ w in 𝓝 x, dist (block μ H F z w) (block μ H F z x) < ε := by
    filter_upwards [hx,hlim.eventually (gt_mem_nhds (by linarith : (0:ℝ)<ε/2))] with w hw hw'
    rw [dist_eq_norm,block,block,← integral_sub (hB w) (hB x)]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le
      ((hG w).add (((hD w).add (hD x)).const_mul δ)) (Eventually.of_forall fun i => ?_)) ?_
    · exact (sub_le_iff_le_add).mp (le_max_left _ _)
    · rw [integral_add' (hG w) (((hD w).add (hD x)).const_mul δ),integral_const_mul,
        integral_add' (hD w) (hD x)]
      have hδ : δ * (C+1) = ε/4 := by unfold δ; field_simp
      have h1 : (∫ i, D w i ∂μ) ≤ C := (hC w hw).2
      change (∫ i, D x i ∂μ) ≤ C at hxC
      change (∫ i, G w i ∂μ) < ε/2 at hw'
      nlinarith only [hδ,hd,hw',mul_le_mul_of_nonneg_left (add_le_add h1 hxC) hd.le]
  exact hev
end R13
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R12SpecBound

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane MatrixGroups Topology
open BilateralLocal.Petersson R10Petersson
noncomputable section

def r12SpecMajor (z w : ℍ) := (1+(r11SpecD w z - 1)/2)⁻¹ ^ 2

theorem r12_spec_major_nn (z w : ℍ) : 0 ≤ r12SpecMajor z w := sq_nonneg _

theorem r12_spec_major_symm (z w : ℍ) : r12SpecMajor z w = r12SpecMajor w z := by
  unfold r12SpecMajor r11SpecD
  rw [cuspRadialArgument_symm]

theorem r12_spec_major_inv (g : ModularPermGroup) (z w : ℍ) :
    r12SpecMajor (g • z) (g • w) = r12SpecMajor z w := by
  unfold r12SpecMajor r11SpecD
  rw [cuspRadialArgument_modular_invariant]

theorem r12_spec_cap_formula (z w : ℍ) :
    r11SpecCap z w = 16*w.im^2 / (z.im^2 + (z.re-w.re)^2) := by
  have hz := z.im_pos
  unfold r11SpecCap
  field_simp
  ring

def r12SpecLow (X : ℝ) : ℍ := horocyclePoint X (1/2) (by norm_num)

theorem r12_spec_cap_low (z w : ℍ) (hz : 1/2 ≤ z.im) :
    r12SpecMajor z w ≤ r11SpecCap (r12SpecLow z.re) w := by
  refine (r11_spec_cap_decay z w).trans ?_
  rw [r12_spec_cap_formula,r12_spec_cap_formula]
  change _ ≤ 16*w.im^2 / ((1/2:ℝ)^2 + (z.re-w.re)^2)
  gcongr

theorem r12_spec_low_sum (w : ℍ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : ℝ,
      (∑' g : Gamma0Perm 1, r11SpecCap (r12SpecLow X) (g • w)) ≤ B := by
  obtain ⟨C,hC,h⟩ := r11_spec_translate (by norm_num : (0:ℝ) < 1/2)
  let W (i : R11SpecClass 1) := rightCosetRep (gamma0Infinity 1) i • w
  refine ⟨∑' i, C*(W i).im^2,tsum_nonneg (fun _ => by positivity),fun X => ?_⟩
  let F (γ : Gamma0Perm 1) := r11SpecCap (r12SpecLow X) (γ • w)
  have hF : Summable (fun j => F (r11SpecGroup 1 j)) :=
    (r11_spec_class_majorant 1 (r12SpecLow X) w).comp_injective (r11SpecGroup 1).injective
  change (∑' γ, F γ) ≤ _
  rw [← (r11SpecGroup 1).tsum_eq F,hF.tsum_prod]
  refine hF.prod.tsum_le_tsum ?_ ((r11_spec_class_height 1 w).mul_left C)
  intro i
  have he (j : ℤ) : F (r11SpecGroup 1 (i,j)) =
      (4/(1/2:ℝ))^2 * (W i).im^2 * (1 + ((X-(W i).re+(j:ℝ))/(1/2))^2)⁻¹ := by
    unfold F r11SpecCap
    rw [r11_spec_group_apply,ModularGroup.re_T_zpow_smul,ModularGroup.im_T_zpow_smul]
    change (4/(1/2:ℝ))^2 * (W i).im^2 * (1 + ((X-((W i).re+((-j:ℤ):ℝ)))/(1/2))^2)⁻¹ = _
    push_cast
    ring_nf
  simp_rw [he]
  exact (h (W i) X).2

theorem r12_spec_embed (N : ℕ) (w : ℍ) :
    ∃ (e : Gamma0Perm N → Gamma0Perm 1) (X : ℝ), Function.Injective e ∧
      ∀ (z : ℍ) (γ : Gamma0Perm N),
      r12SpecMajor z (γ • w) ≤ r11SpecCap (r12SpecLow X) (e γ • z) := by
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd w
  let G := modularPerm g
  let e (γ : Gamma0Perm N) : Gamma0Perm 1 :=
    ⟨G * (γ.val)⁻¹,by
      obtain ⟨a,ha⟩ := modularPerm_surjective (G * γ.val⁻¹)
      exact ⟨a,CongruenceSubgroup.Gamma0_mem.mpr (Subsingleton.elim _ _),ha⟩⟩
  refine ⟨e,(G • w).re,fun γ δ h => Subtype.ext (inv_injective (mul_left_cancel
    (show G * γ.val⁻¹ = G * δ.val⁻¹ from congrArg Subtype.val h))),fun z γ => ?_⟩
  have hz : 1/2 ≤ (G • w).im := by
    change 1/2 ≤ (g • w).im
    nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg,(g • w).im_pos]
  rw [r12_spec_major_symm,← r12_spec_major_inv (G * γ.val⁻¹)]
  change r12SpecMajor ((G * γ.val⁻¹) • (γ.val • w)) (e γ • z) ≤ _
  rw [mul_smul,inv_smul_smul]
  exact r12_spec_cap_low _ _ hz

theorem r12_spec_major_sum (N : ℕ) (z : ℍ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℍ,
      Summable (fun γ : Gamma0Perm N => r12SpecMajor z (γ • w)) ∧
      (∑' γ : Gamma0Perm N, r12SpecMajor z (γ • w)) ≤ B := by
  obtain ⟨B,hB,h⟩ := r12_spec_low_sum z
  refine ⟨B,hB,fun w => ?_⟩
  obtain ⟨e,X,he,hb⟩ := r12_spec_embed N w
  have hF := r11_spec_class_majorant 1 (r12SpecLow X) z
  have hs : Summable (fun γ : Gamma0Perm N => r12SpecMajor z (γ • w)) :=
    (hF.comp_injective he).of_nonneg_of_le (fun _ => r12_spec_major_nn _ _) (hb z)
  refine ⟨hs,(hs.tsum_le_tsum (hb z) (hF.comp_injective he)).trans ?_⟩
  exact (tsum_comp_le_tsum_of_inj hF (fun _ => r11_spec_cap_nonneg _ _) he).trans (h X)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R12SpecNorm

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane MatrixGroups Topology
open BilateralLocal.Petersson R10Petersson
noncomputable section

def R12SpecDecay (k : ℝ → ℂ) : Prop :=
  Measurable k ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ (0:ℝ), (1+t)^2 * ‖k t‖ ≤ C

theorem r12_spec_decay (P : 𝓢(ℂ,ℂ)) (ε : ℤ) : R12SpecDecay (r11SpecKernel P ε) := by
  refine ⟨(r11_kcont P ε).measurable,r11SpecDecay P,r11_spec_decay_nonneg P,fun t ht => ?_⟩
  let d := if ε=1 then (1:ℝ) else 0
  have hd : 0 ≤ d := by unfold d; split <;> norm_num
  refine le_trans ?_ (r11_spec_decay P (add_nonneg ht hd))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (add_le_add_right (le_add_of_nonneg_right hd) _) _) (norm_nonneg _)

theorem r12_spec_compare {k : ℝ → ℂ} {C : ℝ}
    (hk : ∀ t ≥ (0:ℝ), (1+t)^2 * ‖k t‖ ≤ C) (z w v : ℍ)
    {R : ℝ} (hR : 1 ≤ R) (h : r11SpecD w v ≤ R * r11SpecD w z) :
    ‖k ((r11SpecD w z-1)/2)‖ ≤ (C * R^2) * r12SpecMajor v w := by
  have hA : 0 < 1 + (r11SpecD w v-1)/2 := by linarith [r11_spec_D_ge w v]
  have hB : 0 ≤ (r11SpecD w z-1)/2 := by linarith [r11_spec_D_ge w z]
  have hab : 1 + (r11SpecD w v-1)/2 ≤ R*(1+(r11SpecD w z-1)/2) := by linarith
  unfold r12SpecMajor
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  have hh := pow_le_pow_left₀ hA.le hab 2
  rw [mul_pow] at hh
  refine (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans ?_
  rw [mul_assoc,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hk _ hB) (sq_nonneg _)

def r12SpecAbs (N : ℕ) (k : ℝ → ℂ) (z w : ℍ) (γ : Gamma0Perm N) :=
  ‖k ((r11SpecD (γ • w) z-1)/2)‖

theorem r12_spec_uniform (N : ℕ) {k : ℝ → ℂ} (hk : R12SpecDecay k)
    {K : Set ℍ} (hK : IsCompact K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ K, ∀ w : ℍ,
      Summable (r12SpecAbs N k z w) ∧ (∑' γ, r12SpecAbs N k z w γ) ≤ A := by
  let v := UpperHalfPlane.I
  have hc : Continuous (fun z => r11SpecD z v) := by
    have hh := r11_spec_D_cont.comp (continuous_id.prodMk (continuous_const (y:=v)))
    simp only [Function.comp_def,id_eq] at hh
    exact hh
  obtain ⟨D,hD⟩ := (hK.image hc).bddAbove
  let R := max 1 (8*D)
  obtain ⟨C,hC,h⟩ := hk.2
  obtain ⟨B,hB,hS⟩ := r12_spec_major_sum N v
  refine ⟨(C*R^2)*B,by positivity,fun z hz w => ?_⟩
  have hd : r11SpecD z v ≤ D := hD ⟨z,hz,rfl⟩
  have hA (γ : Gamma0Perm N) : r12SpecAbs N k z w γ ≤ C*R^2*r12SpecMajor v (γ • w) := by
    apply r12_spec_compare h z (γ • w) v (le_max_left _ _)
    have h' := r11_spec_triangle (γ • w) z v
    rw [mul_right_comm] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 8)).trans (le_max_right _ _))
      (zero_le_one.trans (r11_spec_D_ge _ _)))
  have hs := (hS w).1.mul_left (C*R^2)
  have ht : Summable (r12SpecAbs N k z w) := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hA
  refine ⟨ht,(ht.tsum_le_tsum hA hs).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hS w).2 (by positivity)

theorem r12_spec_sup (N : ℕ) {k : ℝ → ℂ} (hk : R12SpecDecay k)
    {K : Set ℍ} (hK : IsCompact K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ K, ∀ w : ℍ, ‖r11SpecOrbit N k z w‖ ≤ A := by
  obtain ⟨A,hA,h⟩ := r12_spec_uniform N hk hK
  exact ⟨A,hA,fun z hz w => (norm_tsum_le_tsum_norm (h z hz w).1).trans (h z hz w).2⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R12SpecLp

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane MatrixGroups Topology ENNReal
open BilateralLocal.Petersson R10Petersson
noncomputable section

theorem r12_spec_level_finite (N : ℕ) [NeZero N] : IsFiniteMeasure (levelMeasure N) := by
  constructor
  rw [levelMeasure,Measure.restrict_apply_univ,(gamma0_isFundamentalDomain N).measure_eq (classical_FD N)]
  have h := (peterssonClassicalDomain_finiteMeasure N).measure_univ_lt_top
  rwa [Measure.restrict_apply_univ] at h

theorem r12_spec_joint (N : ℕ) {k : ℝ → ℂ} (hk : R12SpecDecay k) :
    Measurable (fun p : ℍ × ℍ => r11SpecOrbit N k p.1 p.2) := by
  unfold r11SpecOrbit
  apply Measurable.tsum
  intro γ
  have hw : Continuous (fun p : ℍ × ℍ => γ • p.2) :=
    (show Continuous (fun z : ℍ => (γ:ModularPermGroup) • z) from continuous_const_smul _).comp continuous_snd
  have hc := r11_spec_D_cont.comp (hw.prodMk continuous_fst)
  simp only [Function.comp_def] at hc
  exact hk.1.comp ((hc.sub continuous_const).div_const 2).measurable

theorem r12_spec_meas (N : ℕ) {k : ℝ → ℂ} (hk : R12SpecDecay k) (z : ℍ) :
    Measurable (r11SpecOrbit N k z) := by
  have hm := (r12_spec_joint N hk).comp (show Measurable (fun w : ℍ => (z,w)) by fun_prop)
  simpa only [Function.comp_def] using hm

theorem r12_spec_memLp (N : ℕ) [NeZero N] {k : ℝ → ℂ} (hk : R12SpecDecay k)
    (z : ℍ) (p : ℝ≥0∞) :
    MemLp (r11SpecOrbit N k z) p (levelMeasure N) := by
  let _ := r12_spec_level_finite N
  obtain ⟨C,_,h⟩ := r12_spec_sup N hk (isCompact_singleton (x:=z))
  exact MemLp.of_bound (r12_spec_meas N hk z).aestronglyMeasurable C
    (Eventually.of_forall (h z (mem_singleton _)))

theorem r12_spec_integrable (N : ℕ) [NeZero N] {k : ℝ → ℂ} (hk : R12SpecDecay k) (z : ℍ) :
    Integrable (r11SpecOrbit N k z) (levelMeasure N) :=
  memLp_one_iff_integrable.mp (r12_spec_memLp N hk z 1)

theorem r12_spec_uniform_Lp (N : ℕ) [NeZero N] {k : ℝ → ℂ} (hk : R12SpecDecay k)
    {K : Set ℍ} (hK : IsCompact K) (p : ℝ≥0∞) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ z ∈ K, eLpNorm (r11SpecOrbit N k z) p (levelMeasure N) ≤ B := by
  let _ := r12_spec_level_finite N
  obtain ⟨C,hC,h⟩ := r12_spec_sup N hk hK
  refine ⟨_,(memLp_const (μ:=levelMeasure N) (p:=p) C).eLpNorm_lt_top,fun z hz => ?_⟩
  exact eLpNorm_mono (r12_spec_meas N hk z).aestronglyMeasurable
    (fun w => (h z hz w).trans_eq (Real.norm_of_nonneg hC).symm)

def r12SpecVector (N : ℕ) [NeZero N] {k : ℝ → ℂ} (hk : R12SpecDecay k)
    (z : ℍ) : Lp ℂ 2 (levelMeasure N) :=
  (r12_spec_memLp N hk z 2).toLp _

theorem r12_spec_vector_ae (N : ℕ) [NeZero N] {k : ℝ → ℂ} (hk : R12SpecDecay k)
    (z : ℍ) : r12SpecVector N hk z =ᵐ[levelMeasure N] r11SpecOrbit N k z :=
  MemLp.coeFn_toLp _

theorem r12_spec_uniform_L2 (N : ℕ) [NeZero N] {k : ℝ → ℂ} (hk : R12SpecDecay k)
    {K : Set ℍ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ‖r12SpecVector N hk z‖ ≤ C := by
  obtain ⟨B,hB,h⟩ := r12_spec_uniform_Lp N hk hK 2
  refine ⟨B.toReal,ENNReal.toReal_nonneg,fun z hz => ?_⟩
  rw [r12SpecVector,Lp.norm_toLp]
  exact ENNReal.toReal_mono hB.ne (h z hz)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13Block

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS R12
open scoped MatrixGroups Topology
namespace R13

variable {ι : Type} [MeasurableSpace ι] {μ : Measure ι} [SFinite μ]
  {H : ι → ℂ} {F : ι → ℍ → ℂ} {N : ℕ} [NeZero N]

def coeff (N : ℕ) (g f : ℍ → ℂ) := ∫ w, g w * conj (f w) ∂levelMeasure N

def contribution (N : ℕ) (μ : Measure ι) (F : ι → ℍ → ℂ) (g : ℍ → ℂ) (K : Set ℍ) :=
  ∫ i, coeff N g (F i) * (∫ w in K, F i w ∂levelMeasure N) ∂μ

omit [NeZero N] in
theorem block_inv (h : ∀ i, ∀ γ : Gamma0Perm N, ∀ w, F i (γ • w) = F i w)
    (H : ι → ℂ) (μ : Measure ι) (z : ℍ) (γ : Gamma0Perm N) (w : ℍ) :
    block μ H F z (γ • w) = block μ H F z w := by
  simp only [block,rankOne,h]

theorem orbit_invariant (N : ℕ) (k : ℝ → ℂ) (z : ℍ) (γ : Gamma0Perm N) (w : ℍ) :
    r11SpecOrbit N k z (γ • w) = r11SpecOrbit N k z w := by
  let f (g : Gamma0Perm N) := k ((cuspRadialArgument (g • w).re (g • w).im z.re z.im - 1)/2)
  have h := (Equiv.mulRight γ).tsum_eq f
  simp only [f, Equiv.coe_mulRight,mul_smul] at h
  exact h

theorem block_integral (h : Normal μ H F) (hH : Measurable H)
    (hF : Measurable (Function.uncurry F)) (z : ℍ)
    {g : ℍ → ℂ} (hcf : ∀ᵐ i ∂μ, coeff N g (F i) = H i * conj (F i z))
    {K : Set ℍ} (hk : IsCompact K) :
    (∫ w in K, block μ H F z w ∂levelMeasure N) = contribution N μ F g K := by
  let m := (levelMeasure N).restrict K
  let _ := r12_spec_level_finite N
  let _ : IsFiniteMeasure m := by unfold m; infer_instance
  let G (w : ℍ) (i : ι) := rankOne (H i) (F i) z w
  have hg : Measurable (Function.uncurry G) := by
    exact ((hH.comp measurable_snd).mul (Complex.continuous_conj.measurable.comp
      (hF.comp (measurable_snd.prodMk measurable_const)))).mul (hF.comp measurable_swap)
  obtain ⟨C,hC⟩ := h (insert z K) (hk.insert z)
  have hi : Integrable (Function.uncurry G) (m.prod μ) := by
    refine (integrable_prod_iff hg.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun w => h.int z w, (integrable_const C).mono'
      hg.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
    filter_upwards [ae_restrict_mem hk.measurableSet] with w hw
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hC z (by simp) w (mem_insert_of_mem _ hw)).2
  change (∫ w, (∫ i, G w i ∂μ) ∂m) = _
  rw [integral_integral_swap hi]
  refine integral_congr_ae (hcf.mono fun i hi => ?_)
  simp only [G,m,rankOne,hi,integral_const_mul]
end R13
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13MassProjection

-/
section
open Filter MeasureTheory Set
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Pointwise InnerProductSpace Topology ENNReal
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open BilateralLocal.Petersson R13
noncomputable section

theorem projection_sum {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Submodule ℂ H} [CompleteSpace K] {I : Type} (B : HilbertBasis I ℂ K) (x y : H) :
    HasSum (fun i => ⟪(B i).val,y⟫_ℂ * ⟪x,(B i).val⟫_ℂ) ⟪x,K.starProjection y⟫_ℂ := by
  have h := B.hasSum_inner_mul_inner (K.orthogonalProjectionOnto x) (K.orthogonalProjectionOnto y)
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at h
  apply h.congr_fun
  intro i
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,mul_comm]

theorem integral_count_top {I : Type} [Countable I] {f : I → ℂ} (h : Summable f) :
    let _ : MeasurableSpace I := ⊤
    (∫ i, f i ∂Measure.count) = ∑' i, f i := by
  let _ : MeasurableSpace I := ⊤
  have hi : Integrable f Measure.count := integrable_count_iff.mpr h.norm
  simpa using integral_countable hi

variable {r s : ℕ} [NeZero (r*s)] {a b c d : ℤ}

theorem Discrete.projected_sum {hr : (r:ℤ) ≠ 0} {hw : (r:ℤ)*a*d-(s:ℤ)*b*c=1}
    (D : Discrete hr hw) {G : ℍ → ℂ} (hG : MemLp G 2 (cuspDomainMeasure (r*s)))
    {S : Set ℍ} (hS : MeasurableSet S) :
    HasSum (fun i => coeff (r*s) G (D.fn i) * (∫ w in S, D.fn i w ∂cuspDomainMeasure (r*s)))
      (∫ w in S, ((cuspMassSubmodule (r*s)).starProjection (hG.toLp G)) w ∂cuspDomainMeasure (r*s)) := by
  let _ : IsFiniteMeasure (cuspDomainMeasure (r*s)) := r12_spec_level_finite (r*s)
  have hμ : cuspDomainMeasure (r*s) S ≠ ∞ := measure_ne_top _ _
  rw [← L2.inner_indicatorConstLp_one hS hμ]
  apply (projection_sum D.B _ _).congr_fun
  intro i
  congr 1
  · symm
    rw [L2.inner_def]
    change _ = ∫ z, G z * conj (D.fn i z) ∂cuspDomainMeasure (r*s)
    apply integral_congr_ae
    filter_upwards [(D.rep i).ae_eq_domain,hG.coeFn_toLp] with z hf hg
    rw [RCLike.inner_apply]
    change (hG.toLp G) z * conj ((D.B i).val z) = _
    rw [hg]
    exact congrArg (fun t => G z * conj t) hf
  · rw [L2.inner_indicatorConstLp_one]
    exact integral_congr_ae (ae_restrict_of_ae (D.rep i).ae_eq_domain.symm)

theorem Discrete.projected {hr : (r:ℤ) ≠ 0} {hw : (r:ℤ)*a*d-(s:ℤ)*b*c=1}
    (D : Discrete hr hw) {G : ℍ → ℂ} (hG : MemLp G 2 (levelMeasure (r*s)))
    {S : Set ℍ} (hS : MeasurableSet S) :
    let _ : MeasurableSpace (OrdinaryCuspMaassIndex (r*s)) := ⊤
    let _ : MeasurableSpace (ExcIndex (r*s)) := ⊤
    contribution (r*s) Measure.count (fun i : OrdinaryCuspMaassIndex (r*s) => D.fn i.val) G S +
      contribution (r*s) Measure.count (fun i : ExcIndex (r*s) => D.fn i.val) G S =
        ∫ w in S, ((cuspMassSubmodule (r*s)).starProjection (hG.toLp G)) w ∂levelMeasure (r*s) := by
  let F (i) := coeff (r*s) G (D.fn i) * (∫ w in S, D.fn i w ∂levelMeasure (r*s))
  let _ : MeasurableSpace (OrdinaryCuspMaassIndex (r*s)) := ⊤
  let _ : MeasurableSpace (ExcIndex (r*s)) := ⊤
  let _ : Finite (ExcIndex (r*s)) := cuspMaassIndex_finite_exceptional D.B D.hB
  let _ : Countable (OrdinaryCuspMaassIndex (r*s)) := by
    apply Set.countable_univ_iff.mp
    apply (Set.countable_iUnion (fun n : ℕ => (bounded_ordinary D.B D.hB n).countable)).mono
    intro i _
    obtain ⟨n,hn⟩ := exists_nat_gt |ordParam i|
    exact Set.mem_iUnion.mpr ⟨n,hn.le⟩
  have h : HasSum F _ := D.projected_sum hG hS
  have ho : Summable (fun i : OrdinaryCuspMaassIndex (r*s) => F i.val) :=
    h.summable.comp_injective Subtype.val_injective
  have he : Summable (fun i : ExcIndex (r*s) => F i.val) := Summable.of_finite
  exact (congrArg₂ (· + ·) (integral_count_top ho) (integral_count_top he)).trans
    ((cuspMaassIndex_hasSum_ordinary_add_exceptional D.B D.hB F ho.norm).unique h)

theorem Waves.projected {hr : (r:ℤ) ≠ 0} {hw : (r:ℤ)*1*d-(s:ℤ)*b*1=1}
    (V : Waves hr hw) (hr₀ : Odd r) (hs : Odd s)
    {G : ℍ → ℂ} (hG : MemLp G 2 (levelMeasure (r*s))) {S : Set ℍ} (hS : MeasurableSet S) :
    let M := V.maass hr₀ hs
    let _ : MeasurableSpace M.I := ⊤
    let _ : MeasurableSpace M.E := ⊤
    contribution (r*s) Measure.count M.f G S + contribution (r*s) Measure.count M.g G S =
      ∫ w in S, ((cuspMassSubmodule (r*s)).starProjection (hG.toLp G)) w ∂levelMeasure (r*s) :=
  (Classical.choice (discrete_exists hr hw hr₀ hs)).projected hG hS

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R14MellinCusp

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open Filter MeasureTheory Set R13Mass
open BilateralLocal.Petersson (levelMeasure)
open scoped Topology ContDiff ComplexConjugate UpperHalfPlane MatrixGroups
noncomputable section

variable (N : ℕ) [NeZero N] (A : SL(2, ℤ))

def width : ℝ := gamma0CuspWidth N A

theorem width_pos : 0 < width N A := by
  unfold width
  exact_mod_cast gamma0CuspWidth_pos (NeZero.pos N) A

def mean (F : ℍ → ℂ) (y : ℝ) : ℂ :=
  ((width N A:ℂ))⁻¹ * ∫ x in Ico (0:ℝ) (width N A),
    F (A • upperFromCoordinates (x,width N A*y))

def P (V : ℝ → ℂ) : ℍ → ℂ :=
  incompleteEisensteinAtCusp N A (fun y => V (y / width N A))

variable {V W : ℝ → ℂ}

theorem Test.rescale (hV : Test V) {w : ℝ} (hw : 0 < w) : Test (fun y => V (y/w)) := by
  obtain ⟨h,l,u,hl,he⟩ := hV
  refine ⟨h.comp (contDiff_id.div_const w),l*w,u*w,mul_pos hl hw,fun y hy => he _ ?_⟩
  exact fun h => hy ⟨(le_div_iff₀ hw).mp h.1,(div_le_iff₀ hw).mp h.2⟩

theorem continuous_P (hV : Test V) : Continuous (P N A V) := by
  obtain ⟨h,_,_,hl,he⟩ := hV.rescale (width_pos N A)
  exact continuous_incompleteEisensteinAtCusp N A h.continuous hl he

theorem P_memLp (hV : Test V) : MemLp (P N A V) 2 (levelMeasure N) := by
  obtain ⟨h,_,_,hl,he⟩ := hV.rescale (width_pos N A)
  exact memLp_incompleteEisensteinAtCusp N A h.continuous hl he

theorem P_invariant (V : ℝ → ℂ) (g : Gamma0Perm N) (z : ℍ) :
    P N A V (g • z) = P N A V z :=
  incompleteEisensteinAtCusp_invariant N A _ g z

theorem P_orthogonal (hV : Test V) :
    (P_memLp N A hV).toLp (P N A V) ∈ (cuspMassSubmodule N)ᗮ := by
  obtain ⟨h,_,_,hl,he⟩ := hV.rescale (width_pos N A)
  exact incompleteEisensteinAtCusp_mem_cusp_orthogonal N A h.continuous hl he

theorem P_unfold (hV : Test V) {F : ℍ → ℂ} (hf : Continuous F)
    (hi : ∀ (g : Gamma0Perm N) z, F (g • z) = F z) :
    R13.coeff N (P N A V) F =
      ∫ y in Ioi (0:ℝ), (y^2)⁻¹ • (V y * conj (mean N A F y)) := by
  let w := width N A
  let G (y : ℝ) := ∫ x in Ico (0:ℝ) w, F (A • upperFromCoordinates (x,y))
  let H (y : ℝ) := (y^2)⁻¹ • (V (y/w) * conj (G y))
  have hw : 0 < w := width_pos N A
  have hscale : (∫ y in Ioi (0:ℝ), H y) = w • (∫ y in Ioi (0:ℝ), H (w*y)) := by
    rw [integral_comp_mul_left_Ioi H 0 hw,mul_zero,smul_smul,mul_inv_cancel₀ hw.ne',one_smul]
  have he : R13.coeff N (P N A V) F = ∫ y in Ioi (0:ℝ), H y := by
    obtain ⟨h,_,_,hl,he⟩ := hV.rescale hw
    exact incompleteEisensteinAtCusp_pair_mean N A h.continuous hf hi hl he
  rw [he,hscale,← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change w • ((w*y)^2)⁻¹ • (V (w*y/w) * conj (G (w*y))) =
    (y^2)⁻¹ • (V y * conj ((w:ℂ)⁻¹ * G (w*y)))
  have hw' : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [mul_div_cancel_left₀ _ hw.ne']
  simp only [Complex.real_smul,map_mul,map_inv₀,Complex.conj_ofReal,
    Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_mul]
  field_simp

theorem mean_one (y : ℝ) : mean N A (fun _ => 1) y = 1 := by
  have hw := width_pos N A
  simp [mean,Measure.real,Real.volume_Ico,ENNReal.toReal_ofReal hw.le,hw.ne']

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14Width

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate MatrixGroups Topology
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
noncomputable section
namespace R14
namespace Cusps
open R13Mass Matrix
variable {N : ℕ} 

variable [NeZero N]

theorem width_dvd (a : SL(2,ℤ)) (k : ℕ) :
    gamma0CuspWidth N a ∣ k ↔ (bottom N a⁻¹).1^2 * (k:ZMod N) = 0 := by
  rw [← Int.natCast_dvd_natCast,← gamma0_conjugate_translation_mem_iff (NeZero.pos N),
    CongruenceSubgroup.Gamma0_mem,modular_conjugate_translation_bottom_left]
  have hb : (bottom N a⁻¹).1 = -(a 1 0:ZMod N) := by
    simp [bottom,Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  rw [hb,neg_sq,Int.cast_mul,Int.cast_neg,Int.cast_pow,Int.cast_natCast,neg_mul,neg_eq_zero]

theorem width_equiv {a b : SL(2,ℤ)}
    (h : ∃ u : (ZMod N)ˣ, (bottom N a⁻¹).1 * u = (bottom N b⁻¹).1) :
    gamma0CuspWidth N a = gamma0CuspWidth N b := by
  obtain ⟨u,hu⟩ := h
  have he (k : ℕ) : gamma0CuspWidth N a ∣ k ↔ gamma0CuspWidth N b ∣ k := by
    rw [width_dvd,width_dvd,← hu,mul_pow,mul_right_comm]
    exact (IsUnit.mul_left_eq_zero (u.isUnit.pow 2)).symm
  exact Nat.dvd_antisymm ((he _).mpr (dvd_refl _)) ((he _).mp (dvd_refl _))

def width (c : Label N) : ℝ := gamma0CuspWidth N (rep c)

theorem width_pos (c : Label N) : 0 < width c := by
  unfold width
  exact_mod_cast gamma0CuspWidth_pos (NeZero.pos N) _

theorem width_chart (a : SL(2,ℤ)) :
    width (gamma0CuspAt N a) = R14Mellin.width N a := by
  obtain ⟨u,x,h⟩ := (related_iff _ _).mp (represented (N:=N) a)
  exact congrArg Nat.cast (width_equiv (a:=rep (gamma0CuspAt N a)) (b:=a)
    (N:=N) ⟨u,congrArg Prod.fst h⟩)

theorem width_move (u : (ZMod N)ˣ) (c : Label N) : width (move u c) = width c := by
  obtain ⟨v,x,h⟩ := (related_iff _ _).mp (move_rep u c)
  exact congrArg Nat.cast (width_equiv (a:=rep (move u c)) (b:=rep c)
    (N:=N) ⟨v,congrArg Prod.fst h⟩)

variable [Fintype (Label N)]
namespace Frame
variable (B : Frame N)

def f (i c : Label N) := B.U i c / (Real.sqrt (width c) : ℂ)

theorem mode (i : Label N) : Mode (B.χ i) (B.f i) := by
  intro u c
  unfold f U
  rw [width_move,show (B.basis i) (move u c) = B.χ i u * (B.basis i) c from B.eigen i u c,
    mul_div_assoc]

end Frame
end Cusps
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14Standard

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate MatrixGroups Topology
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
noncomputable section
namespace R14
namespace Cusps
open R13Mass Matrix
variable {N : ℕ} 
variable [NeZero N] [Fintype (Label N)]
open scoped Classical
namespace Frame
variable (B : Frame N)

def phase (c : Label N) (s : ℂ) := (width c:ℂ)^s / (Real.sqrt (width c):ℂ)

def std (i : Label N) (s : ℂ) (z : ℍ) :=
  (factor (B.χ i) s)⁻¹ * completed (weight (B.f i)) z s

def incoming (i : Label N) (s : ℂ) (c : Label N) := B.U i c * phase c s

def dual (i : Label N) (s : ℂ) (c : Label N) := conj (B.U i c) / phase c s

def outgoing (i : Label N) (s : ℂ) (g : SL(2,ℤ)) :=
  (factor (B.χ i) s)⁻¹ * outTerm (translate (weight (B.f i)) g) s *
    (R14Mellin.width N g:ℂ)^(1-s)

def diag (g : SL(2,ℤ)) (s : ℂ) :=
  ∑ i, B.dual i s (gamma0CuspAt N g) * B.outgoing i s g

theorem phase_ne (c : Label N) (s : ℂ) : phase c s ≠ 0 := by
  have hp := width_pos c
  exact div_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr hp.ne')))
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne')

theorem phase_unit (c : Label N) {s : ℂ} (hs : s.re = 1/2) : ‖phase c s‖ = 1 := by
  rw [phase,norm_div,Complex.norm_cpow_eq_rpow_re_of_pos (width_pos c),hs,← Real.sqrt_eq_rpow,
    Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),div_self (Real.sqrt_pos.mpr (width_pos c)).ne']

theorem dual_eq (i : Label N) {s : ℂ} (hs : s.re = 1/2) (c : Label N) :
    B.dual i s c = conj (B.incoming i s c) := by
  rw [dual,incoming,map_mul,div_eq_mul_inv,Complex.inv_eq_conj (phase_unit c hs)]

theorem mixed (c d : Label N) (s : ℂ) :
    ∑ i, B.dual i s c * B.incoming i s d = if c=d then 1 else 0 := by
  calc
    _ = (∑ i, conj (B.U i c)*B.U i d) * (phase d s / phase c s) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      unfold dual incoming
      ring
    _ = _ := by
      rw [B.columns]
      split
      · subst d; rw [div_self (phase_ne _ _),one_mul]
      · rw [zero_mul]

theorem in_eq (g : SL(2,ℤ)) (i : Label N) {s : ℂ} (hs : 1/2 ≤ s.re) (he : s ≠ 1/2) :
    (factor (B.χ i) s)⁻¹ * inTerm (translate (weight (B.f i)) g) s *
      (R14Mellin.width N g:ℂ)^s = B.incoming i s (gamma0CuspAt N g) := by
  rw [(B.mode i).in_term,inv_mul_cancel_left₀ (factor_ne _ hs he),incoming,phase,f,width_chart]
  ring

end Frame
end Cusps
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14RowsCircle

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.R14
open R10Petersson BilateralLocal.Petersson
noncomputable section

theorem circle_tsum {ι : Type*} [Countable ι] {A : ι → ℂ}
    (h : Summable (fun i => ‖A i‖)) (k : ι → ℤ) (m : ℤ) :
    circleMode (fun x => ∑' i, A i * cuspPhase (k i) x) m =
      ∑' i, if k i = m then A i else 0 := by
  let F (i : ι) (x : ℝ) := A i * cuspPhase (k i - m) x
  have hi (i : ι) : IntegrableOn (F i) (Ico (0:ℝ) 1) :=
    ((show Continuous (F i) by unfold F cuspPhase; fun_prop).continuousOn.integrableOn_compact
    isCompact_Icc).mono_set Ico_subset_Icc_self
  have hsum : Summable (fun i => ∫ x in Ico (0:ℝ) 1, ‖F i x‖) := by
    refine h.congr fun i => ?_
    simp [F,cuspPhase_norm,Measure.real]
  have he (x : ℝ) : (∑' i, A i * cuspPhase (k i) x) * cuspPhase (-m) x = ∑' i, F i x := by
    rw [← tsum_mul_right]
    apply tsum_congr
    intro i
    unfold F
    rw [mul_assoc,cuspPhase,cuspPhase,cuspPhase,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [circleMode,intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc]
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hi hsum]
  exact tsum_congr fun i => by simp [F,integral_const_mul,integral_cuspPhase,sub_eq_zero]

variable {N : ℕ} [NeZero N]

def pitch (w : ℕ) (p : Index) : ℤ := w * ((p.1.val:ℤ) * p.2.val)

theorem pitch_ne_zero {w : ℕ} (hw : 0 < w) (p : Index) : pitch w p ≠ 0 :=
  mul_ne_zero (Int.ofNat_ne_zero.mpr hw.ne')
    (mul_ne_zero (Int.ofNat_ne_zero.mpr p.1.property.ne') p.2.property)

theorem horo_coor (x : ℝ) {y : ℝ} (hy : 0 < y) :
    upperFromCoordinates (x,y) = horocyclePoint x y hy :=
  UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x,y⟩) hy

theorem mode_shift (Φ : Weight N) (s : ℂ) {y : ℝ} (hy : 0 < y) (w : ℕ) (u x : ℝ) (p : Index) :
    mode Φ (upperFromCoordinates (w*x+u,y)) s p =
      mode Φ (upperFromCoordinates (u,y)) s p * cuspPhase (pitch w p) (x/N) := by
  rw [horo_coor _ hy,horo_coor _ hy,mode,mode]
  have he (a : ℝ) : (horocyclePoint a y hy).im = y := rfl
  have hr (a : ℝ) : (horocyclePoint a y hy).re = a := rfl
  rw [he,he,hr,hr,mul_assoc _ (cuspPhase _ _) (cuspPhase _ _),cuspPhase,cuspPhase,cuspPhase,← Complex.exp_add]
  congr 2
  unfold pitch
  push_cast
  ring

theorem tail_horo_cont (Φ : Weight N) (s : ℂ) {y : ℝ} (hy : 0 < y) (w : ℕ) (u : ℝ) :
    Continuous (fun x : ℝ => tail Φ (upperFromCoordinates (w*x+u,y)) s) := by
  simp_rw [tail,mode_shift Φ s hy]
  refine continuous_tsum (fun p => ?_) (mode_sum Φ (upperFromCoordinates (u,y)) s) ?_
  · unfold cuspPhase
    fun_prop
  · intro p x
    rw [norm_mul,cuspPhase_norm,mul_one]

theorem tail_circle (Φ : Weight N) (s : ℂ) {y : ℝ} (hy : 0 < y) (w : ℕ) (u : ℝ)
    (hp : Function.Periodic (fun x : ℝ => tail Φ (upperFromCoordinates (w*x+u,y)) s) 1)
    (m : ℤ) :
    circleMode (fun x : ℝ => tail Φ (upperFromCoordinates (w*x+u,y)) s) m =
      ∑' p : Index, if pitch w p = N*m then mode Φ (upperFromCoordinates (u,y)) s p else 0 := by
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [← circleMode_mul (NeZero.pos N) m (tail_horo_cont Φ s hy w u) hp]
  simp_rw [tail,mode_shift Φ s hy,mul_div_cancel_left₀ _ hN]
  exact circle_tsum (mode_sum Φ (upperFromCoordinates (u,y)) s) (pitch w) (N*m)

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RowsMean

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.R14
open R10Petersson BilateralLocal.Petersson
noncomputable section
variable {N : ℕ} [NeZero N]

theorem completed_horo (Φ : Weight N) (s : ℂ) {y : ℝ} (hy : 0 < y) (a : ℝ) :
    completed Φ (upperFromCoordinates (a,y)) s =
      (inTerm Φ s * (y:ℂ)^s + outTerm Φ s * (y:ℂ)^(1-s)) +
        tail Φ (upperFromCoordinates (a,y)) s := by
  rw [completed,horo_coor _ hy]
  rfl

theorem tail_periodic (Φ : Weight N) (s : ℂ) {y : ℝ} (hy : 0 < y) (w : ℕ) (u : ℝ)
    (hp : Function.Periodic (fun x : ℝ => completed Φ (upperFromCoordinates (w*x+u,y)) s) 1) :
    Function.Periodic (fun x : ℝ => tail Φ (upperFromCoordinates (w*x+u,y)) s) 1 := by
  intro x
  have he := hp x
  simp only [completed_horo Φ s hy,add_right_inj] at he
  exact he

theorem tail_mean (Φ : Weight N) (s : ℂ) {y : ℝ} (hy : 0 < y) {w : ℕ} (hw : 0 < w) (u : ℝ)
    (hp : Function.Periodic (fun x : ℝ => completed Φ (upperFromCoordinates (w*x+u,y)) s) 1) :
    (∫ x in (0:ℝ)..1, tail Φ (upperFromCoordinates (w*x+u,y)) s) = 0 := by
  have h := tail_circle Φ s hy w u (tail_periodic Φ s hy w u hp) 0
  simpa [circleMode,cuspPhase,pitch_ne_zero hw] using h

theorem completed_mean (Φ : Weight N) (s : ℂ) {y : ℝ} (hy : 0 < y) {w : ℕ} (hw : 0 < w) (u : ℝ)
    (hp : Function.Periodic (fun x : ℝ => completed Φ (upperFromCoordinates (w*x+u,y)) s) 1) :
    (∫ x in (0:ℝ)..1, completed Φ (upperFromCoordinates (w*x+u,y)) s) =
      inTerm Φ s * (y:ℂ)^s + outTerm Φ s * (y:ℂ)^(1-s) := by
  simp_rw [completed_horo Φ s hy]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((tail_horo_cont Φ s hy w u).intervalIntegrable 0 1),tail_mean Φ s hy hw u hp,
    intervalIntegral.integral_const,sub_zero,one_smul,add_zero]

theorem completed_circle (Φ : Weight N) (s : ℂ) {y : ℝ} (hy : 0 < y) (w : ℕ) (u : ℝ)
    (hp : Function.Periodic (fun x : ℝ => completed Φ (upperFromCoordinates (w*x+u,y)) s) 1)
    {m : ℤ} (hm : m ≠ 0) :
    circleMode (fun x : ℝ => completed Φ (upperFromCoordinates (w*x+u,y)) s) m =
      ∑' p : Index, if pitch w p = N*m then mode Φ (upperFromCoordinates (u,y)) s p else 0 := by
  rw [← tail_circle Φ s hy w u (tail_periodic Φ s hy w u hp) m]
  have hc : Continuous (cuspPhase (-m)) := by unfold cuspPhase; fun_prop
  have hz : (∫ x in (0:ℝ)..1, cuspPhase (-m) x) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc,
      integral_cuspPhase,ite_eq_right (neg_ne_zero.mpr hm)]
  unfold circleMode
  simp_rw [completed_horo Φ s hy,add_mul _ (tail Φ _ _) _]
  have hA : Continuous (fun x : ℝ =>
      (inTerm Φ s * (y:ℂ)^s + outTerm Φ s * (y:ℂ)^(1-s)) * cuspPhase (-m) x) :=
    continuous_const.mul hc
  have hB : Continuous (fun x : ℝ =>
      tail Φ (upperFromCoordinates (w*x+u,y)) s * cuspPhase (-m) x) :=
    (tail_horo_cont Φ s hy w u).mul hc
  rw [intervalIntegral.integral_add (hA.intervalIntegrable 0 1) (hB.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul,hz,mul_zero,zero_add]

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R13MassConstant

-/
section
open Filter MeasureTheory Set
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Pointwise InnerProductSpace Topology
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open BilateralLocal.Petersson
noncomputable section

theorem radial_laplacian_one (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (w : ℍ) :
    radial (cuspRadialPositiveLaplacian k) (fun _ => 1) w = 0 := by
  have h := cuspRadialChartKernel_green k hk w hr hCut (fun _ => 1) continuousOn_const
    (fun _ _ => differentiableAt_const _) (by simp; exact continuousOn_const)
  simp [Complex.real_smul] at h
  refine Eq.trans ?_ h.symm
  apply integral_congr_ae
  filter_upwards with z
  rw [cuspRadialArgument_symm w.re w.im z.re z.im,mul_one]

variable {N : ℕ} [NeZero N]

theorem radial_integral {f : ℍ → ℂ} (hf : Basic N f) (k : ℝ → ℝ) (hk : Continuous k)
    {r : ℝ} (hr : 0 ≤ r) (hc : ∀ t > Real.cosh r, k t = 0) {c : ℂ}
    (he : ∀ z, radial k (fun _ => 1) z = c) :
    (∫ z, radial k f z ∂cuspDomainMeasure N) =
      (∫ z, f z ∂cuspDomainMeasure N) * star c := by
  let _ : IsFiniteMeasure (cuspDomainMeasure N) := r12_spec_level_finite N
  have h := cuspRadialSmoothing_pair_symm N k f (fun _ => 1) hk hf.continuous
    continuous_const hr hc hf.invariant (fun _ _ => rfl) hf.memLp (memLp_const _)
  unfold radial at he ⊢
  simpa only [he,star_one,mul_one,integral_mul_const,cuspDomainMeasure] using h

theorem physical_integral_zero {w : ℂ} (hw : w ≠ 0) (u : cuspResolventEigenspace N w) :
    (∫ z, physical hw u z ∂cuspDomainMeasure N) = 0 := by
  by_cases hu : u.val = 0
  · have h : u = 0 := Subtype.ext hu
    simp [h]
  have hp := cuspResolvent_eigenvalue_re_pos N hw hu (Module.End.mem_eigenspace_iff.mp u.property)
  have hn : w⁻¹ - 1 ≠ 0 := fun h => by simp [h] at hp
  have hf : Basic N (physical hw u) := (point hw u).smooth.basic
  obtain ⟨k,hk,_,hc,hm⟩ := exists_normalized_cuspRadialKernel (r:=1) (by norm_num)
  have hk₂ : ContDiff ℝ 2 k := hk.of_le (by norm_num)
  have hz := radial_integral hf _ (cuspRadialPositiveLaplacian_continuous k hk₂) zero_le_one
    (cuspRadialPositiveLaplacian_zero k hc) (radial_laplacian_one k hk₂ zero_le_one hc)
  have ho := radial_integral hf k hk.continuous zero_le_one hc
    (fun z => (cuspRadialSmoothing_mass (fun t => (k t:ℂ)) z).trans hm)
  rw [physical_eqn hw u k (hk.of_le (by norm_num)) 1 zero_le_one hc] at hz
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,ho,star_one,mul_one,star_zero,mul_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left hn

theorem constant_orthogonal (P : Lp ℂ 2 (levelMeasure N))
    (hP : (P : ℍ → ℂ) =ᵐ[levelMeasure N] fun _ => 1) :
    P ∈ (cuspMassSubmodule N)ᗮ := by
  let K := cuspMassSubmodule N
  let J : cuspDomainLp N := P
  let Q := K.orthogonalProjectionOnto J
  obtain ⟨B,hB⟩ := exists_cuspMaassHilbertBasis N
  have hCoef (i : CuspMaassIndex N) : ⟪Q,B i⟫_ℂ = 0 := by
    let u : cuspResolventEigenspace N i.1.val := ⟨B i,hB i⟩
    refine Eq.trans (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ J) ?_
    rw [L2.inner_def]
    refine Eq.trans ?_ (physical_integral_zero i.1.property u)
    apply integral_congr_ae
    have he : (J : ℍ → ℂ) =ᵐ[cuspDomainMeasure N] fun _ => 1 := hP
    filter_upwards [he,(point i.1.property u).ae_eq_domain] with z hz hz'
    rw [RCLike.inner_apply,hz,map_one,mul_one]
    exact hz'
  have hQ : Q = 0 := by
    have hh := (B.hasSum_inner_mul_inner Q Q).tsum_eq
    simp only [hCoef,zero_mul,tsum_zero] at hh
    exact inner_self_eq_zero.mp hh.symm
  have hZero : K.starProjection J = 0 := congrArg (fun k : K => (k : cuspDomainLp N)) hQ
  exact K.starProjection_apply_eq_zero_iff.mp hZero

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13Bessel

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS R12
open scoped MatrixGroups Topology
namespace R13

def Bessel (N : ℕ) {ι : Type} [MeasurableSpace ι] (μ : Measure ι) (F : ι → ℍ → ℂ) : Prop :=
  ∀ G : ℍ → ℂ, Measurable G → ∀ A : ℝ, 0 ≤ A → (∀ z, ‖G z‖ ≤ A) →
     Integrable (fun i => ‖coeff N G (F i)‖^2) μ ∧
     (∫ i, ‖coeff N G (F i)‖^2 ∂μ) ≤ A^2 * (levelMeasure N).real univ

end R13
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13WaveHeight

-/
section
open MeasureTheory Set Filter
open scoped ENNReal UpperHalfPlane Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open BilateralLocal.Petersson
noncomputable section

theorem modular_height_integrable {p : ℝ} (hp : p < 1) :
    IntegrableOn (fun z : ℍ => z.im ^ p) ModularGroup.fdo := by
  have hm : Measurable (fun z : ℍ => z.im ^ p) :=
    UpperHalfPlane.continuous_im.measurable.pow_const _
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun z => Real.rpow_nonneg z.im_pos.le p)).2 ?_⟩
  rw [hyperbolic_setLIntegral_coordinates ModularGroup.isOpen_fdo.measurableSet (fun z => ENNReal.ofReal (z.im ^ p))
    (ENNReal.measurable_ofReal.comp hm)]
  have hs : upperCoordinates '' ModularGroup.fdo ⊆
      Icc (-(1/2):ℝ) (1/2) ×ˢ Ioi (1/2:ℝ) := by
    rintro _ ⟨z,hz,rfl⟩
    have h : |z.re| < 1/2 := hz.2
    refine ⟨⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩,?_⟩
    change 1/2 < z.im
    by_contra! hn
    have he := pow_le_pow_left₀ z.im_pos.le hn 2
    nlinarith only [he, ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hz]
  apply lt_of_le_of_lt (lintegral_mono_set hs)
  rw [Measure.volume_eq_prod, setLIntegral_prod_symm _]
  · have hInt : IntegrableOn (fun y : ℝ => y ^ (p-2)) (Ioi (1/2:ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith only [hp]) (by norm_num)
    refine lt_of_eq_of_lt (lintegral_congr_ae (g := fun y : ℝ => ENNReal.ofReal (y ^ (p-2))) ?_) ?_
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
      have hy' : 0 < y := (by norm_num : (0:ℝ) < 1/2).trans hy
      have hEval (x : ℝ) : (upperFromCoordinates (x,y)).im = y := by
        simp [upperFromCoordinates, UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x,y⟩) hy']
      simp only [hEval, setLIntegral_const, Real.volume_Icc]
      norm_num
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast y 2, Nat.cast_ofNat,
        ← div_eq_inv_mul, ← Real.rpow_sub hy']
    · exact lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun y _ =>
        Real.ofReal_le_eNorm _) hInt.hasFiniteIntegral
  · apply Measurable.aemeasurable
    exact (ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const 2).inv)).mul
      ((ENNReal.measurable_ofReal.comp hm).comp measurable_upperFromCoordinates)

theorem modular_weight_integrable (a b : ℝ) :
    IntegrableOn (fun z : ℍ => a + b * Real.sqrt z.im) ModularGroup.fdo := by
  have hz := modular_height_integrable (by norm_num : (0:ℝ) < 1)
  simp only [Real.rpow_zero] at hz
  have hh := modular_height_integrable (by norm_num : (1/2:ℝ) < 1)
  simp_rw [Real.sqrt_eq_rpow]
  simpa only [mul_one,Pi.add_def,IntegrableOn] using (hz.const_mul a).add (hh.const_mul b)

def tileMajorant (g : ModularPermGroup) (a b : ℝ) (z : ℍ) : ℝ :=
  (g • ModularGroup.fdo).indicator (fun w => a + b * Real.sqrt (g⁻¹ • w).im) z

theorem tileMajorant_integrable (g : ModularPermGroup) (a b : ℝ) :
    Integrable (tileMajorant g a b) := by
  apply IntegrableOn.integrable_indicator _ (ModularGroup.isOpen_fdo.measurableSet.const_smul g)
  apply ((measurePreserving_smul g (volume : Measure ℍ)).integrableOn_image
    (measurableEmbedding_const_smul g)).mpr
  simpa only [Function.comp_def,inv_smul_smul] using modular_weight_integrable a b

variable {N : ℕ} [NeZero N] {F : ℝ → ℍ → ℂ} {a b : ℝ}

theorem majorant_of_weights (h : ∀ i : Gamma0VolumeTile N, ∃ A B : ℝ,
    0 ≤ A ∧ 0 ≤ B ∧ ∀ t ∈ Icc a b, ∀ z ∈ ModularGroup.fdo,
    ‖F t (rightCosetRep (Gamma0Perm N) i • z)‖ ≤ A + B * Real.sqrt z.im) :
    ∃ W : ℍ → ℝ, (∀ z, 0 ≤ W z) ∧ Integrable W (levelMeasure N) ∧
      ∀ᵐ z ∂levelMeasure N, ∀ t ∈ Icc a b, ‖F t z‖ ≤ W z := by
  classical
  let _ : Fintype (Gamma0VolumeTile N) := Fintype.ofFinite _
  choose A B hA hB hle using h
  let g := rightCosetRep (Gamma0Perm N)
  let w (i : Gamma0VolumeTile N) := tileMajorant (g i) (A i) (B i)
  have hw (i : Gamma0VolumeTile N) (z : ℍ) : 0 ≤ w i z :=
    Set.indicator_nonneg (fun z _ => add_nonneg (hA i) (mul_nonneg (hB i) (Real.sqrt_nonneg _))) _
  refine ⟨fun z => ∑ i, w i z,fun z => Finset.sum_nonneg fun i _ => hw i z,
    (integrable_finsetSum _ (f := w) fun i _ => tileMajorant_integrable _ _ _).mono_measure
      Measure.restrict_le_self,?_⟩
  have hm : MeasurableSet (gamma0FundamentalDomain N) :=
    MeasurableSet.iUnion fun i => ModularGroup.isOpen_fdo.measurableSet.const_smul (g i)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℍ)) hm] with z hz
  intro t ht
  obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hz
  apply le_trans _ (Finset.single_le_sum (f := fun j => w j (g i • y))
    (fun j _ => hw j _) (Finset.mem_univ i))
  have hy' : g i • y ∈ g i • ModularGroup.fdo := ⟨y,hy,rfl⟩
  unfold w tileMajorant
  rw [Set.indicator_of_mem hy',inv_smul_smul]
  exact hle i t ht y hy

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R13Wave

-/
section
open MeasureTheory Set Filter
open scoped ENNReal UpperHalfPlane Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open BilateralLocal.Petersson
noncomputable section

theorem powerEdge_norm (x : ℝ) (a : ℂ) {Y : ℝ} (hY : 0 < Y) :
    ‖powerEdge x a Y‖ = ‖a‖ * Real.sqrt Y := by
  rw [powerEdge,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hY,Real.sqrt_eq_rpow]
  norm_num [Complex.inv_re]

variable {N : ℕ} {F G : ℝ → ℍ → ℂ} {k : ℂ} {a b : ℝ}

theorem localX_mem [NeZero N] (j : Mouth N) (u : Fin (spanT j)) {x : ℝ} (hx : |x| ≤ 1/2) :
    localX j u.val x ∈ Icc (0:ℝ) 1 := by
  have hu : (u.val:ℝ)+1 ≤ (spanT j:ℝ) := by exact_mod_cast u.isLt
  have hw := spanT_real j
  rw [localX, ← mul_add, ← div_eq_inv_mul,mem_Icc]
  constructor
  · exact div_nonneg (by linarith [(abs_le.mp hx).1, Nat.cast_nonneg (α := ℝ) u.val]) hw.le
  · rw [div_le_iff₀ hw]
    linarith [(abs_le.mp hx).2]

theorem PhysicalBox.high [NeZero N] (P : PhysicalBox N F a b) (j : Mouth N)
    (u : Fin (spanT j)) {t : ℝ} (ht : t ∈ Icc a b) {z : ℍ}
    (hz : z ∈ ModularGroup.fdo) (hy : (spanT j:ℝ) ≤ z.im) :
    ‖F t (rightCosetRep (Gamma0Perm N) (slice ⟨j,u⟩) • z)‖ ≤
      P.cap + (‖P.a j t‖ + ‖P.b j t‖) * Real.sqrt z.im := by
  let Y := z.im / spanT j
  let X := localX j u.val z.re
  have hw := spanT_real j
  have hY : 1 ≤ Y := (one_le_div hw).mpr hy
  have hY' : 0 < Y := zero_lt_one.trans_le hY
  have hYZ : Y ≤ z.im := div_le_self (z.im_pos.le) (by exact_mod_cast spanT_pos j)
  have hx : X ∈ Icc (0:ℝ) 1 := localX_mem j u (show |z.re| < 1/2 from hz.2).le
  have he : cuspPull (scaleCusp j) (F t) Y X =
      F t (rightCosetRep (Gamma0Perm N) (slice ⟨j,u⟩) • z) := by
    rw [normalized_pull (P.ambient t ht).invariant j u z.re hY',
      show (spanT j:ℝ)*Y=z.im by exact mul_div_cancel₀ _ hw.ne', gamma0TilePullback]
    exact congrArg (fun w => F t (rightCosetRep (Gamma0Perm N) (slice ⟨j,u⟩) • w))
      (upperFromCoordinates_upperCoordinates z)
  let L := powerEdge t (P.a j t) Y
  let R := powerEdge (-t) (P.b j t) Y
  let D := remainder (scaleCusp j) (F t) t (P.a j t) (P.b j t) Y X
  have hd : ‖D‖ ≤ P.cap := (P.bound j t ht).size Y hY X hx
  have hsum : cuspPull (scaleCusp j) (F t) Y X = D + (L+R) := by
    unfold D remainder L R
    ring
  rw [← he,hsum]
  refine (norm_add_le _ _).trans (add_le_add hd ((norm_add_le _ _).trans ?_))
  rw [show ‖L‖ = _ from powerEdge_norm t (P.a j t) hY',
    show ‖R‖ = _ from powerEdge_norm (-t) (P.b j t) hY', ← add_mul]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hYZ) (by positivity)

theorem PhysicalBox.weight [NeZero N] (P : PhysicalBox N F a b)
    (hf : LocalFamily F) (ha : 0 < a) (i : Gamma0VolumeTile N) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t ∈ Icc a b, ∀ z ∈ ModularGroup.fdo,
      ‖F t (rightCosetRep (Gamma0Perm N) i • z)‖ ≤ A + B * Real.sqrt z.im := by
  obtain ⟨⟨j,u⟩,rfl⟩ := slice_surjective N i
  let g := rightCosetRep (Gamma0Perm N) (slice ⟨j,u⟩)
  obtain ⟨D,hD⟩ := hf.bound a b ha _
    ((modular_truncated_isCompact (spanT j)).image (continuous_const_smul g))
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((P.ha j).continuous.continuousOn (s := Icc a b))
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((P.hb j).continuous.continuousOn (s := Icc a b))
  refine ⟨max (max 0 D) P.cap, |A| + |B|, (le_max_left _ _).trans (le_max_left _ _),
    by positivity,?_⟩
  intro t ht z hz
  rcases le_total z.im (spanT j:ℝ) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact (hD t ht _ ⟨z,⟨ModularGroup.fdo_subset_fd hz,h⟩,rfl⟩).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · exact (P.high j u ht hz h).trans (add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_right
      (add_le_add ((hA t ht).trans (le_abs_self _)) ((hB t ht).trans (le_abs_self _)))
      (Real.sqrt_nonneg _)))

theorem PhysicalPair.majorant (h : PhysicalPair N F G k) (ha : 0 < a) :
    ∃ W : ℍ → ℝ, (∀ z, 0 ≤ W z) ∧ Integrable W (levelMeasure N) ∧
      ∀ᵐ z ∂levelMeasure N, ∀ t ∈ Icc a b, ‖F t z‖ ≤ W z := by
  obtain ⟨hf,_,hN,hp⟩ := h
  obtain ⟨P,_,_⟩ := hp a b ha
  exact majorant_of_weights (P.weight hf ha)

theorem PhysicalPair.integrable (h : PhysicalPair N F G k) {t : ℝ} (ht : 0 < t) :
    Integrable (F t) (levelMeasure N) := by
  obtain ⟨W,_,hW,hw⟩ := h.majorant (b := t) ht
  exact hW.mono' h.1.meas.of_uncurry_left.aestronglyMeasurable
    (hw.mono fun _ hz => hz t ⟨le_rfl,le_rfl⟩)

theorem PhysicalPair.joint_integrable (h : PhysicalPair N F G k) (ha : 0 < a)
    {S : Set ℝ} (hm : MeasurableSet S) (hs : S ⊆ Icc a b) :
    Integrable (Function.uncurry F) ((volume.restrict S).prod (levelMeasure N)) := by
  let _ : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono hs))
  obtain ⟨W,_,hW,hw⟩ := h.majorant (b := b) ha
  let _ : SFinite (levelMeasure N) := by unfold levelMeasure; infer_instance
  refine (hW.comp_snd _).mono' h.1.meas.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hm),
    Measure.quasiMeasurePreserving_snd.ae hw] with p hp hz
  exact hz p.1 (hs hp)

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R13ContCoeff

-/
section
open Set Filter MeasureTheory
open scoped ENNReal UpperHalfPlane ComplexConjugate InnerProductSpace
namespace Goldbach.Dyadic2k.HighModulus.R13
open BilateralLocal BilateralLocal.Petersson R9MS
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N : ℕ}
  {c : R8Cover ν} {F : Ω → ℍ → ℂ} {G : ℍ → ℂ}

theorem coeff_measurable (N : ℕ) (hF : Measurable (Function.uncurry F))
    (hG : Measurable G) : Measurable (fun i => coeff N G (F i)) := by
  let _ : SFinite (levelMeasure N) := by unfold levelMeasure; infer_instance
  have h : Measurable (fun p : Ω × ℍ => G p.2 * conj (F p.1 p.2)) :=
    (hG.comp measurable_snd).mul (Complex.continuous_conj.measurable.comp hF)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := levelMeasure N)).measurable

theorem coeff_wave (q : R9Atlas c)
    (hp : ∀ b, ∃ k, PhysicalPair N (q.channel F b) (q.channel F b) k)
    (hF : Measurable (Function.uncurry F)) (v : c.Slice)
    (hG : Measurable G) (hb : ∃ A : ℝ, ∀ z, ‖G z‖ ≤ A) :
    Integrable (fun i => coeff N G (F i)) (ν.restrict v.S) ∧
      (∫ i in v.S, coeff N G (F i) ∂ν) = coeff N G (v.wave F) := by
  let _ : SFinite (levelMeasure N) := by unfold levelMeasure; infer_instance
  let b := q.tag v.j
  let T := q.pull v
  let _ : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono (q.pull_sub v)))
  obtain ⟨k,hk⟩ := hp b
  obtain ⟨A,hA⟩ := hb
  let H (t : ℝ) (z : ℍ) := G z * conj (F (q.e b t) z)
  have hm : Measurable (Function.uncurry H) := (hG.comp measurable_snd).mul
    (Complex.continuous_conj.measurable.comp hk.1.meas)
  have hi : Integrable (Function.uncurry H) ((volume.restrict T).prod (levelMeasure N)) := by
    apply ((hk.joint_integrable (q.pos v.j) (q.measurable_pull v) (q.pull_sub v)).norm.const_mul A).mono'
      hm.aestronglyMeasurable
    filter_upwards with p
    simp only [Function.uncurry,H,norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hA p.2) (norm_nonneg _)
  have hm' := coeff_measurable N hF hG
  rw [q.slice_restrict v]
  refine ⟨(integrable_map_measure hm'.aestronglyMeasurable (q.meas _).aemeasurable).mpr
    hi.integral_prod_left,?_⟩
  rw [integral_map (q.meas _).aemeasurable hm'.aestronglyMeasurable]
  refine (integral_integral_swap hi).trans ?_
  apply integral_congr_ae
  filter_upwards with z
  simp only [H,integral_const_mul,integral_conj,q.wave v hF z,b,T]

theorem coeff_adjoint (q : R9Atlas c)
    (hp : ∀ b, ∃ k, PhysicalPair N (q.channel F b) (q.channel F b) k)
    (hF : Measurable (Function.uncurry F))
    (J : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (levelMeasure N))
    (hJ : ∀ v : c.Slice, (J v.vec : ℍ → ℂ) =ᵐ[levelMeasure N] v.wave F)
    (hG : Measurable G) (hb : ∃ A : ℝ, ∀ z, ‖G z‖ ≤ A)
    (P : Lp ℂ 2 (levelMeasure N)) (hP : (P : ℍ → ℂ) =ᵐ[levelMeasure N] G) :
    (J.toContinuousLinearMap.adjoint P : Ω → ℂ) =ᵐ[ν] fun i => coeff N G (F i) := by
  let U := J.toContinuousLinearMap.adjoint P
  have hl (j : ℕ) : (U : Ω → ℂ) =ᵐ[ν.restrict (c.D j)] fun i => coeff N G (F i) := by
    have hU : Integrable (U : Ω → ℂ) (ν.restrict (c.D j)) :=
      integrableOn_Lp_of_measure_ne_top U (by norm_num) (c.fin j)
    let v : c.Slice := ⟨c.D j,j,subset_refl _,c.meas j⟩
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hU (coeff_wave q hp hF v hG hb).1
    intro T hT _
    rw [Measure.restrict_restrict hT]
    let w : c.Slice := ⟨T ∩ c.D j,j,inter_subset_right,hT.inter (c.meas j)⟩
    refine (L2.inner_indicatorConstLp_one w.ms w.fin U).symm.trans ?_
    refine (J.toContinuousLinearMap.adjoint_inner_right w.vec P).trans ?_
    refine Eq.trans ?_ (coeff_wave q hp hF w hG hb).2.symm
    change ⟪J w.vec,P⟫_ℂ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hJ w,hP] with z hz hpz
    rw [RCLike.inner_apply,hz,hpz]
  have hh : ∀ᵐ i ∂ν, ∀ j, i ∈ c.D j → U i = coeff N G (F i) :=
    ae_all_iff.mpr fun j => (ae_restrict_iff' (c.meas j)).mp (hl j)
  filter_upwards [c.cover,hh] with i hi he
  obtain ⟨j,hj⟩ := hi
  exact he j hj

end
end Goldbach.Dyadic2k.HighModulus.R13
end

/- Source module R13Cont

-/
section
open MeasureTheory Set Filter
open scoped ENNReal UpperHalfPlane ComplexConjugate InnerProductSpace
namespace Goldbach.Dyadic2k.HighModulus.R13
open BilateralLocal BilateralLocal.Petersson R9MS
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N : ℕ}
  {F : Ω → ℍ → ℂ} {G : ℍ → ℂ}

theorem norm_sq_of_ae (u : Lp ℂ 2 ν) {g : Ω → ℂ} (h : (u : Ω → ℂ) =ᵐ[ν] g) :
    Integrable (fun x => ‖g x‖ ^ 2) ν ∧ ‖u‖^2 = ∫ x, ‖g x‖ ^ 2 ∂ν := by
  have hi : Integrable (fun x => ‖u x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  refine ⟨hi.congr (h.mono fun x hx => by simp only [hx]),?_⟩
  rw [← real_inner_self_eq_norm_sq u, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [real_inner_self_eq_norm_sq,hx]

theorem bessel_adjoint [NeZero N]
    (J : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (levelMeasure N))
    (hJ : ∀ G : ℍ → ℂ, Measurable G → (∃ A : ℝ, ∀ z, ‖G z‖ ≤ A) →
      ∀ P : Lp ℂ 2 (levelMeasure N), (P : ℍ → ℂ) =ᵐ[levelMeasure N] G →
      (J.toContinuousLinearMap.adjoint P : Ω → ℂ) =ᵐ[ν] fun i => coeff N G (F i)) :
    Bessel N ν F := by
  intro G hG A _ hA
  let _ := r12_spec_level_finite N
  have hm : MemLp G 2 (levelMeasure N) :=
    MemLp.of_bound hG.aestronglyMeasurable A (Eventually.of_forall hA)
  let P := hm.toLp G
  let U := J.toContinuousLinearMap.adjoint P
  have he := hJ G hG ⟨A,hA⟩ P hm.coeFn_toLp
  obtain ⟨hi,hu⟩ := norm_sq_of_ae U he
  obtain ⟨hi',hp⟩ := norm_sq_of_ae P hm.coeFn_toLp
  have hle : ‖J.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact J.norm_toContinuousLinearMap_le
  have hc : ‖U‖ ≤ ‖P‖ := (J.toContinuousLinearMap.adjoint.le_opNorm P).trans
    (by simpa using mul_le_mul_of_nonneg_right hle (norm_nonneg P))
  refine ⟨hi,?_⟩
  rw [← hu]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) hc 2)
  rw [hp]
  apply le_trans (integral_mono hi' (integrable_const (A^2))
    (fun z => pow_le_pow_left₀ (norm_nonneg _) (hA z) 2))
  exact le_of_eq (by rw [integral_const,smul_eq_mul,mul_comm])

variable {r s : ℕ} [NeZero (r*s)] {ε : ℤ} (D : R9System r s ε)

theorem realize_cont (hp : let _ := D.mΩ; D.w.PairInput PhysicalPair) :
    let _ := D.mΩ
    ∃ J : Lp ℂ 2 D.p.ν →ₗᵢ[ℂ] Lp ℂ 2 (levelMeasure (r*s)),
      (∀ v : D.w.q.blocks.Slice, (J v.vec : ℍ → ℂ) =ᵐ[levelMeasure (r*s)] v.wave D.w.F) ∧
      ∀ G : ℍ → ℂ, Measurable G → (∃ A : ℝ, ∀ z, ‖G z‖ ≤ A) →
      ∀ P : Lp ℂ 2 (levelMeasure (r*s)), (P : ℍ → ℂ) =ᵐ[levelMeasure (r*s)] G →
      (J.toContinuousLinearMap.adjoint P : D.Ω → ℂ) =ᵐ[D.p.ν]
        fun i => coeff (r*s) G (D.w.F i) := by
  let _ := D.mΩ
  have hG : D.w.PairInput GreenPair := fun b d => (hp b d).greenPair
  have hf : Measurable (Function.uncurry D.w.F) := (D.w.incoming (D.w.family hG)).joint
  obtain ⟨J,hJ⟩ := (D.w.plancherel hG).isometry hf
  refine ⟨J,hJ,fun G h hb P hP => ?_⟩
  exact coeff_adjoint D.w.q.atlas (fun b => ⟨_,hp b b⟩) hf J hJ h hb P hP

theorem bessel_cont (hp : let _ := D.mΩ; D.w.PairInput PhysicalPair) :
    let _ := D.mΩ
    Bessel (r*s) D.p.ν D.w.F := by
  let _ := D.mΩ
  obtain ⟨J,_,hJ⟩ := realize_cont D hp
  exact bessel_adjoint J hJ

end
end Goldbach.Dyadic2k.HighModulus.R13
end

/- Source module R13ContRange

-/
section
open MeasureTheory Set Filter
open scoped ENNReal UpperHalfPlane ComplexConjugate InnerProductSpace
namespace Goldbach.Dyadic2k.HighModulus.R13
open BilateralLocal.Petersson
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N : ℕ}
  {F : Ω → ℍ → ℂ} {G : ℍ → ℂ} {c : R8Cover ν}
  (J : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (levelMeasure N))

theorem orth_cont_iff
    (hJ : ∀ v : c.Slice, (J v.vec : ℍ → ℂ) =ᵐ[levelMeasure N] v.wave F)
    (P : Lp ℂ 2 (levelMeasure N)) :
    (∀ U, ⟪J U,P⟫_ℂ = 0) ↔ ∀ v : c.Slice, coeff N P (v.wave F) = 0 := by
  have he (v : c.Slice) : ⟪J v.vec,P⟫_ℂ = coeff N P (v.wave F) := by
    rw [L2.inner_def,coeff]
    apply integral_congr_ae
    filter_upwards [hJ v] with w hw
    rw [RCLike.inner_apply,hw]
  constructor
  · exact fun h v => (he v).symm.trans (h v.vec)
  intro h U
  have h₀ : J.toContinuousLinearMap.adjoint P = 0 :=
    R8Cover.separates (c:=c) _ (fun v =>
      (J.toContinuousLinearMap.adjoint_inner_right v.vec P).trans ((he v).trans (h v)))
  exact (J.toContinuousLinearMap.adjoint_inner_right U P).symm.trans (by rw [h₀,inner_zero_right])

variable (hJ : ∀ G : ℍ → ℂ, Measurable G → (∃ A : ℝ, ∀ z, ‖G z‖ ≤ A) →
    ∀ P : Lp ℂ 2 (levelMeasure N), (P : ℍ → ℂ) =ᵐ[levelMeasure N] G →
    (J.toContinuousLinearMap.adjoint P : Ω → ℂ) =ᵐ[ν] fun i => coeff N G (F i))

theorem coeff_indicator {S : Set ℍ} (hS : MeasurableSet S) (f : ℍ → ℂ) :
    coeff N (S.indicator (fun _ => (1:ℂ))) f = conj (∫ z in S, f z ∂levelMeasure N) := by
  rw [coeff,← integral_conj,← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ S <;> simp [hz]

include hJ in
theorem contribution_cont (hG : Measurable G) (hb : ∃ A : ℝ, ∀ z, ‖G z‖ ≤ A)
    {P T : Lp ℂ 2 (levelMeasure N)} (hP : (P : ℍ → ℂ) =ᵐ[levelMeasure N] G)
    {S : Set ℍ} (hS : MeasurableSet S)
    (hT : (T : ℍ → ℂ) =ᵐ[levelMeasure N] S.indicator (fun _ => (1:ℂ))) :
    contribution N ν F G S = ⟪T,J (J.toContinuousLinearMap.adjoint P)⟫_ℂ := by
  have ht := hJ _ (measurable_const.indicator hS)
    ⟨1,fun z => by by_cases hz : z ∈ S <;> simp [hz]⟩ T hT
  refine Eq.trans ?_ (J.toContinuousLinearMap.adjoint_inner_left _ T)
  rw [L2.inner_def,contribution]
  apply integral_congr_ae
  filter_upwards [ht,hJ _ hG hb P hP] with i hi he
  rw [RCLike.inner_apply,hi,he,coeff_indicator hS,starRingEnd_self_apply]

include hJ in
theorem contribution_cont_integral [NeZero N] (hG : Measurable G)
    (hb : ∃ A : ℝ, ∀ z, ‖G z‖ ≤ A)
    (hm : MemLp G 2 (levelMeasure N)) {S : Set ℍ} (hS : MeasurableSet S) :
    contribution N ν F G S =
      ∫ w in S, (J (J.toContinuousLinearMap.adjoint (hm.toLp G))) w ∂levelMeasure N := by
  let _ := r12_spec_level_finite N
  have hμ : levelMeasure N S ≠ ∞ := (measure_lt_top _ _).ne
  rw [← L2.inner_indicatorConstLp_one hS hμ]
  exact contribution_cont J hJ hG hb hm.coeFn_toLp hS indicatorConstLp_coeFn

end
end Goldbach.Dyadic2k.HighModulus.R13
end

/- Source module R13Complement

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS R12
open scoped MatrixGroups Topology
namespace R13

open scoped InnerProductSpace
open R13Mass

section Hilbert
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] (v : E) (J : H →ₗᵢ[ℂ] E)

def unitPart (v P : E) : ℂ := ⟪v,P⟫_ℂ / ⟪v,v⟫_ℂ

theorem unit_inner (P : E) : unitPart v P * ⟪v,v⟫_ℂ = ⟪v,P⟫_ℂ := by
  by_cases h : v = 0
  · rw [h,inner_zero_left,inner_zero_left,mul_zero]
  exact div_mul_cancel₀ _ (mt inner_self_eq_zero.mp h)

theorem split_hilbert (h₁ : v ∈ Kᗮ)
    (h₂ : ∀ U, J U ∈ Kᗮ) (h₃ : ∀ U, ⟪J U,v⟫_ℂ = 0)
    (h₄ : ∀ P : E, ⟪v,P⟫_ℂ = 0 → (∀ U, ⟪J U,P⟫_ℂ = 0) → P ∈ K)
    (P : E) :
    P = (unitPart v P • v + K.starProjection P) + J (J.toContinuousLinearMap.adjoint P) := by
  let Z := K.starProjection P
  have hZ : Z ∈ K := (K.orthogonalProjectionOnto P).property
  let U := J.toContinuousLinearMap.adjoint P
  let D := P - (unitPart v P • v + Z + J U)
  have hd : D ∈ K := by
    apply h₄
    · rw [show D = _ from rfl,inner_sub_right,inner_add_right,inner_add_right,
        inner_smul_right,unit_inner,(Submodule.mem_orthogonal' _ _).mp h₁ _ hZ,
        inner_eq_zero_symm.mp (h₃ U),add_zero,add_zero,sub_self]
    · intro W
      unfold D
      rw [inner_sub_right,inner_add_right,inner_add_right,inner_smul_right,h₃,
        (Submodule.mem_orthogonal' _ _).mp (h₂ W) _ hZ,
        mul_zero,zero_add,zero_add,J.inner_map_map]
      exact sub_eq_zero.mpr (J.toContinuousLinearMap.adjoint_inner_right W P).symm
  have ho : D ∈ Kᗮ := by
    have he : D = (P - K.starProjection P) - unitPart v P • v - J U := by unfold D Z; abel
    rw [he]
    exact Kᗮ.sub_mem (Kᗮ.sub_mem (Submodule.sub_starProjection_mem_orthogonal P)
      (Kᗮ.smul_mem _ h₁)) (h₂ U)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp ho _ hd))

end Hilbert
end R13
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13Narrow

-/
section
open MeasureTheory Set Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r13Radius (T : ℝ) : ℝ := 1 / (4*(1+T))

def r13Narrow (T : ℝ) : ℝ → ℂ := (Icc 0 ((r13Radius T)^2)).indicator (fun _ => 1)

variable {T v t : ℝ}

theorem r13_radius_pos (hT : 0 ≤ T) : 0 < r13Radius T := by
  unfold r13Radius
  positivity

theorem r13_radius_le (hT : 0 ≤ T) : r13Radius T ≤ 1/4 := by
  rw [r13Radius,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem r13_narrow_weight (hT : 0 ≤ T) (hv : 0 ≤ v) :
    (1+v)^2 * ‖r13Narrow T v‖ ≤ 4 := by
  unfold r13Narrow
  by_cases h : v ∈ Icc 0 ((r13Radius T)^2)
  · rw [indicator_of_mem h,norm_one,mul_one]
    have h₁ := pow_le_pow_left₀ (r13_radius_pos hT).le (r13_radius_le hT) 2
    nlinarith [h.2]
  · rw [indicator_of_notMem h,norm_zero,mul_zero]
    norm_num

theorem r13_narrow_decay (hT : 0 ≤ T) : R12SpecDecay (r13Narrow T) :=
  ⟨measurable_const.indicator measurableSet_Icc,4,by norm_num,fun _ => r13_narrow_weight hT⟩

theorem r13_narrow_bound (hT : 0 ≤ T) (hv : 0 ≤ v) :
    ‖r13Narrow T v‖ ≤ 4*((1+v)⁻¹)^2 := by
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact r13_narrow_weight hT hv

theorem r13_narrow_slice (T x : ℝ) :
    kuzAbelSlice (r13Narrow T) x = ((2*Real.sqrt ((r13Radius T)^2-x^2):ℝ):ℂ) := by
  unfold kuzAbelSlice
  let w := (r13Radius T)^2-x^2
  by_cases h : 0 ≤ w
  · have he : (fun y : ℝ => r13Narrow T (x^2+y^2)) =
        (Icc (-Real.sqrt w) (Real.sqrt w)).indicator (fun _ => (1:ℂ)) := by
      funext y
      have hy : x^2+y^2 ∈ Icc 0 ((r13Radius T)^2) ↔
          y ∈ Icc (-Real.sqrt w) (Real.sqrt w) := by
        rw [mem_Icc,mem_Icc,← abs_le,
          (show |y| ≤ Real.sqrt w ↔ y^2 ≤ w by
            rw [← Real.sqrt_sq_eq_abs,Real.sqrt_le_sqrt_iff h])]
        unfold w
        constructor
        · intro hh;linarith
        · intro hh;exact ⟨by positivity,by linarith⟩
      simp [r13Narrow,Set.indicator,hy]
    rw [he,integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
      max_eq_left (by linarith [Real.sqrt_nonneg w]),Complex.real_smul,mul_one]
    congr 1
    unfold w
    ring
  · have he (y : ℝ) : r13Narrow T (x^2+y^2) = 0 := by
      apply Set.indicator_of_notMem
      intro h'
      exact h (by unfold w; linarith [h'.2,sq_nonneg y])
    unfold w at h
    simp_rw [he,integral_zero,Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
    simp

namespace R13Narrow

def integrand (T : ℝ) (t : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (2*Complex.I*t*(u:ℂ)) * kuzAbelSlice (r13Narrow T) (Real.sinh u)

theorem zero (hT : 0 ≤ T) (t : ℂ) {u : ℝ} (hu : r13Radius T < |u|) :
    integrand T t u = 0 := by
  have he : r13Radius T ≤ |Real.sinh u| := by
    rw [Real.abs_sinh]
    exact hu.le.trans (Real.self_le_sinh_iff.mpr (abs_nonneg _))
  have he' : (r13Radius T)^2 ≤ Real.sinh u ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (r13_radius_pos hT).le he 2
  simp [integrand,r13_narrow_slice,Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr he')]

theorem integrable (hT : 0 ≤ T) (t : ℂ) : Integrable (integrand T t) := by
  have hc : Continuous (integrand T t) := by
    unfold integrand
    simp_rw [r13_narrow_slice]
    fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -r13Radius T) (b := r13Radius T))
  intro u hu
  exact abs_le.mp (le_of_not_gt (fun h => hu (zero hT t h)))

theorem sinh_small (hT : 0 ≤ T) {u : ℝ} (hu : |u| ≤ r13Radius T/4) :
    |Real.sinh u| ≤ r13Radius T/2 := by
  have h : |u| ≤ 1/2 := by linarith [r13_radius_le hT]
  have hd : 1 / (1-|u|) ≤ 1 + 2*|u| := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg u]
  rw [Real.abs_sinh,Real.sinh_eq]
  linarith [Real.add_one_le_exp (-|u|),
    Real.exp_bound_div_one_sub_of_interval (abs_nonneg u) (by linarith : |u| < 1),
    r13_radius_pos hT]

theorem cos_pos (hT : 0 ≤ T) (ht : |t| ≤ T) {u : ℝ} (hu : |u| ≤ r13Radius T) :
    1/2 ≤ Real.cos (2*t*u) := by
  have h : |2*t*u| ≤ 1 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply le_trans (b := 2*T*r13Radius T)
    · gcongr
    · rw [r13Radius,← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
  have he := Real.one_sub_sq_div_two_le_cos (x := 2*t*u)
  nlinarith [(sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2)]

def fold (T : ℝ) (t : ℂ) (u : ℝ) : ℝ :=
  ((integrand T t u).re + (integrand T t (-u)).re)/2

theorem fold_eq (T : ℝ) (t : ℂ) (u : ℝ) :
    fold T t u = Real.cosh (2*t.im*u) * Real.cos (2*t.re*u) *
      (2*Real.sqrt ((r13Radius T)^2 - Real.sinh u ^ 2)) := by
  have hc (x : ℝ) : (integrand T t x).re = Real.exp (-(2*t.im*x)) *
      Real.cos (2*t.re*x) * (2*Real.sqrt ((r13Radius T)^2 - Real.sinh x ^ 2)) := by
    rw [integrand,r13_narrow_slice,Complex.mul_re,Complex.ofReal_im,mul_zero,
      sub_zero,Complex.ofReal_re,Complex.exp_re]
    simp
  rw [fold,hc,hc,Real.sinh_neg,neg_sq,mul_neg,mul_neg,neg_neg,Real.cos_neg,Real.cosh_eq]
  ring

theorem fold_nonneg (hT : 0 ≤ T) {z : ℂ} (hz : |z.re| ≤ T) (u : ℝ) :
    0 ≤ fold T z u := by
  rcases le_or_gt |u| (r13Radius T) with hu|hu
  · rw [fold_eq]
    exact mul_nonneg (mul_nonneg (Real.cosh_pos _).le
      (le_trans (by norm_num) (cos_pos hT hz hu))) (by positivity)
  · rw [fold,zero hT z hu,zero hT z (show r13Radius T < |-u| by rwa [abs_neg])]
    norm_num

theorem fold_lower (hT : 0 ≤ T) {z : ℂ} (hz : |z.re| ≤ T) {u : ℝ}
    (hu : |u| ≤ r13Radius T/4) : r13Radius T/2 ≤ fold T z u := by
  have hd := r13_radius_pos hT
  have hc := cos_pos hT hz (show |u| ≤ r13Radius T by linarith)
  have hs := pow_le_pow_left₀ (abs_nonneg _) (sinh_small hT hu) 2
  rw [sq_abs] at hs
  have hr : r13Radius T/2 ≤ Real.sqrt ((r13Radius T)^2 - Real.sinh u ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  rw [fold_eq]
  calc
    _ = 1 * (1/2) * (2*(r13Radius T/2)) := by ring
    _ ≤ _ := by gcongr; exact Real.one_le_cosh _

theorem integral_fold (hT : 0 ≤ T) (z : ℂ) :
    Integrable (fold T z) ∧ 4 * (∫ u, fold T z u) = (r12Abel (r13Narrow T) z).re := by
  have hi := integrable hT z
  have hr : Integrable (fun u => (integrand T z u).re) := hi.re
  have hr' : Integrable (fun u => (integrand T z (-u)).re) := hr.comp_neg
  refine ⟨(hr.add hr').div_const _,?_⟩
  unfold fold
  rw [integral_div,integral_add hr hr',integral_neg_eq_self (fun u => (integrand T z u).re) volume]
  have hre : (∫ u, (integrand T z u).re) = (∫ u, integrand T z u).re := integral_re hi
  rw [hre]
  change _ = ((4:ℂ) * ∫ u, integrand T z u).re
  rw [Complex.mul_re]
  norm_num

end R13Narrow

theorem r13_narrow_complex (hT : 0 ≤ T) {z : ℂ} (hz : |z.re| ≤ T) :
    (r13Radius T)^2 ≤ (r12Abel (r13Narrow T) z).re := by
  obtain ⟨hi,he⟩ := R13Narrow.integral_fold hT z
  let d := r13Radius T
  have hd : 0 < d := r13_radius_pos hT
  have hlo : d^2/4 ≤ ∫ u, R13Narrow.fold T z u := by
    apply le_trans _ (setIntegral_le_integral (s := Icc (-(d/4)) (d/4))
      hi (Eventually.of_forall (R13Narrow.fold_nonneg hT hz)))
    apply le_trans _ (setIntegral_mono_on (f := fun _ => d/2)
      (continuousOn_const.integrableOn_compact isCompact_Icc) hi.integrableOn
      measurableSet_Icc (fun _ hu => R13Narrow.fold_lower hT hz (abs_le.mpr hu)))
    rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (by linarith),smul_eq_mul]
    exact le_of_eq (by ring)
  rw [← he]
  change d^2 ≤ _
  linarith

theorem r13_narrow_lower (hT : 0 ≤ T) (ht : |t| ≤ T) :
    (1:ℝ) ≤ 16 * (1+T)^2 * ‖r12Abel (r13Narrow T) (t:ℂ)‖ := by
  have h := (r13_narrow_complex (z := t) hT ht).trans (Complex.re_le_norm _)
  calc
    1 = 16 * (1+T)^2 * (r13Radius T)^2 := by
      unfold r13Radius
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13Slice

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS R12
open scoped MatrixGroups Topology
namespace R13

open scoped ContDiff 
theorem slice_schwartz (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ)) :
    ∃ g : 𝓢(ℝ,ℂ), ∀ x : ℝ, kuzAbelSlice (kuzRadialFromPlane (P : ℂ → ℂ)) x = g x := by
  let f : 𝓢(ℝ,ℂ) := SchwartzMap.compCLMOfAntilipschitz ℝ
    Complex.ofRealCLM.hasTemperateGrowth Complex.isometry_ofReal.antilipschitzWith (𝓕 P)
  have he : 𝓕 (kuzComplexSlice P) = (f : ℝ → ℂ) := by
    funext t
    rw [fourier_kuzComplexSlice _ P.integrable,← SchwartzMap.fourier_coe]
    rfl
  have hh := (continuous_kuzComplexSlice P).fourierInv_fourier_eq
    (integrable_kuzComplexSlice P.integrable) (he.symm ▸ f.integrable)
  rw [he] at hh
  refine ⟨𝓕⁻ f,fun x => ?_⟩
  rw [kuzAbelSlice_kuzRadialFromPlane hp,SchwartzMap.fourierInv_coe,hh]

def curve (ε : ℤ) (u : ℝ) := if ε=1 then Real.sinh u else Real.cosh u
theorem dcurve (ε : ℤ) (u : ℝ) :
    HasDerivAt (r10Curve ε) (curve ε u) u ∧ HasDerivAt (curve ε) (r10Curve ε u) u := by
  unfold curve r10Curve
  by_cases he : ε=1
  · simp only [he,ite_true];exact ⟨Real.hasDerivAt_cosh _,Real.hasDerivAt_sinh _⟩
  · simp only [he,ite_false];exact ⟨Real.hasDerivAt_sinh _,Real.hasDerivAt_cosh _⟩

theorem curve_bound (ε : ℤ) (u : ℝ) :
    ‖u‖ ≤ ‖r10Curve ε u‖ ∧ ‖curve ε u‖ ≤ 1 + ‖r10Curve ε u‖ := by
  have h : |u| ≤ |Real.sinh u| := by rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.mpr (abs_nonneg u)
  have h1 : |Real.sinh u| ≤ |Real.cosh u| := by
    rw [← sq_le_sq]
    nlinarith [Real.cosh_sq_sub_sinh_sq u]
  have h2 : |Real.cosh u| ≤ 1 + |Real.sinh u| := by
    nlinarith [Real.cosh_sq_sub_sinh_sq u,sq_abs (Real.cosh u),sq_abs (Real.sinh u),abs_nonneg (Real.sinh u)]
  by_cases he : ε=1
  · simp only [curve,r10Curve,he,ite_true,Real.norm_eq_abs]; exact ⟨h.trans h1,by linarith⟩
  · simp only [curve,r10Curve,he,ite_false,Real.norm_eq_abs]; exact ⟨h,h2⟩

def rate (ε : ℤ) (x : ℝ) := x^2 + if ε=1 then (-1:ℝ) else 1

theorem curve_rate (ε : ℤ) (u : ℝ) : rate ε (r10Curve ε u) = curve ε u * curve ε u := by
  unfold rate r10Curve curve
  split <;> nlinarith [Real.cosh_sq_sub_sinh_sq u]

end R13
end
end Goldbach.Dyadic2k.HighModulus
end

