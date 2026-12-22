import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part006
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.BrunBlocks
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.NumericalMargin
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RealBoxDecomposition
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.SupportLevels

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/SieveRegions.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Prime boxes and the Rosser support

Adapted from logtrusoul, Dyadic2kLitRiNarrowStripSieve (Apache-2.0).
These excerpts use the shared Fourier and character lemmas from
Dyadic2kLitHighModulusGhClosure to avoid duplicate declarations.
-/

/- ComplexPrimeBox -/
section
/-!
The prime-box evaluation lemmas are adapted from the Goldbach workbench's
`Conjectures.Cuts.Task24493166608cc9fd082eccfc`.
-/

namespace Dyadic2k.RI
noncomputable section

open Finset

open scoped Classical in
private noncomputable def factorAtom (d : ℕ) (c : ℂ) : ArithmeticFunction ℂ where
  toFun n := if n=d ∧ n≠0 then c else 0
  map_zero' := by simp
private theorem factor_atom_one : factorAtom 1 1=1 := by
  ext n; by_cases h : n=1
  · simp [h,factorAtom]
  · simp [factorAtom,h,ArithmeticFunction.one_apply_ne h]
open Finset in
private theorem factor_atom_mul {d e : ℕ} (hd : 0<d) (he : 0<e) (c b : ℂ) :
    factorAtom d c*factorAtom e b=factorAtom (d*e) (c*b) := by
  classical
  ext n; rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun a v => factorAtom d c a*factorAtom e b v)]
  by_cases h : n=d*e
  · subst n
    have hde := Nat.mul_pos hd he
    have hmem := Nat.mem_divisors.mpr ⟨dvd_mul_right d e,hde.ne'⟩
    rw [sum_eq_single_of_mem d hmem (fun a _ ha => by simp [factorAtom,ha])]
    simp [factorAtom,hd.ne',he.ne',hde.ne',Nat.mul_div_cancel_left _ hd]
  · apply Eq.trans _ (show (0:ℂ)=factorAtom (d*e) (c*b) n by simp [factorAtom,h])
    apply sum_eq_zero; intro a ha; by_cases had : a=d
    · subst a
      have hne : n/d≠e := by
        intro hh; apply h; rw [←hh,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
      simp [factorAtom,hne]
    · simp [factorAtom,had]
open Finset in
private theorem factor_atom_product {ι : Type*} (I : Finset ι) (p : ι → ℕ) (c : ι → ℂ)
    (hp : ∀ i∈I,0<p i) :
    (∏ i∈I,factorAtom (p i) (c i))=factorAtom (∏ i∈I,p i) (∏ i∈I,c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [factor_atom_one]
  | @insert i S h ih =>
    rw [prod_insert h,prod_insert h,prod_insert h,ih (fun j hj => hp j (mem_insert_of_mem hj))]
    exact factor_atom_mul (hp i (mem_insert_self ..)) (prod_pos (fun j hj => hp j (mem_insert_of_mem hj))) _ _
open Finset in
private noncomputable def primeBoxFactor (S : Finset ℕ) (v : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ∑ p∈S,factorAtom p (v p)
private theorem prime_box_value (S : Finset ℕ) (v : ℕ → ℂ) (n : ℕ) :
    primeBoxFactor S v n=if n∈S ∧ n≠0 then v n else 0 := by
  classical
  have hsum (T : Finset ℕ) : (∑ p∈T,factorAtom p (v p)) n=∑ p∈T,factorAtom p (v p) n := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, add_apply, ih]
  unfold primeBoxFactor; rw [hsum]; by_cases h : n∈S
  · rw [Finset.sum_eq_single_of_mem n h (fun a _ ha => by simp [factorAtom,Ne.symm ha])]
    simp [factorAtom,h]
  · rw [Finset.sum_eq_zero (fun a ha => by have hh : n≠a := fun e => h (e ▸ ha); simp [factorAtom,hh])]
    simp [h]
open Finset in
private theorem prime_box_tensor {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ι → Finset ℕ)
    (v : ι → ℕ → ℂ) (hp : ∀ i,∀ p∈S i,0<p) :
    (∏ i,primeBoxFactor (S i) (v i)) =
      ∑ x∈Fintype.piFinset S,factorAtom (∏ i,x i) (∏ i,v i (x i)) := by
  classical
  unfold primeBoxFactor; rw [prod_univ_sum]; apply sum_congr rfl; intro x hx
  exact factor_atom_product univ x (fun i => v i (x i)) (fun i _ => hp i (x i) (Fintype.mem_piFinset.mp hx i))

private theorem box_factor_evaluation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℕ) (c : ι → ℕ → ℂ) (hp : ∀ i,∀ p∈S i,0 < p) (d : ℕ) :
    (∏ i,primeBoxFactor (S i) (c i)) d =
      ∑ x∈Fintype.piFinset S,(∏ i,c i (x i))*(if d=∏ i,x i then (1:ℂ) else 0) := by
  classical
  rw [prime_box_tensor S c hp]
  let A := fun x : ι → ℕ => factorAtom (∏ i,x i) (∏ i,c i (x i))
  have he (T : Finset (ι → ℕ)) : (∑ x∈T,A x) d=∑ x∈T,A x d := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih => rw [sum_insert hx, sum_insert hx, add_apply, ih]
  rw [show (∑ x∈Fintype.piFinset S,factorAtom (∏ i,x i) (∏ i,c i (x i))) d=∑ x∈Fintype.piFinset S,A x d from he _]
  apply sum_congr rfl; intro x hx
  have hprod : 0<∏ i,x i := prod_pos fun i _ => hp i (x i) (Fintype.mem_piFinset.mp hx i)
  by_cases h : d=∏ i,x i
  · simp [A,factorAtom,h,hprod.ne']
  · simp [A,factorAtom,h]

def maskedPrimeBox {r : ℕ} {κ : Type*} [Fintype κ]
    (P : Fin r → Finset ℕ) (T : κ → ℕ) (v : κ → Fin r → ℕ → ℕ) (n : ℕ) : ℂ :=
  ∑ x ∈ Fintype.piFinset P,
    (∏ k, if (∑ i, v k i (x i)) ≤ T k then (1 : ℂ) else 0) *
      (if n = ∏ i, x i then 1 else 0)

/-- A finite interval-cut prime box, with an optional pre-sieve convolution
    factor, has the exact real decomposition required by the high-modulus sum. -/
theorem masked_prime_box_real_split {r q A B u J : ℕ} [NeZero q]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Fin r → Finset ℕ) (T : κ → ℕ) (v : κ → Fin r → ℕ → ℕ) (size : Fin r → ℕ)
    (seed : ArithmeticFunction ℂ) (S : Finset ℕ)
    (hP : ∀ i p, p ∈ P i → p.Prime ∧ p ≤ size i)
    (hseed : ∀ n, u < n → seed n = 0)
    (hseedBound : ∀ n, ‖seed n‖ ≤ (n.divisors.card : ℝ) ^ J)
    (hu : u ≤ A) (hB : 1 ≤ B)
    (hcut : prefixSquareBound size (u * 1) (A * B) (List.finRange r))
    (hT : ∀ k, T k + 1 < q)
    (hv : ∀ x ∈ Fintype.piFinset P, ∀ k, (∑ i, v k i (x i)) + 1 < q) :
    ∃ (N : ℕ) (w : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
      (∑ j, |w j|) ≤ 4 * (3 + 2 * Real.log q) ^ Fintype.card κ ∧
      (∀ j n, |α j n| ≤ (n.divisors.card : ℝ) ^ (J + r + 1) ∧
        |β j n| ≤ (n.divisors.card : ℝ) ^ (J + r + 1)) ∧
      (∀ j n, (A < n → α j n = 0) ∧ (B < n → β j n = 0)) ∧
      ∀ n ∈ S, (∑ d ∈ n.divisors, seed d * maskedPrimeBox P T v (n / d)).re =
        ∑ j, w j * ∑ d ∈ n.divisors, α j d * β j (n / d) := by
  classical
  obtain ⟨W, hW, hmask⟩ := multiple_box_cuts (ι := Fin r) T hT
  obtain ⟨ls, rs, hperm, hls, hrs⟩ :=
    split_product_of_prefix_square size A B (List.finRange r) u 1 hu hB hcut
  let C (a : κ → ZMod q) (i : Fin r) (p : ℕ) := ∏ k, boxPhase (a k) (v k i p)
  let factor (a : κ → ZMod q) (i : Fin r) := primeBoxFactor (P i) (C a i)
  let G (a : κ → ZMod q) := ∏ i, factor a i
  have hnorm (a : κ → ZMod q) (i : Fin r) (n : ℕ) : ‖factor a i n‖ ≤ 1 := by
    unfold factor
    rw [prime_box_value]
    split <;> simp [C, norm_prod, boxPhase, ZMod.stdAddChar_apply]
  have hsupport (a : κ → ZMod q) (i : Fin r) (n : ℕ) (h : size i < n) :
      factor a i n = 0 := by
    unfold factor
    rw [prime_box_value, ite_eq_right (fun hn => h.not_ge (hP i n hn.1).2)]
  have hG (a : κ → ZMod q) (n : ℕ) :
      G a n = ∑ x ∈ Fintype.piFinset P,
        (∏ i, C a i (x i)) * (if n = ∏ i, x i then (1 : ℂ) else 0) :=
    box_factor_evaluation P (C a) (fun i p hp => (hP i p hp).1.pos) n
  have hbox (n : ℕ) : maskedPrimeBox P T v n = ∑ a, W a * G a n := by
    unfold maskedPrimeBox
    calc
      _ = ∑ x ∈ Fintype.piFinset P, (∑ a, W a * ∏ i, C a i (x i)) *
          (if n = ∏ i, x i then (1 : ℂ) else 0) := by
        apply sum_congr rfl
        intro x hx
        rw [hmask (fun k i => v k i (x i)) (hv x hx)]
      _ = _ := by
        simp_rw [hG]
        simp only [sum_mul, mul_sum, mul_assoc]
        rw [sum_comm]
  let α (a : κ → ZMod q) := seed * (ls.map (factor a)).prod
  let β (a : κ → ZMod q) := (rs.map (factor a)).prod
  have hprod (a : κ → ZMod q) : α a * β a = seed * G a := by
    dsimp only [α, β]
    rw [mul_assoc, ← List.prod_append, ← List.map_append, (hperm.map (factor a)).prod_eq]
    simp only [G, ← Fin.prod_univ_def]
  have hαs (a : κ → ZMod q) (n : ℕ) (hn : A < n) : α a n = 0 :=
    convolution_support_mul hseed (convolution_mass_support ls size (factor a) (hsupport a))
      (hls.trans_lt hn)
  have hright : (rs.map size).prod ≤ B := by simpa only [one_mul] using hrs
  have hβs (a : κ → ZMod q) (n : ℕ) (hn : B < n) : β a n = 0 :=
    convolution_mass_support rs size (factor a) (hsupport a) _
      (hright.trans_lt hn)
  have hlen : ls.length + rs.length = r := by simpa using hperm.length_eq
  have hbound (a : κ → ZMod q) (n : ℕ) :
      ‖α a n‖ ≤ (n.divisors.card : ℝ) ^ (J + r + 1) ∧
      ‖β a n‖ ≤ (n.divisors.card : ℝ) ^ (J + r + 1) := by
    by_cases hn : n = 0
    · subst n
      simp [α, β]
    · have hcard : (1 : ℝ) ≤ n.divisors.card := by
        exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1, by simp [hn]⟩)
      have hl := convolution_box_norm_le_divisors_pow ls (factor a) (hnorm a)
      have hr := convolution_box_norm_le_divisors_pow rs (factor a) (hnorm a) n
      have hα := convolution_norm_le_divisors_pow hseedBound hl n
      exact ⟨hα.trans (pow_le_pow_right₀ hcard (by omega)),
        hr.trans (pow_le_pow_right₀ hcard (by omega))⟩
  have heq n : (∑ d ∈ n.divisors, seed d * maskedPrimeBox P T v (n / d)) =
      ∑ a, W a * ∑ d ∈ n.divisors, α a d * β a (n / d) := by
    simp_rw [hbox, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    calc
      _ = ∑ d ∈ n.divisors, W a * (seed d * G a (n / d)) := by
        apply sum_congr rfl
        intro d _
        ring
      _ = W a * (seed * G a) n := by rw [convolution_apply, mul_sum]
      _ = _ := by rw [← hprod a, convolution_apply, mul_sum]
  obtain ⟨N, w, a, b, hw, hsize, hsupp, hre⟩ := real_box_decomposition S
    (fun n => (∑ d ∈ n.divisors, seed d * maskedPrimeBox P T v (n / d)).re)
    W (fun i => α i) (fun i => β i) A B (fun n => (n.divisors.card : ℝ) ^ (J + r + 1))
    (fun i n => (hbound i n).1) (fun i n => (hbound i n).2) hαs hβs
    (fun n _ => congrArg Complex.re (heq n))
  exact ⟨N, w, a, b, hw.trans (mul_le_mul_of_nonneg_left hW (by norm_num)), hsize, hsupp, hre⟩

end
end Dyadic2k.RI
end

/- RosserBox -/
section
/-!
The integer comparisons for the Rosser sieve are adapted from the Goldbach
workbench's `Conjectures.Cuts.Task24493166608cc9fd082eccfc`.
-/

namespace Dyadic2k.RI
noncomputable section

open Finset

open Finset in
theorem rounded_product_cut {ι : Type*} (S : Finset ι) (p : ι → ℕ)
    (hp : ∀ i∈S,0<p i) {D U : ℕ} (hD : 2≤D) (hU : (S.card+2)*D≤U) :
    (∏ i∈S,p i)<D ↔ (∑ i∈S,⌊(U:ℝ)*Real.log (p i)⌋₊)+S.card≤⌊(U:ℝ)*Real.log D⌋₊ := by
  classical
  let m := ∏ i∈S,p i
  let t := ∑ i∈S,⌊(U:ℝ)*Real.log (p i)⌋₊
  have hm : 0< m := prod_pos hp
  have he : Real.log (m:ℝ)=∑ i∈S,Real.log (p i) := by
    dsimp only [m]; rw [Nat.cast_prod,Real.log_prod (fun i hi => by exact_mod_cast (hp i hi).ne')]
  have h₁ : (t:ℝ)≤U*Real.log m := by
    dsimp only [t]; rw [Nat.cast_sum,he,mul_sum]
    exact sum_le_sum fun i hi => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  have hD' : (0:ℝ)<D := by exact_mod_cast (by omega : 0<D)
  have hU' : (0:ℝ)<U := by exact_mod_cast (show 0<U by have := Nat.mul_pos (by omega : 0<S.card+2) (by omega : 0<D); omega)
  change m<D ↔ t+S.card≤_
  constructor
  · intro h
    have hm' : (0:ℝ)< m := by exact_mod_cast hm
    have hmD : (m:ℝ)+1≤D := by exact_mod_cast (show m+1≤D by omega)
    have hl := Real.one_sub_inv_le_log_of_pos (div_pos hD' hm')
    rw [Real.log_div hD'.ne' hm'.ne',inv_div] at hl
    have hgap : 1/(D:ℝ)≤Real.log D-Real.log m := by
      apply le_trans _ hl; rw [le_sub_iff_add_le,←add_div,div_le_one hD']; linarith
    have hu : (S.card:ℝ)+2≤U/(D:ℝ) := (le_div_iff₀ hD').mpr (by exact_mod_cast hU)
    have hsave := mul_le_mul_of_nonneg_left hgap hU'.le
    apply (Nat.le_floor_iff (mul_nonneg hU'.le (Real.log_natCast_nonneg _))).mpr
    push_cast
    rw [mul_one_div] at hsave
    linarith only [hsave,h₁,hu]
  · intro h
    by_contra! hbad
    by_cases hs : S.Nonempty
    · have hh : U*Real.log m<(t:ℝ)+S.card := by
        dsimp only [t]; rw [Nat.cast_sum,he,mul_sum]
        have hlt := sum_lt_sum_of_nonempty hs (fun i _ => Nat.lt_floor_add_one ((U:ℝ)*Real.log (p i)))
        simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] using hlt
      have hc := (Nat.le_floor_iff (mul_nonneg hU'.le (Real.log_natCast_nonneg _))).mp h
      push_cast at hc
      exact (not_lt.mpr (mul_le_mul_of_nonneg_left (Real.log_le_log hD' (by exact_mod_cast hbad)) hU'.le)) (hh.trans_le hc)
    · have hem : m=1 := by simp [m,not_nonempty_iff_eq_empty.mp hs]
      omega

open Finset in
def tupleRosserCut {r : ℕ} (D : ℕ) (t : Bool) (x : Fin r → ℕ) : Prop :=
  StrictAnti x ∧ (∏ i,x i) < D ∧ ∀ i : Fin r,
    (if t then ¬Even (i.val+1) else Even (i.val+1)) → (∏ j∈Iic i,x j)*x i^2 < D

noncomputable def integerLog (U p : ℕ) := ⌊(U:ℝ)*Real.log p⌋₊+1
open Finset in
theorem integer_log_cut {ι : Type*} (S : Finset ι) (p : ι → ℕ) (hp : ∀ i∈S,0 < p i)
    {D U : ℕ} (hD : 2 ≤ D) (hU : (S.card+2)*D ≤ U) :
    (∏ i∈S,p i) < D ↔ (∑ i∈S,integerLog U (p i)) ≤ ⌊(U:ℝ)*Real.log D⌋₊ := by
  simpa only [integerLog,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using rounded_product_cut S p hp hD hU
open Finset in
theorem integer_log_rosser_cut {r D U : ℕ} (i : Fin r) (x : Fin r → ℕ) (hp : ∀ j,0 < x j)
    (hD : 2 ≤ D) (hU : (r+4)*D ≤ U) :
    (∏ j∈Iic i,x j)*x i^2 < D ↔
      (∑ j∈Iic i,integerLog U (x j))+2*integerLog U (x i) ≤ ⌊(U:ℝ)*Real.log D⌋₊ := by
  classical
  let S := (Iic i).disjSum (univ : Finset (Fin 2))
  let p : Fin r ⊕ Fin 2 → ℕ := Sum.elim x (fun _ => x i)
  have hsize : S.card+2 ≤ r+4 := by
    dsimp only [S]; rw [card_disjSum,card_univ,Fintype.card_fin]
    have hh : (Iic i).card ≤ r := (card_le_univ (Iic i)).trans_eq (Fintype.card_fin r)
    omega
  have hh := integer_log_cut S p (fun a _ => by cases a with | inl j => exact hp j | inr j => exact hp i)
    hD ((Nat.mul_le_mul_right D hsize).trans hU)
  simpa only [S,p,prod_disjSum,sum_disjSum,Sum.elim_inl,Sum.elim_inr,prod_const,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id] using hh
abbrev RosserRow (r : ℕ) := Unit ⊕ (Fin r ⊕ (Fin r × Fin r))
noncomputable def rowCutoff (N D U : ℕ) {r : ℕ} : RosserRow r → ℕ
  | .inl _ | .inr (.inl _) => ⌊(U:ℝ)*Real.log D⌋₊
  | .inr (.inr _) => N-1
open scoped Classical in
noncomputable def rowCoordinate (N U : ℕ) (t : Bool) {r : ℕ} : RosserRow r → Fin r → ℕ → ℕ
  | .inl _, _, p => integerLog U p
  | .inr (.inl i), j, p =>
    if (if t then ¬Even (i.val+1) else Even (i.val+1)) then
      (if j ≤ i then integerLog U p else 0)+(if j=i then 2*integerLog U p else 0)
    else 0
  | .inr (.inr (i,j)), k, p =>
    if i < j then (if k=i then N-p else 0)+(if k=j then p else 0) else 0
open Finset in
theorem rosser_rows_iff {N D U r : ℕ} (hN : 0 < N) (hD : 2 ≤ D) (hU : (r+4)*D ≤ U)
    (t : Bool) (x : Fin r → ℕ) (hx : ∀ i,0 < x i ∧ x i ≤ N) :
    tupleRosserCut D t x ↔ ∀ s : RosserRow r,(∑ i,rowCoordinate N U t s i (x i)) ≤ rowCutoff N D U s := by
  classical
  let checked := fun i : Fin r => if t then ¬Even (i.val+1) else Even (i.val+1)
  have hfull : (∏ i,x i) < D ↔ (∑ i,rowCoordinate N U t (.inl ()) i (x i)) ≤ rowCutoff (r:=r) N D U (.inl ()) := by
    change _ ↔ ∑ i,integerLog U (x i) ≤ ⌊(U:ℝ)*Real.log D⌋₊
    exact integer_log_cut univ x (fun i _ => (hx i).1) hD ((Nat.mul_le_mul_right D (by simp [Fintype.card_fin])).trans hU)
  have hind (i : Fin r) :
      (checked i → (∏ j∈Iic i,x j)*x i^2 < D) ↔
        (∑ j,rowCoordinate N U t (.inr (.inl i)) j (x j)) ≤ rowCutoff N D U (.inr (.inl i)) := by
    by_cases h : checked i
    · rw [imp_iff_right h,integer_log_rosser_cut i x (fun j => (hx j).1) hD hU]
      have hs : univ.filter (fun j : Fin r => j ≤ i)=Iic i := by ext j; simp
      dsimp only [rowCoordinate,rowCutoff,checked] at *
      simp only [ite_eq_left h,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,←sum_filter,hs]
    · dsimp only [rowCoordinate,rowCutoff,checked] at *
      simp only [h, ite_false, false_implies, sum_const_zero, Nat.zero_le]
  have hord (i j : Fin r) :
      (i < j → x j < x i) ↔ (∑ k,rowCoordinate N U t (.inr (.inr (i,j))) k (x k)) ≤ rowCutoff N D U (.inr (.inr (i,j))) := by
    by_cases h : i < j
    · dsimp only [rowCoordinate,rowCutoff]; simp only [imp_iff_right h,ite_eq_left h,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
      have h₁ := (hx i).2; omega
    · simp [rowCoordinate,rowCutoff,h]
  constructor
  · rintro ⟨hanti,hprod,hpre⟩ (z|i|⟨i,j⟩)
    · cases z; exact hfull.mp hprod
    · exact (hind i).mp (hpre i)
    · exact (hord i j).mp (fun hij => hanti hij)
  · intro h; exact ⟨fun i j hij => (hord i j).mpr (h _) hij,hfull.mpr (h _),fun i => (hind i).mpr (h _)⟩
def primeBin (P : Finset ℕ) (j : ℕ) := P.filter fun p => Nat.log 2 p = j

def binEnd (j : ℕ) : ℕ := 2 ^ (j + 1)

private theorem bin_end_bounds {P : Finset ℕ} {p j : ℕ} (hp : p ∈ primeBin P j)
    (hp' : 0 < p) : p ≤ binEnd j ∧ binEnd j ≤ 2 * p := by
  obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hp
  refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le, ?_⟩
  dsimp only [binEnd]
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hp'.ne')

def rosserGridScale (N r : ℕ) := (r+4)*(N+1)
def rosserGridModulus (N r : ℕ) :=
  (r+4)*(3*(rosserGridScale N r*N+1)+2*N+1)+2
instance (N r : ℕ) : NeZero (rosserGridModulus N r) :=
  ⟨by unfold rosserGridModulus; omega⟩
theorem grid_log_bound {p N : ℕ} (hp : 0 < p) (hpN : p ≤ N) (U : ℕ) : integerLog U p ≤ U*N+1 := by
  have h₁ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg U) (Real.log_natCast_nonneg p))
  have h₂ := Real.log_le_sub_one_of_pos (by exact_mod_cast hp : (0:ℝ) < p)
  have hlog : Real.log p ≤ (N:ℝ) := by linarith only [h₂,show (p:ℝ) ≤ N by exact_mod_cast hpN]
  have h := h₁.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg U))
  dsimp only [integerLog]; exact Nat.succ_le_succ (by exact_mod_cast h)
open Finset in
theorem rosser_grid_size {N D r : ℕ} (hN : 1 < N) (hD : 2 ≤ D) (hDN : D ≤ N) (t : Bool) :
    let U := rosserGridScale N r
    let q := rosserGridModulus N r
    (∀ s : RosserRow r,rowCutoff N D U s+1 < q) ∧
    ∀ x : Fin r → ℕ,(∀ i,0 < x i ∧ x i ≤ N) → ∀ s : RosserRow r,(∑ i,rowCoordinate N U t s i (x i))+1 < q := by
  classical
  intro U q
  let B := U*N+1
  let V := 3*B+2*N+1
  have hV : 0 < V := by dsimp only [V]; omega
  have he : q=(r+4)*V+2 := rfl
  have hQ : V+1 < q := by rw [he]; nlinarith only [Nat.zero_le (r*V),hV]
  have hcut := grid_log_bound (by omega : 0 < D) hDN U
  change ⌊(U:ℝ)*Real.log D⌋₊+1 ≤ B at hcut
  constructor
  · rintro (z|i|⟨i,j⟩) <;> dsimp only [rowCutoff] <;> apply lt_of_le_of_lt _ hQ <;> dsimp only [V] <;> omega
  · intro x hx s
    have hv (i : Fin r) : rowCoordinate N U t s i (x i) ≤ V := by
      have h := grid_log_bound (hx i).1 (hx i).2 U; change integerLog U (x i) ≤ B at h
      have hxi := (hx i).2
      rcases s with _|s
      · change integerLog U (x i) ≤ V; dsimp only [V]; omega
      · rcases s with j|⟨j,k⟩ <;> dsimp only [rowCoordinate,V] <;> split_ifs <;> omega
    have hh := sum_le_sum (s:=univ) (fun i _ => hv i)
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
    rw [he]; nlinarith only [hh,Nat.zero_le V]
open scoped Classical in
open Finset in
noncomputable def rosserBoxCount {r : ℕ} (P : Finset ℕ) (j : Fin r → ℕ) (D : ℕ) (t : Bool) (d : ℕ) : ℂ :=
  ∑ x∈Fintype.piFinset (fun i => primeBin P (j i)),if tupleRosserCut D t x ∧ (∏ i,x i)=d then 1 else 0

private theorem prefixSquareBound_iff_take {ι : Type*} (size : ι → ℕ) (ps : List ι)
    (acc level : ℕ) : prefixSquareBound size acc level ps ↔
      ∀ j : ℕ, ∀ hj : j < ps.length,
        acc * ((ps.take j).map size).prod * (size ps[j]) ^ 2 ≤ level := by
  induction ps generalizing acc with
  | nil => simp [prefixSquareBound]
  | cons p ps ih =>
    rw [prefixSquareBound, ih]
    constructor
    · rintro ⟨h₁, h₂⟩ (j | j) hj
      · simpa [pow_two, mul_assoc] using h₁
      · have hj' : j < ps.length := by simpa using hj
        simpa [mul_assoc] using h₂ j hj'
    · intro h
      constructor
      · have hz := h 0 (by simp)
        change acc * 1 * (size p) ^ 2 ≤ level at hz
        simpa [pow_two, mul_assoc] using hz
      · intro j hj
        have hs := h (j + 1) (by simpa using hj)
        change acc * (size p * ((ps.take j).map size).prod) * (size ps[j]) ^ 2 ≤ level at hs
        simpa [mul_assoc] using hs

private theorem rosser_tuple_prefix_square {r D : ℕ} (t : Bool) {x : Fin r → ℕ}
    (h : tupleRosserCut D t x) (hp : ∀ i, (x i).Prime)
    (hhead : t = false → ∀ i, x i ^ 2 ≤ D) (i : Fin r) :
    (∏ j ∈ Iio i, x j) * x i ^ 2 ≤ D := by
  classical
  let checked := fun j : Fin r => if t then ¬ Even (j.val + 1) else Even (j.val + 1)
  by_cases hcheck : checked i
  · have hi := (h.2.2 i hcheck).le
    have he : Iic i = insert i (Iio i) := by
      ext z
      simp [le_iff_lt_or_eq, or_comm, eq_comm]
    rw [he, prod_insert (by simp)] at hi
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (hp i).pos)).trans hi
  · by_cases hi : i.val = 0
    · have he : Iio i = ∅ := by
        ext j
        simp only [mem_Iio, notMem_empty, iff_false]
        change ¬ j.val < i.val
        omega
      rw [he, prod_empty, one_mul]
      cases t
      · exact hhead rfl i
      · exfalso
        exact hcheck (by simp [checked, hi])
    · let j : Fin r := ⟨i.val - 1, by omega⟩
      have hj : j.val + 1 = i.val := by dsimp [j]; omega
      have hnext : i.val + 1 = (j.val + 1) + 1 := by omega
      have hjcheck : checked j := by
        cases t
        · change ¬ Even (i.val + 1) at hcheck
          change Even (j.val + 1)
          rwa [hnext, Nat.even_add_one, not_not] at hcheck
        · change ¬ ¬ Even (i.val + 1) at hcheck
          change ¬ Even (j.val + 1)
          rwa [hnext, not_not, Nat.even_add_one] at hcheck
      have hji : j < i := by change j.val < i.val; omega
      have hprod : Iic j = Iio i := by
        ext k
        simp only [mem_Iic, mem_Iio]
        change k.val ≤ j.val ↔ k.val < i.val
        omega
      have hh := (h.2.2 j hjcheck).le
      rw [hprod] at hh
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h.1 hji).le 2)).trans hh

private theorem dyadic_box_prefix {r D u A B : ℕ} (t : Bool) (j : Fin r → ℕ)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hhead : t = false → ∀ p ∈ P, p ^ 2 ≤ D)
    {x : Fin r → ℕ} (hx : ∀ i, x i ∈ primeBin P (j i)) (hc : tupleRosserCut D t x)
    (hlevel : u * (2 ^ (r + 2) * D) ≤ A * B) :
    prefixSquareBound (fun i => binEnd (j i)) (u * 1) (A * B) (List.finRange r) := by
  classical
  apply (prefixSquareBound_iff_take _ _ _ _).mpr
  intro n hn
  let i : Fin r := ⟨n, by simpa only [List.length_finRange] using hn⟩
  let I := (List.finRange r).take n
  have hI : I.toFinset = Iio i := by
    ext k
    rw [List.mem_toFinset, List.mem_take_iff_idxOf_lt (List.mem_finRange k),
      List.idxOf_finRange, mem_Iio]
    rfl
  have hpr (i : Fin r) := hp _ (mem_filter.mp (hx i)).1
  have ht (i : Fin r) := (bin_end_bounds (hx i) (hpr i).pos).2
  have hrow := rosser_tuple_prefix_square t hc hpr
    (fun h k => hhead h _ (mem_filter.mp (hx k)).1) i
  have hprod : (∏ k ∈ Iio i, binEnd (j k)) ≤ 2 ^ (Iio i).card * (∏ k ∈ Iio i, x k) := by
    apply (prod_le_prod (fun k (_ : k ∈ Iio i) => ht k)).trans_eq
    rw [prod_mul_distrib, prod_const]
  have hcnt : (Iio i).card ≤ r := (card_le_univ _).trans_eq (Fintype.card_fin r)
  have h₁ := Nat.mul_le_mul hprod (Nat.pow_le_pow_left (ht i) 2)
  have h₂ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hcnt) hrow
  have hnat : (∏ k ∈ Iio i, binEnd (j k)) * binEnd (j i) ^ 2 ≤ 2 ^ (r + 2) * D := by
    apply h₁.trans
    calc
      _ = 4 * (2 ^ (Iio i).card * ((∏ k ∈ Iio i, x k) * x i ^ 2)) := by ring
      _ ≤ 4 * (2 ^ r * D) := Nat.mul_le_mul_left 4 h₂
      _ = _ := by rw [pow_add]; ring
  have he : ((List.finRange r)[n]'hn) = i := by apply Fin.ext; simp [i]
  have hnd : I.Nodup := (List.nodup_finRange r).take
  rw [he, ← List.prod_toFinset (fun k => binEnd (j k)) hnd, hI, mul_one, mul_assoc]
  exact (Nat.mul_le_mul_left u hnat).trans hlevel

/-- The exact Rosser inequalities inside one dyadic box are the integer masks
    used by the Fourier factorization. -/
theorem rosserBoxCount_eq_mask {r N D : ℕ} (t : Bool) (P : Finset ℕ) (j : Fin r → ℕ)
    (hD : 2 ≤ D) (hDN : D ≤ N) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ N) (n : ℕ) :
    rosserBoxCount P j D t n = maskedPrimeBox (fun i => primeBin P (j i))
      (rowCutoff N D (rosserGridScale N r)) (rowCoordinate N (rosserGridScale N r) t) n := by
  classical
  unfold rosserBoxCount maskedPrimeBox
  apply sum_congr rfl
  intro x hx
  have hx' (i : Fin r) := hp _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  have hu : (r + 4) * D ≤ rosserGridScale N r :=
    Nat.mul_le_mul_left _ (hDN.trans (Nat.le_succ _))
  have he := rosser_rows_iff (by omega : 0 < N) hD hu t x (fun i => ⟨(hx' i).1.pos, (hx' i).2⟩)
  by_cases hc : tupleRosserCut D t x
  · rw [prod_eq_one (fun k _ => ite_eq_left (he.mp hc k)), one_mul]
    by_cases hn : n = ∏ i, x i <;> simp [hc, hn, eq_comm]
  · obtain ⟨k, hk⟩ := not_forall.mp (fun hs => hc (he.mpr hs))
    rw [prod_eq_zero (mem_univ k) (ite_eq_right hk), zero_mul]
    simp [hc]

theorem rosser_box_real_split {r N D A B u J : ℕ} (t : Bool) (P : Finset ℕ) (j : Fin r → ℕ)
    (hD : 2 ≤ D) (hDN : D ≤ N) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ N)
    (hhead : t = false → ∀ p ∈ P, p ^ 2 ≤ D)
    (hbox : ∃ x ∈ Fintype.piFinset (fun i => primeBin P (j i)), tupleRosserCut D t x)
    (hlevel : u * (2 ^ (r + 2) * D) ≤ A * B)
    (seed : ArithmeticFunction ℂ) (S : Finset ℕ) (hu : u ≤ A) (hB : 1 ≤ B)
    (hseed : ∀ n, u < n → seed n = 0) (hseedBound : ∀ n, ‖seed n‖ ≤ (n.divisors.card : ℝ) ^ J) :
    ∃ (M : ℕ) (w : Fin M → ℝ) (α β : Fin M → ℕ → ℝ),
      (∑ i, |w i|) ≤ 4 * (3 + 2 * Real.log (rosserGridModulus N r)) ^ Fintype.card (RosserRow r) ∧
      (∀ i n, |α i n| ≤ (n.divisors.card : ℝ) ^ (J + r + 1) ∧
        |β i n| ≤ (n.divisors.card : ℝ) ^ (J + r + 1)) ∧
      (∀ i n, (A < n → α i n = 0) ∧ (B < n → β i n = 0)) ∧
      ∀ n ∈ S, (∑ d ∈ n.divisors, seed d * rosserBoxCount P j D t (n / d)).re =
        ∑ i, w i * ∑ d ∈ n.divisors, α i d * β i (n / d) := by
  classical
  obtain ⟨x, hx, hxlegal⟩ := hbox
  have hcut := dyadic_box_prefix t j P (fun p hp' => (hp p hp').1) hhead
    (Fintype.mem_piFinset.mp hx) hxlegal hlevel
  have hgrid := rosser_grid_size (r := r) (by omega : 1 < N) hD hDN t
  have hP₀ (i : Fin r) (p : ℕ) (hp' : p ∈ primeBin P (j i)) := hp p (mem_filter.mp hp').1
  simp_rw [rosserBoxCount_eq_mask t P j hD hDN hp]
  exact masked_prime_box_real_split (fun i => primeBin P (j i))
    (rowCutoff N D (rosserGridScale N r)) (rowCoordinate N (rosserGridScale N r) t)
    (fun i => binEnd (j i)) seed S
    (fun i p hp' => ⟨(hP₀ i p hp').1, (bin_end_bounds hp' (hP₀ i p hp').1.pos).1⟩)
    hseed hseedBound hu hB hcut hgrid.1
    (fun y hy => hgrid.2 y (fun i =>
      let p := hP₀ i (y i) (Fintype.mem_piFinset.mp hy i)
      ⟨p.1.pos, p.2⟩))

end
end Dyadic2k.RI
end

/- RosserDegree -/
section
/-! The dyadic grouping is adapted from the Goldbach workbench's
`Conjectures.Cuts.Task24493166608cc9fd082eccfc`. -/

namespace Dyadic2k.RI
noncomputable section

open Finset

open scoped Classical in
noncomputable def boxProfiles (P : Finset ℕ) (N r D : ℕ) (t : Bool) :=
  (Fintype.piFinset (fun _ : Fin r => range (Nat.log 2 N+1))).filter
    (fun j => ∃ x∈Fintype.piFinset (fun i => primeBin P (j i)),tupleRosserCut D t x)
open scoped Classical in
open Finset in
theorem rosser_group_by_bins (P : Finset ℕ) (N r D d : ℕ) (t : Bool) (hp : ∀ p∈P,p≤N) :
    (∑ x∈Fintype.piFinset (fun _ : Fin r => P),if tupleRosserCut D t x ∧ (∏ i,x i)=d then (1:ℂ) else 0)=
      ∑ j∈boxProfiles P N r D t,rosserBoxCount P j D t d := by
  classical
  let S := Fintype.piFinset (fun _ : Fin r => P)
  let J := Fintype.piFinset (fun _ : Fin r => range (Nat.log 2 N+1))
  let tag := fun (x : Fin r → ℕ) i => Nat.log 2 (x i)
  let A := fun (x : Fin r → ℕ) => if tupleRosserCut D t x ∧ (∏ i,x i)=d then (1:ℂ) else 0
  have hm (x : Fin r → ℕ) (hx : x∈S) : tag x∈J := Fintype.mem_piFinset.mpr fun i => mem_range.mpr
    (Nat.lt_succ_of_le (Nat.log_mono_right (hp _ (Fintype.mem_piFinset.mp hx i))))
  have hf (j : Fin r → ℕ) : S.filter (fun x => tag x=j)=Fintype.piFinset (fun i => primeBin P (j i)) := by
    ext x; constructor
    · intro hx; obtain ⟨hS,hj⟩ := mem_filter.mp hx
      exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨Fintype.mem_piFinset.mp hS i,congrFun hj i⟩
    · intro hx; have hh := Fintype.mem_piFinset.mp hx
      exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => (mem_filter.mp (hh i)).1,funext fun i => (mem_filter.mp (hh i)).2⟩
  change ∑ x∈S,A x=_
  rw [←sum_fiberwise_of_maps_to hm A]
  calc
    _ = ∑ j∈J,rosserBoxCount P j D t d := by apply sum_congr rfl; intro j _; rw [hf]; rfl
    _ = _ := by
      symm; apply sum_subset (filter_subset ..); intro j hj hnot
      apply sum_eq_zero; intro x hx
      exact ite_eq_right (fun h => hnot (mem_filter.mpr ⟨hj,x,hx,h.1⟩))

open scoped Classical in
def rosserDegreeCount (P : Finset ℕ) (r D : ℕ) (t : Bool) (d : ℕ) : ℂ :=
  ∑ x ∈ Fintype.piFinset (fun _ : Fin r => P),
    if tupleRosserCut D t x ∧ (∏ i, x i) = d then 1 else 0

/-- At fixed rank, all dyadic boxes together cost a fixed power of log N. -/
theorem rosser_degree_real_split {r N D A B u J : ℕ} (t : Bool) (P : Finset ℕ)
    (hD : 2 ≤ D) (hDN : D ≤ N) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ N)
    (hhead : t = false → ∀ p ∈ P, p ^ 2 ≤ D)
    (hlevel : u * (2 ^ (r + 2) * D) ≤ A * B)
    (seed : ArithmeticFunction ℂ) (S : Finset ℕ) (hu : u ≤ A) (hB : 1 ≤ B)
    (hseed : ∀ n, u < n → seed n = 0) (hseedBound : ∀ n, ‖seed n‖ ≤ (n.divisors.card : ℝ) ^ J) :
    RealBilinearExpansion S (fun n =>
      (∑ d ∈ n.divisors, seed d * rosserDegreeCount P r D t (n / d)).re)
      A B (J + r + 1)
      (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ r *
        (4 * (3 + 2 * Real.log (rosserGridModulus N r)) ^ Fintype.card (RosserRow r))) := by
  classical
  let F := boxProfiles P N r D t
  let C := 4 * (3 + 2 * Real.log (rosserGridModulus N r)) ^ Fintype.card (RosserRow r)
  let c (j : F) (n : ℕ) := (∑ d ∈ n.divisors, seed d * rosserBoxCount P j.val D t (n / d)).re
  have hbox (j : F) : ∃ x ∈ Fintype.piFinset (fun i => primeBin P (j.val i)), tupleRosserCut D t x :=
    (mem_filter.mp j.property).2
  have hfactor (j : F) : RealBilinearExpansion S (c j) A B (J + r + 1) C :=
    rosser_box_real_split t P j.val hD hDN hp hhead (hbox j) hlevel seed S hu hB hseed hseedBound
  have hsum := realBilinearExpansion_sum c (fun _ => C) hfactor
  have hcount : F.card ≤ (Nat.log 2 N + 1) ^ r := by
    dsimp only [F, boxProfiles]
    refine (card_le_card (filter_subset ..)).trans_eq ?_
    simp [Fintype.card_piFinset, prod_const]
  have hC : 0 ≤ C := by
    have hlog : 0 ≤ Real.log (rosserGridModulus N r : ℝ) :=
      Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus N r))
    dsimp [C]
    positivity
  have hcost : (∑ _ : F, C) ≤ (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ r) * C := by
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hC
  refine (hsum.cost_mono hcost).congr ?_
  intro n _
  simp only [rosserDegreeCount, rosser_group_by_bins P N r D _ t (fun p hp' => (hp p hp').2), mul_sum]
  rw [sum_comm, Complex.re_sum, ← sum_attach F]
  rfl

theorem rosser_tuple_rank_le {r N D : ℕ} {t : Bool} {b : ℝ} (hb : 0 < b)
    (hN : 1 < N) (hD : D ≤ N) {x : Fin r → ℕ} (hx : ∀ i, (N : ℝ) ^ b ≤ x i)
    (ht : tupleRosserCut D t x) : r ≤ ⌈1 / b⌉₊ := by
  have hn' : (1 : ℝ) < N := by exact_mod_cast hN
  have hbound : ((N : ℝ) ^ b) ^ r ≤ (N : ℝ) := by
    have hprod := prod_le_prod₀ (s := (univ : Finset (Fin r)))
      (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun i _ => hx i)
    rw [prod_const, card_univ, Fintype.card_fin, ← Nat.cast_prod] at hprod
    exact hprod.trans (by exact_mod_cast ht.2.1.le.trans hD)
  by_contra! hr
  have hr' := (Nat.le_ceil (1 / b)).trans_lt (by exact_mod_cast hr : (⌈1 / b⌉₊ : ℝ) < r)
  have hexp : 1 < b * r := by linarith only [(div_lt_iff₀ hb).mp hr']
  have h := Real.rpow_lt_rpow_of_exponent_lt hn' hexp
  rw [Real.rpow_one, Real.rpow_mul_natCast (zero_lt_one.trans hn').le] at h
  exact (not_lt_of_ge hbound) h

end
end Dyadic2k.RI
end

/- DyadicSwitchDesign -/
section
namespace Dyadic2k.RI
noncomputable section

open Filter Finset

def firstSwitchBin (k j q : ℕ) : Prop :=
  cutoffLo k ≤ q ∧ q < cutoffMid k ∧ Nat.log 2 q = j

def firstSwitchBins (k : ℕ) : Finset ℕ := range (Nat.log 2 (cutoffMid k) + 1)

def firstSwitchLevel (k j : ℕ) : ℕ := dyadicFloorPower design k / binEnd j

open scoped Classical in
def firstSwitchUpper (k : ℕ) (w : ℕ → ArithmeticFunction ℝ) (q d : ℕ) : ℝ :=
  if inBand (cutoffLo k) (cutoffMid k) q then w (Nat.log 2 q) d else 0

theorem firstSwitchCoeff_eq_sum (k : ℕ) (w : ℕ → ArithmeticFunction ℝ) (r : ℕ) :
    switchCoeff (cutoffLo k) (cutoffMid k) (firstSwitchUpper k w) r =
      ∑ j ∈ firstSwitchBins k, (mark (firstSwitchBin k j) * w j) r := by
  apply switchCoeff_eq_sum_of_bins
  · intro q hprime hlo hhi
    refine ⟨Nat.log 2 q, mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hhi.le)),
      ⟨hlo, hhi, rfl⟩, fun j _ hj => hj.2.2.symm, ?_⟩
    intro d
    exact ite_eq_left (show inBand (cutoffLo k) (cutoffMid k) q from ⟨hprime, hlo, hhi⟩)
  · intro j _ q hq
    exact ⟨hq.1, hq.2.1⟩

theorem firstSwitchBin_prime_bounds {k j q : ℕ} (h : firstSwitchBin k j q) (hq : 0 < q) :
    q ≤ binEnd j ∧ binEnd j ≤ 2 * q := by
  rw [← h.2.2]
  refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le, ?_⟩
  unfold binEnd
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hq.ne')

theorem dyadicFloorPower_mul_le {a b c : ℝ} (hab : a + b ≤ c) (k : ℕ) :
    dyadicFloorPower a k * dyadicFloorPower b k ≤ dyadicFloorPower c k := by
  let H : ℝ := (2 ^ k : ℕ)
  have hp : 1 ≤ H := by dsimp [H]; exact_mod_cast (show 1 ≤ (2 : ℕ) ^ k from one_le_pow₀ (by norm_num))
  have hp0 := zero_lt_one.trans_le hp
  change ⌊H ^ a⌋₊ * ⌊H ^ b⌋₊ ≤ ⌊H ^ c⌋₊
  apply (Nat.le_floor_iff (by positivity)).mpr
  rw [Nat.cast_mul]
  calc
    _ ≤ H ^ a * H ^ b := mul_le_mul (Nat.floor_le (by positivity))
      (Nat.floor_le (by positivity)) (by positivity) (by positivity)
    _ ≤ _ := by rw [← Real.rpow_add hp0]; exact Real.rpow_le_rpow_of_exponent_le hp hab

theorem firstSwitchLevel_product_le (k j : ℕ) :
    binEnd j * firstSwitchLevel k j ≤ dyadicFloorPower design k := by
  unfold firstSwitchLevel
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

theorem firstSwitchUpper_support {k : ℕ} (w : ℕ → ArithmeticFunction ℝ) {σ : ℝ}
    (hσ : σ + design ≤ 14 / 25)
    (hw : ∀ j d, ¬ (Odd d ∧ d ≤ dyadicFloorPower σ k * firstSwitchLevel k j) → w j d = 0) :
    ∀ q d, ¬ (Odd d ∧ d ≤ sieveLevel k / q) → firstSwitchUpper k w q d = 0 := by
  classical
  intro q d hnot
  unfold firstSwitchUpper
  split
  · next hq =>
    apply hw
    intro hd
    have hqbin : firstSwitchBin k (Nat.log 2 q) q := ⟨hq.2.1, hq.2.2, rfl⟩
    have hqmax := (firstSwitchBin_prime_bounds hqbin hq.1.pos).1
    have hf := firstSwitchLevel_product_le k (Nat.log 2 q)
    have hD := dyadicFloorPower_mul_le hσ k
    have hprod : d * q ≤ sieveLevel k := by
      calc
        _ ≤ (dyadicFloorPower σ k * firstSwitchLevel k (Nat.log 2 q)) * binEnd (Nat.log 2 q) :=
          Nat.mul_le_mul hd.2 hqmax
        _ = dyadicFloorPower σ k * (binEnd (Nat.log 2 q) * firstSwitchLevel k (Nat.log 2 q)) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left _ hf).trans hD
    exact hnot ⟨hd.1, (Nat.le_div_iff_mul_le hq.1.pos).mpr hprod⟩
  · rfl

theorem firstSwitchLevel_near_quotient {k q : ℕ} (hq : 0 < q)
    (hX : 8 * (q : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ design) :
    let H : ℝ := (2 ^ k : ℕ)
    H ^ design / (8 * (q : ℝ)) ≤ (firstSwitchLevel k (Nat.log 2 q) : ℝ) ∧
      (firstSwitchLevel k (Nat.log 2 q) : ℝ) ≤ H ^ design / (q : ℝ) := by
  let H : ℝ := (2 ^ k : ℕ)
  let U := binEnd (Nat.log 2 q)
  have hU : 0 < U := by unfold U binEnd; positivity
  have hqb : q ≤ U ∧ U ≤ 2 * q := by
    refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le, ?_⟩
    dsimp only [U, binEnd]
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hq.ne')
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  have hX' : (1 : ℝ) ≤ H ^ design := by linarith [(by exact_mod_cast (Nat.succ_le_of_lt hq) : (1 : ℝ) ≤ q)]
  have hd := half_le_nat_floor hX'
  have hquot := FareyBrun.natDiv_le_div_le (dyadicFloorPower design k) U hU
  have hlo : H ^ design / (4 * (q : ℝ)) ≤ (dyadicFloorPower design k : ℝ) / U := by
    calc
      _ = (H ^ design / 2) / (2 * (q : ℝ)) := by field_simp; norm_num
      _ ≤ _ := div_le_div₀ (by positivity) hd hU' (by exact_mod_cast hqb.2)
  have hX'' : 2 ≤ H ^ design / (4 * (q : ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * (q : ℝ))).mpr
    linarith
  have h := hlo.trans hquot.2
  change H ^ design / (8 * (q : ℝ)) ≤ ((dyadicFloorPower design k / U : ℕ) : ℝ) ∧
    ((dyadicFloorPower design k / U : ℕ) : ℝ) ≤ H ^ design / (q : ℝ)
  constructor
  · rw [show H ^ design / (8 * (q : ℝ)) = (H ^ design / (4 * (q : ℝ))) / 2 by field_simp; norm_num]
    linarith
  · exact hquot.1.trans (div_le_div₀ (by positivity) (Nat.floor_le (by positivity)) hq'
      (by exact_mod_cast hqb.1))

theorem firstSwitchBins_card_le (k : ℕ) : (firstSwitchBins k).card ≤ k + 1 := by
  let H : ℝ := (2 ^ k : ℕ)
  have h1 : 1 ≤ H := by
    dsimp [H]
    exact_mod_cast (show 1 ≤ (2 : ℕ) ^ k from one_le_pow₀ (by norm_num))
  have hMid : cutoffMid k ≤ 2 ^ k := by
    change ⌈H ^ middle⌉₊ ≤ 2 ^ k
    apply Nat.ceil_le.mpr
    change H ^ middle ≤ H
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [middle, b] : middle ≤ 1)).trans_eq (Real.rpow_one _)
  rw [firstSwitchBins, card_range]
  have hlog : Nat.log 2 (cutoffMid k) ≤ Nat.log 2 (2 ^ k) := Nat.log_mono_right hMid
  rw [Nat.log_pow (by norm_num : (1 : ℕ) < 2)] at hlog
  omega

theorem firstSwitchBinEnd_le {k j : ℕ} (hj : j ∈ firstSwitchBins k) :
    (binEnd j : ℝ) ≤ 4 * (((2 ^ k : ℕ) : ℝ) ^ middle) := by
  let H : ℝ := (2 ^ k : ℕ)
  have h1 : 1 ≤ H := by
    dsimp [H]
    exact_mod_cast (show 1 ≤ (2 : ℕ) ^ k from one_le_pow₀ (by norm_num))
  have hpow : 1 ≤ H ^ middle := Real.one_le_rpow h1 (by norm_num [middle, b])
  have hm : cutoffMid k ≠ 0 := by
    change ⌈H ^ middle⌉₊ ≠ 0
    exact (Nat.lt_ceil.mpr (by linarith : (0 : ℝ) < H ^ middle)).ne'
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hpow' := (Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hj').trans (Nat.pow_log_le_self 2 hm)
  have hBin : binEnd j ≤ 2 * cutoffMid k := by
    unfold binEnd
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 hpow'
  have hcut := Nat.ceil_lt_add_one (zero_le_one.trans hpow)
  have hcast : (cutoffMid k : ℝ) ≤ 2 * H ^ middle := by
    change (⌈H ^ middle⌉₊ : ℝ) ≤ 2 * H ^ middle
    linarith
  have hBin' : (binEnd j : ℝ) ≤ 2 * (cutoffMid k : ℝ) := by exact_mod_cast hBin
  linarith

theorem eventually_firstSwitchLevels_lower_bound :
    ∀ᶠ k : ℕ in atTop, ∀ j ∈ firstSwitchBins k,
      ((2 ^ k : ℕ) : ℝ) ^ (design - middle) / 16 ≤ (firstSwitchLevel k j : ℝ) := by
  have hincr : 0 < design - middle := by norm_num [design, middle, b]
  have ht := (tendsto_rpow_atTop hincr).comp dyadicCast_tendsto_atTop
  filter_upwards [ht.eventually_ge_atTop (16 : ℝ),
    dyadicCast_tendsto_atTop.eventually_ge_atTop (1 : ℝ)] with k hk hH
  intro j hj
  let H : ℝ := (2 ^ k : ℕ)
  have hp : 0 < H := zero_lt_one.trans_le hH
  have hb : 0 < binEnd j := by unfold binEnd; positivity
  have hdiv := FareyBrun.natDiv_le_div_le (dyadicFloorPower design k) (binEnd j) hb
  have hlow : H ^ (design - middle) / 8 ≤ (dyadicFloorPower design k : ℝ) / binEnd j := by
    rw [Real.rpow_sub hp]
    calc
      _ = (H ^ design / 2) / (4 * H ^ middle) := by field_simp; norm_num
      _ ≤ _ := div_le_div₀ (by positivity)
        (half_le_nat_floor (Real.one_le_rpow hH (by norm_num [design])))
        (by exact_mod_cast hb) (firstSwitchBinEnd_le hj)
  have h := hlow.trans hdiv.2
  change 16 ≤ H ^ (design - middle) at hk
  change H ^ (design - middle) / 16 ≤ (↑(dyadicFloorPower design k / binEnd j : ℕ) : ℝ)
  linarith

end
end Dyadic2k.RI
end

end
