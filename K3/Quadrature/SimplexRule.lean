import K3.Quadrature.Simplex

/-! # Subdivision and the error in a single simplex average -/

/-! The columns of each vertex matrix, and the two sums of
columns controlling the scores, each attain two adjacent values. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


def between {n : ℕ} (b : Tuple (n+1)) (u : ℕ) : Prop :=
  (∀ i, b i = u ∨ b i = u+1) ∧ (∃ i, b i = u) ∧ (∃ i, b i = u+1)

instance {n} (b : Tuple (n+1)) (u : ℕ) : Decidable (between b u) := by
  unfold between;infer_instance

def Piece (n a : ℕ) := Dim n ∧ a < (vertices n).length
def col (n a j : ℕ) : Tuple (n+1) := fun i => vertex n a i j
def mix (n a : ℕ) (y : Space (n+1)) (j : ℕ) := ∑ i, y i * (col n a j i:ℝ)

def Interior {n : ℕ} (y : Space (n+1)) := (∀ i, 0 < y i) ∧ ∑ i, y i = 1

variable {n a k : ℕ} {y : Space (n+1)}

theorem piece_data (hn : Dim n) :
    ∀ a : Fin (vertices n).length,
    (∀ j : Fin (n+1), between (col n a j) 0) ∧
    (∀ i : Fin (n+1), ∑ j : Fin (n+1), col n a j i = carry n a) ∧
    (n=3 → between (col n a 0 + col n a 1) (axisX a) ∧
      between (col n a 0 + col n a 2) (axisY a)) := by
  rcases hn with ⟨hl,hr⟩
  interval_cases n <;> decide +kernel

theorem interior_bary {x : Space n} (hx : x ∈ simplex n) : Interior (bary x) :=
  ⟨bary_pos hx,bary_sum _⟩

theorem interior_lambda (hn : Dim n) (hk : k < length n) : Interior (lambda n k) := by
  have he : ∀ k : Fin (length n), ∀ j : Fin (n+1), 0 < scaled n k j := by
    rcases hn with ⟨hl,hr⟩
    interval_cases n <;> decide +kernel
  refine ⟨fun i => ?_,lambda_sum hn hk⟩
  exact div_pos (Nat.cast_pos.mpr (he ⟨k,hk⟩ i)) (by norm_num)

theorem step_interior (hy : Interior y) {b : Tuple (n+1)} {u : ℕ} (hb : between b u) :
    (∑ i, y i * (b i:ℝ)) ∈ Set.Ioo (u:ℝ) (u+1) := by
  have eq (t : ℝ) : ∑ i, y i*t = t := by rw [← sum_mul,hy.2,one_mul]
  have hh (i) : u ≤ b i ∧ b i ≤ u+1 := by rcases hb.1 i with h|h <;> omega
  constructor
  · conv_lhs => rw [← eq (u:ℝ)]
    obtain ⟨i,hi⟩ := hb.2.2
    apply sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hh j).1) (hy.1 j).le)
    exact ⟨i,mem_univ _,mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (by omega)) (hy.1 i)⟩
  · conv_rhs => rw [← eq ((u:ℝ)+1)]
    obtain ⟨i,hi⟩ := hb.2.1
    apply sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (by exact_mod_cast (hh j).2) (hy.1 j).le)
    exact ⟨i,mem_univ _,mul_lt_mul_of_pos_left (by rw [hi];linarith) (hy.1 i)⟩

theorem Piece.inside (ha : Piece n a) (hy : Interior y) (j : Fin (n+1)) :
    mix n a y j ∈ Set.Ioo (0:ℝ) 1 := by
  simpa only [mix,Nat.cast_zero,zero_add] using step_interior hy
    ((piece_data ha.1 ⟨a,ha.2⟩).1 j)

theorem Piece.total (ha : Piece n a) (hy : Interior y) :
    ∑ j : Fin (n+1), mix n a y j = carry n a := by
  unfold mix
  rw [sum_comm]
  simp only [← mul_sum,← Nat.cast_sum,(piece_data ha.1 ⟨a,ha.2⟩).2.1,← sum_mul,hy.2,one_mul]

theorem Piece.axes (ha : Piece n a) (hy : Interior y) (hn : n=3) :
    mix n a y 0 + mix n a y 1 ∈ Set.Ioo (axisX a:ℝ) (axisX a+1) ∧
    mix n a y 0 + mix n a y 2 ∈ Set.Ioo (axisY a:ℝ) (axisY a+1) := by
  obtain ⟨hx,hz⟩ := (piece_data ha.1 ⟨a,ha.2⟩).2.2 hn
  simpa only [mix,Pi.add_apply,Nat.cast_add,mul_add,sum_add_distrib] using
    And.intro (step_interior hy hx) (step_interior hy hz)

end K3.Gram.Grid
end

noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


variable {n a k : ℕ}

theorem place_eq (hn : Dim n) (hk : k < length n) (j : ℕ) :
    location (place n a k j) = mix n a (lambda n k) j := by
  have h := rule_ok hn.1 hn.2 ⟨k,hk⟩
  have hd : (0:ℝ) < denom n k := Nat.cast_pos.mpr h.1
  have he : ((840 / denom n k:ℕ):ℝ)*denom n k=840 := by exact_mod_cast h.2.1
  rw [location,place]
  simp only [Mask.Exact.addN_eq,← Fin.sum_univ_eq_sum_range,mix,col,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [lambda,scaled,Nat.cast_mul,Nat.cast_mul]
  field_simp
  linear_combination -(numerator n k i:ℝ)*vertex n a i j * he

theorem Piece.valid (ha : Piece n a) (hk : k < length n) (j : ℕ) (hj : j ≤ n) :
    Valid (place n a k j) := by
  have hd : 0 < (place n a k j).2 := (rule_ok ha.1.1 ha.1.2 ⟨k,hk⟩).1
  have he : location (place n a k j) < 1 := by
    rw [place_eq ha.1 hk]
    exact (ha.inside (interior_lambda ha.1 hk) ⟨j,Nat.lt_succ_of_le hj⟩).2
  exact ⟨hd,Nat.cast_le (α:=ℝ) |>.mp ((div_le_one (by positivity)).mp he.le)⟩

theorem mix_deg (n a j : ℕ) : Degree n 1 (fun y => mix n a y j) := by
  unfold mix
  simp only [mul_comm _ (col _ _ _ _:ℝ)]
  exact Degree.sum (fun i _ => Degree.scale _ (Degree.coord i))

theorem centred_deg (n a j : ℕ) :
    Degree n 1 (fun y => 2*mix n a y j-1) := by
  simp only [sub_eq_add_neg]
  exact (Degree.scale _ (mix_deg _ _ _)).add (.const _)

end K3.Gram.Grid
end

/-! Remove all terms of total degree at least six from a
product of centred cell polynomials. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


abbrev Powers (n : ℕ) := Fin (n+1) → Fin 6
abbrev Models (n : ℕ) := Fin (n+1) → Coeff

def totalDeg {n} (b : Powers n) := ∑ j, (b j).val
def powers {n} (c : Models n) (a : ℕ) (b : Powers n) : Expr n :=
  fun y => ∏ j, ((c j (b j):ℝ)/B) * (2*mix n a y j-1)^(b j).val
def reduced {n} (c : Models n) (a : ℕ) : Expr n :=
  fun y => ∑ b : Powers n with totalDeg b ≤ 5, powers c a b y
def modelProd {n} (c : Models n) (a : ℕ) : Expr n :=
  fun y => ∏ j, polynomial (c j) (mix n a y j)
def decay {n} (c : Models n) (A : ℝ) :=
  ∀ j, ∀ k < 6, |(c j k:ℝ)/B| ≤ A/120^k
def remainder (n : ℕ) (A : ℝ) := 6^(n+1)*A^(n+1)/120^6

variable {n a : ℕ} {c : Models n} {b : Powers n} {A : ℝ} {y : Space (n+1)}

theorem Degree.increase {d k : ℕ} {f : Expr n} (h : Degree n d f) (hs : d ≤ k) :
    Degree n k f := by
  induction h with
  | mono b hb => exact .mono b (hb.trans hs)
  | scale t _ ih => exact .scale t ih
  | add _ _ ih ih' => exact .add ih ih'

theorem reduced_degree (c : Models n) (a : ℕ) : Degree n 5 (reduced c a) := by
  apply Degree.sum (F:=powers c a)
  intro b hb
  apply Degree.increase _ (mem_filter.mp hb).2
  exact Degree.prod _ (fun j => Degree.scale _ ((centred_deg n a j).power (b j)))

theorem expansion (c : Models n) (a : ℕ) (y : Space (n+1)) :
    modelProd c a y = ∑ b : Powers n, powers c a b y := by
  simp only [modelProd,polynomial,← Fin.sum_univ_eq_sum_range]
  exact Fintype.prod_sum (fun j (k : Fin 6) =>
    ((c j k:ℝ)/B) * (2*mix n a y j-1)^k.val)

theorem power_bound (ha : Piece n a) (hy : Interior y) (hc : decay c A) (b : Powers n) :
    |powers c a b y| ≤ A^(n+1)/120^(totalDeg b) := by
  rw [powers,abs_prod]
  have he (j : Fin (n+1)) (_ : j ∈ univ) :
      |(c j (b j):ℝ)/B * (2*mix n a y j-1)^(b j).val| ≤ A/120^(b j).val := by
    have hx := ha.inside hy j
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (centred_abs ⟨hx.1.le,hx.2.le⟩))).trans (hc j _ (b j).isLt)
  apply (prod_le_prod₀ (fun _ _ => abs_nonneg _) he).trans
  simp only [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,
    totalDeg,le_refl]

theorem truncation (ha : Piece n a) (hy : Interior y) (hc : decay c A) (hA : 0 ≤ A) :
    |modelProd c a y - reduced c a y| ≤ remainder n A := by
  rw [expansion,reduced,← sum_filter_add_sum_filter_not _ (fun b : Powers n => totalDeg b ≤ 5),
    add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _b : Powers n with ¬totalDeg _b ≤ 5, A^(n+1)/120^6)
  · exact sum_le_sum fun b hb => (power_bound ha hy hc b).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (pow_le_pow_right₀ (by norm_num) (by have := (mem_filter.mp hb).2;omega)))
  · apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;positivity)).trans
    simp only [sum_const,nsmul_eq_mul,card_univ,Powers,Fintype.card_fun,Fintype.card_fin,
      Nat.cast_pow,Nat.cast_ofNat,remainder,← mul_div_assoc,le_refl]

end K3.Gram.Grid
end

/-! A single error budget, valid for every support type.
The magnitude bound on the coefficients is used twice, first
for uniform approximation and then for the discarded powers. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


theorem product_change {n : ℕ} {f g : Space (n+1)} {A e : ℝ} (ha : 0 < A) (he : 0 ≤ e)
    (hf : ∀ j, |f j| ≤ A) (hg : ∀ j, |g j| ≤ A) (hd : ∀ j, |f j-g j| ≤ e) :
    |(∏ j, f j) - ∏ j, g j| ≤ (n+1:ℝ)*e*A^n := by
  have H (s : Finset (Fin (n+1))) :
      |(∏ j ∈ s, f j) - ∏ j ∈ s, g j| * A ≤ s.card*e*A^s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have ht : |∏ i ∈ s, g i| ≤ A^s.card := by
        rw [abs_prod]
        simpa only [prod_const] using prod_le_prod₀ (s:=s) (fun _ _ => abs_nonneg _)
          (fun k _ => hg k)
      rw [prod_insert hj,prod_insert hj,card_insert_of_notMem hj,Nat.cast_succ,pow_succ]
      refine (mul_le_mul_of_nonneg_right
        (abs_sub_le _ (f j * ∏ i ∈ s, g i) _) ha.le).trans ?_
      rw [← mul_sub,← sub_mul,abs_mul,abs_mul,add_mul]
      have hu := mul_le_mul_of_nonneg_left ih ha.le
      have hs := mul_le_mul_of_nonneg_right (mul_le_mul (hd j) ht (abs_nonneg _) he) ha.le
      linarith only [hu,hs,mul_le_mul_of_nonneg_right (hf j)
        (mul_nonneg (abs_nonneg ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)) ha.le)]
  apply le_of_mul_le_mul_right _ ha
  simpa only [card_univ,Fintype.card_fin,Nat.cast_succ,pow_succ,mul_assoc] using H univ

def tolerance (n : ℕ) (A : ℝ) := (n+1:ℝ)*(1/2^26)*(5/4*A)^n + remainder n A
def allowance (n : ℕ) (A : ℝ) := (n+1:ℝ)*A^n/CF

theorem cost_bound {n : ℕ} {A : ℝ} (hn : Dim n) (hA : 3 ≤ A) (hB : A ≤ 14) :
    7*tolerance n A ≤ allowance n A := by
  have ha : 0 < A := by linarith
  have he := mul_le_mul_of_nonneg_right hB (pow_nonneg ha.le n)
  rcases hn with ⟨hl,hr⟩
  interval_cases n <;> norm_num [tolerance,remainder,allowance,CF] at * <;>
    linarith only [he,ha,sq_pos_of_pos ha,pow_pos ha 3]

variable {n a : ℕ} {A : ℝ} {y : Space (n+1)} {c : Models n}

theorem close_model (ha : Piece n a) (hy : Interior y) (hA : 3 ≤ A)
    (hc : decay c A) (hm : ∀ j, |polynomial (c j) (mix n a y j)| ≤ 21/20*A)
    {v : Space (n+1)} (he : ∀ j, |v j - polynomial (c j) (mix n a y j)| ≤ 1/2^26) :
    |(∏ j, v j) - reduced c a y| ≤ tolerance n A := by
  refine (abs_sub_le _ (modelProd c a y) _).trans (add_le_add ?_
    (truncation ha hy hc (by linarith)))
  apply product_change (by linarith) (by norm_num) _ _ he
  · intro j
    have ht := (abs_sub_le (v j) (polynomial (c j) (mix n a y j)) 0)
    rw [sub_zero,sub_zero] at ht
    linarith only [ht,he j,hm j,hA]
  · intro j;linarith only [hm j,hA]

end K3.Gram.Grid
end

/-! The negative class is multiplied by its sign before rounding.
Only one sign is restored for an odd number of negative factors. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


def oriented (v : Chart) (s : ℤ) (i : ℕ) : Coeff := fun k => s * coeff v i k

def signedDensity (p : ℕ) (b : Bool) (x : ℝ) :=
  (polarity b:ℝ)*density (threshold p) (polarity b) x

variable {v w : Chart} {s : ℤ} {p i : ℕ} {u : ℝ} {r : Node}

theorem oriented_poly (v : Chart) (s : ℤ) (i : ℕ) (u : ℝ) :
    polynomial (oriented v s i) u = (s:ℝ)*polynomial (coeff v i) u := by
  rw [polynomial,polynomial,mul_sum]
  exact sum_congr rfl fun k _ => by rw [oriented,Int.cast_mul];ring

theorem Verified.oriented_small (h : Verified p s v) (hi : i < 800) {k} (hk : k < 6) :
    |(oriented v s i k:ℝ)/B| ≤ bound p/120^k := by
  have hs : |(s:ℝ)|=1 := by exact_mod_cast h.sign
  rw [oriented,Int.cast_mul,mul_div_assoc,abs_mul,hs,one_mul]
  exact h.coeff_le hi hk

theorem Verified.uniform (h : Verified p s v) (hi : i < 800) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |polynomial (oriented v s i) u| ≤ 21/20*bound p := by
  have hs : |(s:ℝ)|=1 := by exact_mod_cast h.sign
  rw [oriented_poly,abs_mul,hs,one_mul,polynomial_eq,abs_div,abs_of_pos b_pos]
  apply le_trans _ (h.norm_le hi)
  apply div_le_div_of_nonneg_right _ b_pos.le
  rw [sum6,norm1,addI_eq,Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun k _ => ?_
  rw [abs_mul,abs_pow,Int.cast_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (centred_abs hu))

theorem Verified.true_oriented (h : Verified p s v) (hi : i < 800) (hp : p ≤ i)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |(s:ℝ)*density (threshold p) s (point i u) - polynomial (oriented v s i) u| ≤ 1/2^26 := by
  have hs : |(s:ℝ)|=1 := by exact_mod_cast h.sign
  rw [oriented_poly,← mul_sub,abs_mul,hs,one_mul]
  exact (h.approx hi hp hu).trans (by norm_num [E])

theorem Verified.node_oriented (h : Verified p s v) (hi : i < 800) (hr : Valid r) :
    |(sample s (coeff v i) r:ℝ)/FP - polynomial (oriented v s i) (location r)| ≤ 1/2^26 := by
  have hs : |(s:ℝ)|=1 := by exact_mod_cast h.sign
  have he : (s:ℝ)*s=1 := by rw [← sq,← sq_abs,hs,one_pow]
  have ht := h.sample_error hi hr
  rw [← one_mul (|_ - _|),← hs,← abs_mul,mul_sub,sampleReal,← mul_div_assoc,← mul_assoc,he,
    one_mul,← oriented_poly,hs] at ht
  exact ht

theorem threshold_low (hp : 60 ≤ p) : 0.075 ≤ threshold p := by
  rw [threshold,le_div_iff₀ (by norm_num)]
  linarith only [show (60:ℝ) ≤ p by exact_mod_cast hp]

theorem signed_nice (hp : 60 ≤ p) (b : Bool) : Nice (signedDensity p b) :=
  (density_dde (threshold_low hp) _).nice.times _

end K3.Gram.Grid
end

/-! On one simplex, the same reduced polynomial approximates
the true integrand and the values used by the integer rule. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


def productAt (p n q : ℕ) (x : Space (n+1)) :=
  ∏ j : Fin (n+1), signedDensity p (plus n q j) (x j)
def site (p n a : ℕ) (b : Tuple (n+1)) (y : Space (n+1)) : Space (n+1) :=
  fun j => point (p+b j) (mix n a y j)
def actual (p n a q : ℕ) (b : Tuple (n+1)) : Expr n :=
  fun y => productAt p n q (site p n a b y)
def localModel (v w : Chart) (p n q : ℕ) (b : Tuple (n+1)) : Models n :=
  fun j => oriented (pick v w (plus n q j)) (polarity (plus n q j)) (p+b j)
def measured (v w : Chart) (p n a q : ℕ) (b : Tuple (n+1)) (k : ℕ) :=
  (samplesAt v w p n a k q b:ℝ) / (FP:ℝ)^(n+1)

variable {n a p q k : ℕ} {b : Tuple (n+1)} {v w : Chart}

theorem product_nice (hp : 60 ≤ p) (n q : ℕ) : Nice (productAt p n q) :=
  Nice.prod (a:=fun (j : Fin (n+1)) (x : Space (n+1)) => signedDensity p (plus n q j) (x j))
    fun j _ => (signed_nice hp _).comp (measurable_pi_apply j)

theorem cont_site (p n a : ℕ) (b : Tuple (n+1)) : Continuous (site p n a b) := by
  apply continuous_pi
  intro j
  simp only [site,point]
  exact (continuous_const.add (mix_deg n a j).cont).div_const _

theorem actual_int (hp : 60 ≤ p) (n a q : ℕ) (b : Tuple (n+1)) :
    IntegrableOn (fun x => actual p n a q b (bary x)) (simplex n) := by
  let _ : IsFiniteMeasure (volume.restrict (simplex n)) :=
    isFiniteMeasure_restrict.mpr (simplex_finite n).ne
  exact ((product_nice hp n q).comp
    ((cont_site p n a b).comp (continuous_pi cont_bary)).measurable).integrable _

theorem Evaluated.per_point (h : Evaluated p v w) (ha : Piece n a) (hb : b ∈ faces p n a)
    (q : ℕ) {y : Space (n+1)} (hy : Interior y) {f : Space (n+1)}
    (he : ∀ j, |f j - polynomial (localModel v w p n q b j) (mix n a y j)| ≤ 1/2^26) :
    |(∏ j, f j) - reduced (localModel v w p n q b) a y| ≤ tolerance n (bound p) := by
  apply close_model ha hy (bound_range h.1.min h.1.max).1 _ _ he
  · exact fun j _ hk => (h.verified _).oriented_small (faces_lt hb j) hk
  · intro j
    have ht := ha.inside hy j
    exact (h.verified _).uniform (faces_lt hb j) ⟨ht.1.le,ht.2.le⟩

theorem Evaluated.per_vertex (h : Evaluated p v w) (ha : Piece n a)
    (hb : b ∈ faces p n a) (q : ℕ) (hk : k < length n) :
    |reduced (localModel v w p n q b) a (lambda n k) - measured v w p n a q b k| ≤
      tolerance n (bound p) := by
  let f : Space (n+1) := fun j => (mag v w (plus n q j) (p+b j) (place n a k j):ℝ)/FP
  have he : measured v w p n a q b k = ∏ j, f j := by
    simp only [measured,samplesAt,f,prod_div_distrib,Nat.cast_prod,prod_const,card_univ,
      Fintype.card_fin]
  rw [abs_sub_comm,he]
  apply h.per_point ha hb q (interior_lambda ha.1 hk)
  intro j
  rw [← place_eq ha.1 hk]
  exact (h.verified _).node_oriented (faces_lt hb j) (ha.valid hk _ (Nat.le_of_lt_succ j.isLt))

theorem Evaluated.cubature (h : Evaluated p v w) (ha : Piece n a)
    (hb : b ∈ faces p n a) (q : ℕ) :
    |average n (actual p n a q b) - observe n (measured v w p n a q b)| ≤
      allowance n (bound p) := by
  have hr := bound_range h.1.min h.1.max
  have hu := reduced_degree (localModel v w p n q b) a
  have ht : 0 ≤ tolerance n (bound p) := by
    have : 0 < bound p := by linarith only [hr.1]
    unfold tolerance remainder;positivity
  refine (abs_sub_le _ (average n (reduced (localModel v w p n q b) a)) _).trans ?_
  refine (add_le_add (average_error (C:=tolerance n (bound p)) (actual_int h.1.min _ _ _ _) hu ?_)
    (show |average n _ - observe n _| ≤ 6*tolerance n (bound p) from ?_)).trans ?_
  · intro x hx
    apply h.per_point ha hb q (interior_bary hx)
    intro j
    have hj := ha.inside (interior_bary hx) j
    exact (h.verified _).true_oriented (faces_lt hb j) (Nat.le_add_right _ _) ⟨hj.1.le,hj.2.le⟩
  · rw [hu.exact_rule ha.1 le_rfl]
    exact observe_error ha.1 ht (fun _ hk => h.per_vertex ha hb q hk)
  · linarith only [cost_bound ha.1 hr.1 hr.2]

end K3.Gram.Grid
end
