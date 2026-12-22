import K3.Reduction
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.SteppedVariance
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Normed.Group.AddCircle

/-! # Approximation on translated arcs -/

/-! Rational translates in §6. The finite DFT and the exact support of D
give the required decompositions on the full circle. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace K3

def Supported (N : ℕ) (a : ℕ → ℝ) : Prop := ∀ n, N < n → a n = 0

theorem prime_supported (N : ℕ) : Supported N (P N) := by
  intro n h
  simp [P,primeCount,admissible,not_le.mpr h]

theorem model_supported (N q : ℕ) : Supported N (model N q) := by
  intro n h
  simp [model,not_le.mpr h]

theorem W_supported (N i : ℕ) : Supported N (W N i) := by
  intro n h
  simp [W,flag,rough,inWindow,not_le.mpr h]

theorem wave_add_arg (m : ℤ) (x y : Torus) :
    wave m (x+y) = wave m x * wave m y := by
  simp only [wave,fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]

theorem wave_sub_arg (m : ℤ) (x y : Torus) :
    wave m (x-y) = wave m x * conj (wave m y) := by
  rw [sub_eq_add_neg,wave_add_arg]
  congr 1
  rw [show wave m (-y) = wave (-m) y by simp only [wave,fourier_apply,smul_neg,neg_smul]]
  exact fourier_neg

theorem wave_index (m : ℤ) (s : ℕ) (x : Torus) :
    wave m (s • x) = wave (m*s) x := by
  rw [wave,wave,fourier_apply,fourier_apply,mul_smul,natCast_zsmul]

def shift {q : ℕ} [NeZero q] (j : ZMod q) : Torus := ZMod.toAddCircle j

theorem shift_q {q : ℕ} [NeZero q] (j : ZMod q) : q • shift j = 0 := by
  change q • ZMod.toAddCircle j = 0
  rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]

theorem wave_shift {q : ℕ} [NeZero q] (j : ZMod q) (n : ℕ) :
    wave n (shift j) = ZMod.stdAddChar (j*(n:ZMod q)) := by
  change wave n (ZMod.toAddCircle j) = (AddCircle.toCircle (ZMod.toAddCircle (j*(n:ZMod q))) : ℂ)
  rw [wave,fourier_apply,natCast_zsmul,← map_nsmul,nsmul_eq_mul,mul_comm]

def wFourier (q : ℕ) [NeZero q] (j : ZMod q) : ℂ :=
  (q:ℂ)⁻¹ * ZMod.dft (fun x => (w0 q x : ℂ)) j

theorem w_expansion (q : ℕ) [NeZero q] (n : ℕ) :
    (weight q n : ℂ) = ∑ j : ZMod q, wFourier q j * wave n (shift j) := by
  let g := fun x : ZMod q => (w0 q x : ℂ)
  have he := congrFun (ZMod.dft.symm_apply_apply g) (n:ZMod q)
  rw [ZMod.invDFT_apply] at he
  simp only [smul_eq_mul,mul_sum] at he
  change g n = _
  rw [← he]
  exact sum_congr rfl fun j _ => by rw [wave_shift];unfold wFourier g;ring

theorem poly_weighted (K q : ℕ) [NeZero q] (a : ℕ → ℝ) (x : Torus) :
    poly K (fun n => weight q n * a n) x =
    ∑ j : ZMod q, wFourier q j * poly K a (x+shift j) := by
  simp only [poly,Complex.ofReal_mul,w_expansion,sum_mul,mul_sum,wave_add_arg]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem poly_tr {N K h : ℕ} {a : ℕ → ℝ} (ha : Supported N a) (hk : N+h ≤ K)
    (x : Torus) : poly K (tr a h) x = poly N a x * wave h x := by
  have sub : Ico h (h+(N+1)) ⊆ range (K+1) := by
    intro n hn
    rw [mem_Ico] at hn
    exact mem_range.mpr (by omega)
  have he : ∑ n ∈ Ico h (h+(N+1)), (tr a h n : ℂ)*wave n x = poly K (tr a h) x := by
    refine sum_subset sub ?_
    intro n _ hn
    rw [mem_Ico,not_and] at hn
    by_cases hu : h ≤ n
    · have hm := hn hu
      simp [tr,hu,ha (n-h) (by omega)]
    · simp [tr,hu]
  rw [← he,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,poly,sum_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [tr,ite_eq_left (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      Nat.cast_add,show wave ((h:ℤ)+n) x = wave h x * wave n x from fourier_add]
  ring

theorem z_sum (N L : ℕ) (x : Torus) :
    z N L x = (∑ j ∈ Icc 1 L, wave ((2^j:ℕ):ℤ) x) / (L:ℂ) := by
  have hpow (n : ℕ) :
      (powCount L n : ℂ) = ∑ j ∈ Icc 1 L, if 2^j=n then (1:ℂ) else 0 := by
    rw [sum_boole]
    rfl
  simp only [z,poly,D,Complex.ofReal_div,Complex.ofReal_natCast,hpow,
    div_mul_eq_mul_div,sum_mul,← sum_div]
  rw [sum_comm]
  refine congrArg (fun u : ℂ => u/L) (sum_congr rfl fun j hj => ?_)
  have ht : 2^j ≤ cutoff N L :=
    (Nat.pow_le_pow_right (by decide : 0<2) (mem_Icc.mp hj).2).trans (Nat.le_add_left _ _)
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_range,Nat.lt_succ_iff,ite_eq_left ht]

theorem poly_conv_D {N : ℕ} {a : ℕ → ℝ} (ha : Supported N a) (L : ℕ) (x : Torus) :
    poly (cutoff N L) (conv a (D L)) x = z N L x * poly N a x := by
  rw [z_sum,div_mul_eq_mul_div,sum_mul,poly]
  simp only [conv_D, exAvg, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
    div_mul_eq_mul_div,sum_mul,← sum_div]
  rw [sum_comm]
  refine congrArg (fun u : ℂ => u/L) (sum_congr rfl fun j hj => ?_)
  have ht : N + 2^j ≤ cutoff N L :=
    Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0<2) (mem_Icc.mp hj).2) N
  rw [mul_comm]
  exact poly_tr ha ht x

theorem shiftedPoly_expansion {N q : ℕ} [NeZero q] {a : ℕ → ℝ} (ha : Supported N a)
    (x : Torus) :
    shiftedPoly N q a x = ∑ j : ZMod q,
      wFourier q j * (z N (length N) (x+shift j) * poly N a (x+shift j)) := by
  unfold shiftedPoly shifted
  rw [poly_weighted]
  simp_rw [poly_conv_D ha]

end K3
end

/-! Separating two bounded integer comparisons. An equality has cost
one by finite Fourier inversion. Repeated halving gives a logarithmic
cost for an order comparison, also when one endpoint is included. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace K3

abbrev MatrixWeight := ℕ → ℕ → ℂ

inductive SeparableWeight : MatrixWeight → ℝ → Prop where
  | zero : SeparableWeight 0 0
  | rank (a b : ℕ → ℂ) (ha : ∀ k, ‖a k‖ ≤ 1) (hb : ∀ s, ‖b s‖ ≤ 1) :
      SeparableWeight (fun k s => a k * b s) 1
  | add {f g : MatrixWeight} {A B : ℝ} (hf : SeparableWeight f A)
      (hg : SeparableWeight g B) : SeparableWeight (f+g) (A+B)
  | scale (c : ℂ) {f : MatrixWeight} {A : ℝ} (hf : SeparableWeight f A) :
      SeparableWeight (fun k s => c * f k s) (‖c‖ * A)

theorem sep_sum {ι : Type*} (s : Finset ι) {f : ι → MatrixWeight} {a : ι → ℝ}
    (h : ∀ j ∈ s, SeparableWeight (f j) (a j)) :
    SeparableWeight (fun k l => ∑ j ∈ s, f j k l) (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact SeparableWeight.zero
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))

theorem SeparableWeight.prod_rank {f : MatrixWeight} {A : ℝ} (hf : SeparableWeight f A)
    {a b : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) (hb : ∀ l, ‖b l‖ ≤ 1) :
    SeparableWeight (fun k l => f k l * (a k*b l)) A := by
  induction hf with
  | zero => simp only [Pi.zero_apply,zero_mul]; exact SeparableWeight.zero
  | rank u v hu hv =>
    have hr := SeparableWeight.rank (fun k => u k * a k) (fun l => v l * b l)
      (fun k => by rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) (hu k)).trans (ha k))
      (fun l => by rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) (hv l)).trans (hb l))
    convert hr using 1
    funext k l
    ring
  | add _ _ ih1 ih2 =>
    simp only [Pi.add_apply,add_mul]
    exact ih1.add ih2
  | scale c _ ih =>
    simp_rw [mul_assoc c]
    exact ih.scale c

theorem SeparableWeight.mul {f g : MatrixWeight} {A B : ℝ} (hf : SeparableWeight f A)
    (hg : SeparableWeight g B) : SeparableWeight (fun k l => f k l * g k l) (A*B) := by
  induction hg with
  | zero =>
    simp only [Pi.zero_apply,mul_zero]
    exact SeparableWeight.zero
  | rank a b ha hb => rw [mul_one];exact hf.prod_rank ha hb
  | add _ _ ih1 ih2 =>
    simp only [Pi.add_apply,mul_add]
    exact ih1.add ih2
  | scale c _ ih =>
    rw [mul_left_comm A]
    convert ih.scale c using 1
    funext k l
    ring

theorem separable_sub {f g : MatrixWeight} {A B : ℝ} (hf : SeparableWeight f A)
    (hg : SeparableWeight g B) : SeparableWeight (fun k l => f k l - g k l) (A+B) := by
  have h := hf.add (hg.scale (-1))
  simp only [norm_neg,norm_one,one_mul,neg_mul,Pi.add_def] at h
  simpa only [sub_eq_add_neg] using h

theorem std_norm {m : ℕ} [NeZero m] (d : ZMod m) :
    ‖ZMod.stdAddChar d‖ = 1 := by rw [ZMod.stdAddChar_apply,Circle.norm_coe]

theorem ortho_nat {m : ℕ} [NeZero m] {u v : ℕ} (hu : u < m) (hv : v < m) :
    (∑ j : ZMod m, (m:ℂ)⁻¹ * (ZMod.stdAddChar ((u:ZMod m)*j) *
          ZMod.stdAddChar (-((v:ZMod m)*j)))) = if u=v then (1:ℂ) else 0 := by
  simp only [← AddChar.map_add_eq_mul,← sub_eq_add_neg,← sub_mul,← mul_sum]
  by_cases he : u=v
  · subst v
    simp only [sub_self,zero_mul,AddChar.map_zero_eq_one,sum_const,card_univ,ZMod.card,
      nsmul_eq_mul,mul_one,ite_true]
    exact inv_mul_cancel₀ (by exact_mod_cast NeZero.ne m)
  · have hn : (u:ZMod m)-(v:ZMod m) ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      exact he ((ZMod.val_natCast_of_lt hu).symm.trans
        ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt hv)))
    have h1 : (∑ j : ZMod m, ZMod.stdAddChar (((u:ZMod m)-(v:ZMod m))*j)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hn)
    rw [h1,mul_zero,ite_eq_right he]

def equalWeight (a b : ℕ → ℕ) : MatrixWeight :=
  fun k l => if a k=b l then 1 else 0

theorem sep_eq {a b : ℕ → ℕ} {m : ℕ} [NeZero m] (ha : ∀ k, a k < m) (hb : ∀ l, b l < m) :
    SeparableWeight (equalWeight a b) 1 := by
  let x := fun (j : ZMod m) k => ZMod.stdAddChar ((a k:ZMod m)*j)
  let y := fun (j : ZMod m) l => ZMod.stdAddChar (-((b l:ZMod m)*j))
  let f := fun (j : ZMod m) k l => (m:ℂ)⁻¹ * (x j k * y j l)
  have he : equalWeight a b = fun k l => ∑ j, f j k l :=
    funext fun k => funext fun l => (ortho_nat (ha k) (hb l)).symm
  have hs := sep_sum (f:=f) (a:=fun _ => ‖(m:ℂ)⁻¹‖*(1:ℝ)) univ (fun j _ =>
    (SeparableWeight.rank (x j) (y j) (fun _ => (std_norm _).le)
      (fun _ => (std_norm _).le)).scale (m:ℂ)⁻¹)
  have hM : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,norm_inv,Complex.norm_natCast,
    mul_inv_cancel₀ hM] at hs
  rw [he]
  exact hs

def geWeight (a b : ℕ → ℕ) : MatrixWeight := fun k l => if b l ≤ a k then 1 else 0

theorem sep_ge {a b : ℕ → ℕ} (h : ℕ) (ha : ∀ k, a k < 2^h) (hb : ∀ l, b l < 2^h) :
    SeparableWeight (geWeight a b) (h+1:ℝ) := by
  induction h generalizing a b with
  | zero =>
    have he : geWeight a b = fun _ _ => (1:ℂ)*1 := by
      funext k l
      have h1 := ha k
      have h2 := hb l
      rw [geWeight,ite_eq_left (by simp at h1 h2;omega),one_mul]
    rw [he,Nat.cast_zero,zero_add]
    exact SeparableWeight.rank _ _ (fun _ => norm_one.le) (fun _ => norm_one.le)
  | succ h ih =>
    let u := fun k => a k / 2
    let v := fun l => b l / 2
    have hu : ∀ k, u k < 2^h := by
      intro k
      have hk := ha k
      rw [pow_succ] at hk
      unfold u;omega
    have hv : ∀ l, v l < 2^h := by
      intro l
      have hl := hb l
      rw [pow_succ] at hl
      unfold v;omega
    let r := fun k => if a k % 2 = 0 then (1:ℂ) else 0
    let s := fun l => if b l % 2 = 1 then (1:ℂ) else 0
    have hr : ∀ k, ‖r k‖ ≤ 1 := fun k => by unfold r;split <;> simp
    have hs : ∀ l, ‖s l‖ ≤ 1 := fun l => by unfold s;split <;> simp
    have ht := separable_sub (ih hu hv) ((sep_eq hu hv).prod_rank hr hs)
    have he : geWeight a b = fun k l =>
        geWeight u v k l - equalWeight u v k l * (r k * s l) := by
      funext k l
      unfold geWeight equalWeight r s u v
      split_ifs <;> first | omega | norm_num
    rw [he,Nat.cast_succ]
    exact ht

end K3
end

/-! Upper bounds o(N) along the even numbers. All applications to
integrals use nonnegative quantities, including the modulus of a
complex integral after cancellation. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped ComplexConjugate
namespace K3

def Sublinear (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven fun N => a N ≤ ε * N

def LinearBound (a : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ EventuallyEven fun N => a N ≤ C * N

theorem ev_forall {ι : Type*} [Fintype ι] {p : ι → ℕ → Prop}
    (h : ∀ i, EventuallyEven (p i)) : EventuallyEven fun n => ∀ i, p i n := by
  have hh := ev_finset univ (p:=p) fun i _ => h i
  exact ev_mono hh fun _ hn i => hn i (mem_univ _)

theorem ev_all {p : ℕ → Prop} (h : ∀ n, p n) : EventuallyEven p :=
  Eventually.of_forall fun n _ => h n

theorem Sublinear.mono {a b : ℕ → ℝ} (h : Sublinear b)
    (hle : EventuallyEven fun n => a n ≤ b n) : Sublinear a :=
  fun ε hε => ev_mono (ev_and hle (h ε hε)) fun _ hv => hv.1.trans hv.2

theorem Sublinear.of_le {a b : ℕ → ℝ} (h : Sublinear b)
    (hle : ∀ n, a n ≤ b n) : Sublinear a :=
  h.mono (ev_all hle)

theorem Sublinear.add {a b : ℕ → ℝ} (ha : Sublinear a) (hb : Sublinear b) :
    Sublinear (fun n => a n + b n) := by
  intro ε hε
  have hu : 0 < ε/2 := by positivity
  refine ev_mono (ev_and (ha _ hu) (hb _ hu)) ?_
  intro n hn
  linarith only [hn.1,hn.2]

theorem Sublinear.zero : Sublinear (fun _ => 0) :=
  fun _ hε => ev_all fun _ => mul_nonneg hε.le (Nat.cast_nonneg _)

theorem Sublinear.mul {a : ℕ → ℝ} (ha : Sublinear a) (c : ℝ) (hc : 0 ≤ c) :
    Sublinear (fun n => c * a n) := by
  rcases hc.eq_or_lt with h|h
  · subst c; simpa only [zero_mul] using Sublinear.zero
  intro ε hε
  refine ev_mono (ha (ε/c) (div_pos hε h)) ?_
  intro n hn
  exact (mul_le_mul_of_nonneg_left hn hc).trans_eq (by rw [← mul_assoc,mul_div_cancel₀ _ h.ne'])

theorem Sublinear.sum {ι : Type*} {a : ι → ℕ → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Sublinear (a i)) : Sublinear (fun n => ∑ i ∈ s, a i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sublinear.zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Sublinear.bounded {a : ℕ → ℝ} (ha : Sublinear a) : LinearBound a :=
  ⟨1,one_pos,ha 1 one_pos⟩

theorem LinearBound.mono {a b : ℕ → ℝ} (h : LinearBound b)
    (hle : EventuallyEven fun n => a n ≤ b n) : LinearBound a := by
  obtain ⟨C,hC,hb⟩ := h
  exact ⟨C,hC,ev_mono (ev_and hle hb) fun _ hv => hv.1.trans hv.2⟩

theorem LinearBound.add {a b : ℕ → ℝ} (ha : LinearBound a) (hb : LinearBound b) :
    LinearBound (fun n => a n + b n) := by
  obtain ⟨A,hA,ha⟩ := ha
  obtain ⟨B,hB,hb⟩ := hb
  exact ⟨A+B,add_pos hA hB,ev_mono (ev_and ha hb) fun _ h =>
    (add_le_add h.1 h.2).trans_eq (add_mul _ _ _).symm⟩

theorem LinearBound.mul {a : ℕ → ℝ} (h : LinearBound a) (c : ℝ) (hc : 0 < c) :
    LinearBound (fun n => c * a n) := by
  obtain ⟨C,hC,hb⟩ := h
  exact ⟨c*C,mul_pos hc hC,ev_mono hb fun _ hv =>
    (mul_le_mul_of_nonneg_left hv hc.le).trans_eq (mul_assoc _ _ _).symm⟩

theorem Sublinear.product {a b c : ℕ → ℝ} (ha : Sublinear a) (hb : LinearBound b)
    (hn : ∀ n, 0 ≤ b n) (h : EventuallyEven fun n => c n ^2 ≤ a n * b n) : Sublinear c := by
  obtain ⟨C,hC,hb⟩ := hb
  intro ε hε
  have hu : 0 < ε^2/C := by positivity
  refine ev_mono (ev_and h (ev_and (ha _ hu) hb)) ?_
  intro n hh
  apply le_of_sq_le_sq _ (by positivity)
  have hg := mul_le_mul hh.2.1 hh.2.2 (hn n) (by positivity)
  refine hh.1.trans (hg.trans_eq ?_)
  field_simp

theorem sum_sq_norm {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ j ∈ s, f j‖^2 ≤ (s.card:ℝ) * ∑ j ∈ s, ‖f j‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖f i‖)

theorem sub_sq_norm (a b : ℂ) : ‖a-b‖^2 ≤ 2*(‖a‖^2 + ‖b‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2).trans
  nlinarith only [sq_nonneg (‖a‖-‖b‖)]

theorem onSet_sum {ι : Type*} (s : Finset ι) (V : Set Torus) {f : ι → Torus → ℂ}
    (h : ∀ i ∈ s, OnCircle (f i)) :
    onSet V (fun x => ∑ i ∈ s, f i x) ≤ (s.card:ℝ) * ∑ i ∈ s, onSet V (f i) := by
  have hsum := memLp_finsetSum s h
  have hs (i) (hi : i ∈ s) := (int_sq (h i hi)).integrableOn (s:=V)
  have hi := integrable_finsetSum s (μ:=haar.restrict V) (fun i hi => hs i hi)
  unfold onSet
  rw [← integral_finsetSum s (f:=fun i x => ‖f i x‖ ^2)
    (fun i h' => (int_sq (h i h')).integrableOn),← integral_const_mul]
  exact integral_mono (int_sq hsum).integrableOn (hi.const_mul _)
    fun x => sum_sq_norm s (fun i => f i x)

theorem onSet_sub (V : Set Torus) {f g : Torus → ℂ} (hf : OnCircle f) (hg : OnCircle g) :
    onSet V (f-g) ≤ 2 * (onSet V f + onSet V g) := by
  have ha := (int_sq hf).integrableOn (s:=V)
  have hb := (int_sq hg).integrableOn (s:=V)
  unfold onSet
  rw [← integral_add ha hb,← integral_const_mul]
  exact integral_mono (int_sq (hf.sub hg)).integrableOn ((ha.add hb).const_mul _)
    fun x => sub_sq_norm (f x) (g x)

theorem Sublinear.onSet_sum {ι : Type*} (s : Finset ι) (V : ℕ → Set Torus)
    {f : ι → ℕ → Torus → ℂ} (hf : ∀ i ∈ s, ∀ N, OnCircle (f i N))
    (h : ∀ i ∈ s, Sublinear fun N => onSet (V N) (f i N)) :
    Sublinear fun N => onSet (V N) (fun x => ∑ i ∈ s, f i N x) := by
  apply ((Sublinear.sum (a:=fun i N => onSet (V N) (f i N)) s h).mul
    s.card (Nat.cast_nonneg _)).of_le
  exact fun N => K3.onSet_sum s _ (fun i hi => hf i hi N)

theorem Sublinear.onSet_sub {V : ℕ → Set Torus} {f g : ℕ → Torus → ℂ}
    (hf : ∀ N, OnCircle (f N)) (hg : ∀ N, OnCircle (g N))
    (h1 : Sublinear fun N => onSet (V N) (f N))
    (h2 : Sublinear fun N => onSet (V N) (g N)) :
    Sublinear fun N => onSet (V N) (f N-g N) :=
  ((h1.add h2).mul 2 (by norm_num)).of_le fun n => K3.onSet_sub _ (hf n) (hg n)

end K3
end

/-! L² estimates on a measurable set and testing against a function
supported there. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped ComplexConjugate ENNReal
namespace K3

theorem onSet_mono {U V : Set Torus} {f : Torus → ℂ} (hf : OnCircle f)
    (h : U ⊆ V) : onSet U f ≤ onSet V f :=
  integral_mono_measure (Measure.restrict_mono h le_rfl)
    (Eventually.of_forall fun _ => sq_nonneg _) (int_sq hf).integrableOn

theorem onSet_compare {V : Set Torus} {f g : Torus → ℂ}
    (hV : MeasurableSet V) (hf : OnCircle f) (hg : OnCircle g)
    (h : ∀ x ∈ V, ‖f x‖ ≤ ‖g x‖) : onSet V f ≤ onSet V g :=
  setIntegral_mono_on (int_sq hf).integrableOn (int_sq hg).integrableOn hV fun x hx =>
    pow_le_pow_left₀ (norm_nonneg _) (h x hx) 2

theorem onSet_congr {V : Set Torus} {f g : Torus → ℂ}
    (hV : MeasurableSet V) (h : ∀ x ∈ V, f x = g x) : onSet V f = onSet V g :=
  setIntegral_congr_fun hV fun x hx => by rw [h x hx]

theorem onSet_split {U : Set Torus} (V : Set Torus) {f : Torus → ℂ}
    (hU : MeasurableSet U) (hf : OnCircle f) :
    onSet V f = onSet (V ∩ U) f + onSet (V \ U) f := by
  have h := integral_add_compl (μ:=haar.restrict V) hU (int_sq hf).integrableOn
  rw [Measure.restrict_restrict hU, Measure.restrict_restrict hU.compl,
    Set.inter_comm U V, Set.inter_comm Uᶜ V] at h
  exact h.symm

theorem onSet_cauchy {a b : Torus → ℂ} (V : Set Torus) (ha : OnCircle a) (hb : OnCircle b) :
    ‖∫ x in V, a x * conj (b x) ∂haar‖^2 ≤ onSet V a * onSet V b := by
  have ha' : MemLp (fun x => ‖a x‖) (ENNReal.ofReal 2) (haar.restrict V) := by
    simpa only [ENNReal.ofReal_ofNat] using (ha.restrict V).norm
  have hb' : MemLp (fun x => ‖b x‖) (ENNReal.ofReal 2) (haar.restrict V) := by
    simpa only [ENNReal.ofReal_ofNat] using (hb.restrict V).norm
  have hu := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => norm_nonneg (a x))
    (Eventually.of_forall fun x => norm_nonneg (b x)) ha' hb'
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hu
  have h0 := norm_integral_le_integral_norm (μ:=haar.restrict V)
    (fun x => a x * conj (b x))
  simp only [norm_mul,Complex.norm_conj] at h0
  have hk := pow_le_pow_left₀ (norm_nonneg _) (h0.trans hu) 2
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hk
  exact hk

theorem test_cauchy {a b : Torus → ℂ} {V : Set Torus} (ha : OnCircle a) (hb : OnCircle b)
    (hz : ∀ x ∉ V, b x = 0) :
    ‖testIntegral a b‖^2 ≤ onSet V a * whole b := by
  have hu := onSet_cauchy V ha hb
  rw [whole_onSet hz,setIntegral_eq_integral_of_forall_compl_eq_zero
    (f:=fun x => a x * conj (b x)) (fun x hx => by simp [hz x hx])] at hu
  exact hu

theorem test_small {a b : ℕ → Torus → ℂ} {V : ℕ → Set Torus}
    (ha : ∀ N, OnCircle (a N)) (hb : ∀ N, OnCircle (b N))
    (hz : ∀ N x, x ∉ V N → b N x = 0)
    (hu : Sublinear fun N => onSet (V N) (a N))
    (hv : LinearBound fun N => whole (b N)) :
    Sublinear fun N => ‖testIntegral (a N) (b N)‖ :=
  hu.product hv (fun _ => whole_nonneg _) (ev_all fun N => test_cauchy (ha N) (hb N) (hz N))

theorem const_onSet (V : Set Torus) (c : ℂ) (a : Torus → ℂ) :
    onSet V (fun x => c * a x) = ‖c‖ ^2 * onSet V a := by
  simp only [onSet, norm_mul, mul_pow,integral_const_mul]

theorem test_const (c : ℂ) (a b : Torus → ℂ) :
    testIntegral (fun x => c * a x) b = c * testIntegral a b := by
  simp only [testIntegral,mul_assoc,integral_const_mul]

theorem test_sum {ι : Type*} (s : Finset ι) {a : ι → Torus → ℂ} {b : Torus → ℂ}
    (ha : ∀ i ∈ s, OnCircle (a i)) (hb : OnCircle b) :
    testIntegral (fun x => ∑ i ∈ s, a i x) b =
      ∑ i ∈ s, testIntegral (a i) b := by
  simp only [testIntegral,sum_mul]
  exact integral_finsetSum s (fun i hi => test_int (ha i hi) hb)

theorem test_sum_small {ι : Type*} (s : Finset ι) {a : ι → ℕ → Torus → ℂ}
    {b : ℕ → Torus → ℂ} (ha : ∀ i ∈ s, ∀ N, OnCircle (a i N))
    (hb : ∀ N, OnCircle (b N))
    (h : ∀ i ∈ s, Sublinear fun N => ‖testIntegral (a i N) (b N)‖) :
    Sublinear fun N => ‖testIntegral (fun x => ∑ i ∈ s, a i N x) (b N)‖ := by
  apply (Sublinear.sum (a:=fun i N => ‖testIntegral (a i N) (b N)‖) s h).of_le
  intro N
  rw [test_sum s (fun j hj => ha j hj N) (hb N)]
  exact norm_sum_le _ _

theorem test_const_small (c : ℂ) {a b : ℕ → Torus → ℂ}
    (h : Sublinear fun N => ‖testIntegral (a N) (b N)‖) :
    Sublinear fun N => ‖testIntegral (fun x => c * a N x) (b N)‖ := by
  simp only [test_const, norm_mul]
  exact h.mul _ (norm_nonneg _)

theorem mul_wave_L2 {a : Torus → ℂ} (ha : OnCircle a) (N : ℕ) (v : Torus) :
    OnCircle fun x => z N (length N) (x+v) * a x := by
  have hc : Continuous fun x => z N (length N) (x+v) :=
    (continuous_poly _ _).comp (continuous_id.add continuous_const)
  refine ha.mono (hc.aestronglyMeasurable.mul ha.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_z_le _ _ _)

theorem onSet_mul_wave_le (V : Set Torus) {a : Torus → ℂ} (ha : OnCircle a)
    (N : ℕ) (v : Torus) :
    onSet V (fun x => z N (length N) (x+v) * a x) ≤ onSet V a := by
  refine integral_mono (int_sq (mul_wave_L2 ha N v)).integrableOn (int_sq ha).integrableOn ?_
  intro x
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_z_le _ _ _)

theorem whole_shift (f : Torus → ℂ) (v : Torus) :
    whole (fun x => f (x+v)) = whole f :=
  integral_add_right_eq_self (fun x => ‖f x‖^2) v

end K3
end

/-! The rational approximation parameter B of §4, considered on the unit
circle. The minimum can be taken over a finite set without changing it. -/
noncomputable section
open MeasureTheory Finset
namespace K3

def price (N d : ℕ) (x : Torus) : ℝ := d + (N:ℝ)*‖d • x‖

theorem candidates (N : ℕ) : (Icc 1 (N+1)).Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩

def arcB (N : ℕ) (x : Torus) :=
  (Icc 1 (N+1)).inf' (candidates N) (fun d => price N d x)

theorem continuous_B (N : ℕ) : Continuous (arcB N) := by
  refine Continuous.finset_inf'_apply (f:=price N) (candidates N) ?_
  intro d _
  exact continuous_const.add (continuous_const.mul (continuous_nsmul d).norm)

theorem B_attained (N : ℕ) (x : Torus) :
    ∃ d : ℕ, 1 ≤ d ∧ arcB N x = price N d x := by
  obtain ⟨d,hd,h⟩ := Finset.exists_mem_eq_inf' (candidates N) (fun d => price N d x)
  exact ⟨d,(mem_Icc.mp hd).1,h⟩

theorem B_lower (N : ℕ) (x : Torus) : 1 ≤ arcB N x := by
  obtain ⟨d,hd,he⟩ := B_attained N x
  rw [he,price]
  exact le_add_of_le_of_nonneg (by exact_mod_cast hd) (by positivity)

theorem B_pos (N : ℕ) (x : Torus) : 0 < arcB N x := zero_lt_one.trans_le (B_lower N x)

theorem B_le (N d : ℕ) (hd : 1 ≤ d) (x : Torus) :
    arcB N x ≤ (d:ℝ) + N*‖d • x‖ := by
  by_cases hm : d ≤ N+1
  · exact Finset.inf'_le (s:=Icc 1 (N+1)) (fun k => price N k x) (mem_Icc.mpr ⟨hd,hm⟩)
  have hx : ‖x‖ ≤ (1:ℝ)/2 := by
    simpa only [abs_one] using (AddCircle.norm_le_half_period (x:=x) 1 one_ne_zero)
  have h1 : arcB N x ≤ price N 1 x :=
    Finset.inf'_le (s:=Icc 1 (N+1)) (fun k => price N k x) (mem_Icc.mpr ⟨le_rfl,by omega⟩)
  have hh : (N:ℝ)+1 ≤ d := by exact_mod_cast (le_of_not_ge hm)
  rw [price,Nat.cast_one,one_smul] at h1
  have hp := mul_le_mul_of_nonneg_left (hx.trans (show (1:ℝ)/2 ≤ 1 by norm_num))
    (Nat.cast_nonneg (α:=ℝ) N)
  exact (show arcB N x ≤ d by linarith only [hh,h1,hp]).trans (le_add_of_nonneg_right
    (by positivity))

theorem B_translate {q : ℕ} [NeZero q] (N : ℕ) (v : Torus) (hv : q • v = 0) (x : Torus) :
    arcB N (x+v) ≤ (q:ℝ) * arcB N x := by
  obtain ⟨d,hd,he⟩ := B_attained N x
  have hp : 0 < d*q := Nat.mul_pos hd (NeZero.pos q)
  have h := B_le N (d*q) hp (x+v)
  rw [Nat.cast_mul,smul_add,mul_smul d q v,hv,smul_zero,add_zero,
    Nat.mul_comm d q,mul_smul] at h
  have hu : ‖q • d • x‖ ≤ (q:ℝ) * ‖d • x‖ := norm_nsmul_le
  rw [he,price]
  linarith only [h,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) N)]

theorem B_shift {q : ℕ} [NeZero q] (N : ℕ) (j : ZMod q) (x : Torus) :
    arcB N x / q ≤ arcB N (x+shift j) ∧ arcB N (x+shift j) ≤ (q:ℝ) * arcB N x := by
  refine ⟨?_,B_translate N _ (shift_q j) x⟩
  have h := B_translate (q:=q) N (-shift j) (by rw [smul_neg,shift_q,neg_zero]) (x+shift j)
  rw [add_neg_cancel_right] at h
  rw [div_le_iff₀ (by exact_mod_cast NeZero.pos q : (0:ℝ)<q),mul_comm]
  exact h

def smallArc (N : ℕ) := {x | arcB N x ≤ (N:ℝ)^((1:ℝ)/100)}
def largeArc (N i : ℕ) := layerSet N i \ smallArc N
def envelope (N : ℕ) (e : ℝ) (x : Torus) := (N:ℝ)^(1+e) / arcB N x

theorem small_meas (N : ℕ) : MeasurableSet (smallArc N) :=
  measurableSet_le (continuous_B _).measurable measurable_const

theorem large_meas (N i : ℕ) : MeasurableSet (largeArc N i) :=
  (layerSet_meas N i).diff (small_meas N)

theorem continuous_envelope (N : ℕ) (e : ℝ) : Continuous (envelope N e) :=
  continuous_const.div (continuous_B N) fun x => (B_pos N x).ne'

theorem envelope_nonneg (N : ℕ) (e : ℝ) (x : Torus) : 0 ≤ envelope N e x :=
  div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (B_pos N x).le

theorem layer_z {N i : ℕ} {x : Torus} (hx : x ∈ layerSet N i) :
    (0.24:ℝ) < ‖z N (length N) x‖ := by
  have ht : radius i < ‖z N (length N) x - (0.024:ℂ)‖ := hx
  have hu := radius_mono (Nat.zero_le i)
  rw [radius_start] at hu
  have h0 : ‖(0.024:ℂ)‖ = (0.024:ℝ) := by
    rw [show (0.024:ℂ) = ((0.024:ℝ):ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  linarith only [ht,hu,h0,norm_sub_le (z N (length N) x) (0.024:ℂ)]

end K3
end

/-! §4. The imported proof of the progression estimate is applied with
the *same* N, d, H as in (4.2). Below the real-interval statement is
transported to the unit circle, the sign is switched, and the j=0
term of the geometric progression is shifted to j=1. -/
noncomputable section
open Finset MeasureTheory
open LinnikK3Outside.SteppedVariance
namespace K3

def S (N : ℕ) (x : Torus) : ℂ :=
  ∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * wave n x

def uniformSum (N d : ℕ) (x : Torus) : ℂ :=
  ∑ n ∈ Icc 1 N, (LinnikK3Outside.SteppedVariance.model d n : ℂ) * wave n x

def block (d H : ℕ) (x : Torus) : ℂ := ∑ j ∈ Icc 1 H, wave ((j:ℤ)*d) x

def block0 (d H : ℕ) (x : Torus) : ℂ := ∑ j ∈ range H, wave ((j:ℤ)*d) x

def logScale4 (N : ℕ) : ℝ := 1 + Real.log (2*(N:ℝ)^2)

/-- The exact version of (4.2), with one possible exponent on the logarithm. -/
def StepBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N d H : ℕ, 0 < d → 0 < H → d * H ≤ N →
    (∫ x, ‖S N x - uniformSum N d x‖^2 * ‖block d H x‖^2 ∂haar)
      ≤ C * (N:ℝ) * H * logScale4 N ^5

def ProgressionError : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
    |(∑ k ∈ (range (X+1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k)
      - (X:ℝ)/(q.totient:ℝ)| ≤ C * Real.sqrt X * (Real.log (2*(q:ℝ)*X))^2

def CharacterError : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ),
    2 ≤ X → ‖GoldbachProgression.twistedVonMangoldt χ X -
      GoldbachProgression.principalMainTerm χ X‖ ≤
      C * Real.sqrt X * (Real.log (2*(q:ℝ)*X))^2

theorem circle_integral_real (f : Torus → ℝ) :
    (∫ x, f x ∂haar) = ∫ t in (0:ℝ)..1, f t := by
  rw [AddCircle.integral_haarAddCircle]
  have h := AddCircle.intervalIntegral_preimage (1:ℝ) 0 f
  simpa only [zero_add,inv_one,one_smul] using h.symm

theorem wave_as_phase (n : ℤ) (t : ℝ) :
    wave n (t:Torus) = phase ((n:ℝ) * t) := by
  rw [wave, fourier_coe_apply,phase]
  push_cast
  congr 1
  ring

theorem step_on_real (N d : ℕ) (t : ℝ) :
    S N (t:Torus) - uniformSum N d (t:Torus) = E N d t := by
  rw [S,uniformSum, ← sum_sub_distrib,E,sharpSum]
  apply sum_congr rfl
  intro n _
  rw [wave_as_phase,errorCoeff,Complex.ofReal_sub,sub_mul,Int.cast_natCast]

theorem S_on_real (N : ℕ) (t : ℝ) : S N (t:Torus) = SΛ N t := by
  unfold S SΛ sharpSum
  simp only [wave_as_phase,Int.cast_natCast]

theorem block_shift (d H : ℕ) (x : Torus) : block d H x = wave d x * block0 d H x := by
  have h : Icc 1 H = Ico 1 (H+1) := by ext i; simp
  rw [block, h, sum_Ico_eq_sum_range, Nat.add_sub_cancel, block0, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show ((↑(1+i):ℤ)*d) = (d:ℤ) + (i:ℤ)*d by push_cast; ring]
  exact fourier_add

theorem block_real (d H : ℕ) (t : ℝ) : block0 d H (t:Torus) = B H ((d:ℝ)*t) := by
  rw [block0,B_eq_sum]
  apply sum_congr rfl
  intro i _
  rw [wave_as_phase,Int.cast_mul,Int.cast_natCast,Int.cast_natCast, mul_assoc]

theorem block_real_norm (d H : ℕ) (t : ℝ) :
    ‖block d H (t:Torus)‖ = ‖B H (-(d:ℝ)*t)‖ := by
  rw [block_shift,norm_mul,wave_norm,one_mul,block_real, neg_mul, norm_B_neg]

theorem step_of_grh (hGRH : Goldbach.GRH) : StepBound := by
  obtain ⟨C,hC,hv⟩ := stepped_variance hGRH
  refine ⟨C,hC,fun N d H hd hh hN => ?_⟩
  rw [circle_integral_real]
  have hv' := hv N d H hd hh hN
  simp only [step_on_real,block_real_norm,norm_mul,mul_pow, logScale4, logScale] at *
  exact hv'

theorem progression_of_grh (hGRH : Goldbach.GRH) : ProgressionError :=
  Conjectures.Goldbach.GrhProgressionError hGRH

theorem character_of_grh (hGRH : Goldbach.GRH) : CharacterError :=
  twistedPrefix hGRH

end K3
end

/-! The actual trimmed test function in §6. It is measurable and has
finite L² norm for each N. The shift parameter is a point of the circle. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped ComplexConjugate
namespace K3

def move (v : Torus) (f : Torus → ℂ) (x : Torus) := f (x+v)

def zTimes (N : ℕ) (v : Torus) (f : Torus → ℂ) (x : Torus) :=
  z N (length N) (x+v) * f x

def combinationPoly (N q : ℕ) [NeZero q] (a : Torus → Torus → ℂ) (x : Torus) :=
  ∑ j : ZMod q, wFourier q j * zTimes N (shift j) (a (shift j)) x

def omegaSet (N i : ℕ) (e : ℝ) (v : Torus) :=
  largeArc N i ∩ {x | 2*envelope N e (x+v) < ‖S N (x+v)‖}

def picked (N i : ℕ) (e : ℝ) (v : Torus) : Torus → ℂ :=
  (omegaSet N i e v).indicator (move v (S N))

def trimmed (N q i : ℕ) [NeZero q] (e : ℝ) :=
  combinationPoly N q (picked N i e)

def arcRemainder (N q i : ℕ) (e : ℝ) (v : Torus) :=
  move v (poly N (P N)) - move v (poly N (model N q)) - picked N i e v

def missingPart (N i : ℕ) (e : ℝ) (v : Torus) := move v (S N) - picked N i e v

theorem continuous_S (N : ℕ) : Continuous (S N) := by
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_wave _)

theorem continuous_uniformSum (N d : ℕ) : Continuous (uniformSum N d) := by
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_wave _)

theorem continuous_move (v : Torus) {f : Torus → ℂ} (hf : Continuous f) :
    Continuous (move v f) := hf.comp (continuous_id.add continuous_const)

theorem move_L2 (v : Torus) {f : Torus → ℂ} (hf : OnCircle f) :
    OnCircle (move v f) := hf.comp_measurePreserving (measurePreserving_add_right haar v)

theorem omega_meas (N i : ℕ) (e : ℝ) (v : Torus) : MeasurableSet (omegaSet N i e v) := by
  refine (large_meas N i).inter ?_
  have hn : Continuous (fun x : Torus => 2*envelope N e (x+v)) := continuous_const.mul
    ((continuous_envelope N e).comp (continuous_id.add continuous_const))
  exact measurableSet_lt hn.measurable (continuous_move v (continuous_S N)).norm.measurable

theorem picked_L2 (N i : ℕ) (e : ℝ) (v : Torus) : OnCircle (picked N i e v) :=
  (continuous_L2 (continuous_move v (continuous_S N))).indicator
    (omega_meas N i e v).nullMeasurableSet

theorem missing_L2 (N i : ℕ) (e : ℝ) (v : Torus) : OnCircle (missingPart N i e v) :=
  (continuous_L2 (continuous_move v (continuous_S N))).sub (picked_L2 _ _ _ _)

theorem arcRemainder_L2 (N q i : ℕ) (e : ℝ) (v : Torus) :
    OnCircle (arcRemainder N q i e v) :=
  ((continuous_L2 (continuous_move v (continuous_poly _ _))).sub
    (continuous_L2 (continuous_move v (continuous_poly _ _)))).sub (picked_L2 _ _ _ _)

theorem combination_L2 {N q : ℕ} [NeZero q] {a : Torus → Torus → ℂ}
    (h : ∀ j : ZMod q, OnCircle (a (shift j))) : OnCircle (combinationPoly N q a) :=
  memLp_finsetSum univ (fun j _ => (mul_wave_L2 (h j) N (shift j)).const_mul (wFourier q j))

theorem trimmed_L2 (N q i : ℕ) [NeZero q] (e : ℝ) : OnCircle (trimmed N q i e) :=
  combination_L2 fun _ => picked_L2 _ _ _ _

theorem picked_out (N i : ℕ) (e : ℝ) (v : Torus) (x : Torus) (hx : x ∉ largeArc N i) :
    picked N i e v x = 0 :=
  Set.indicator_of_notMem (fun h : x ∈ omegaSet N i e v => hx h.1) _

theorem trimmed_out (N q i : ℕ) [NeZero q] (e : ℝ) (x : Torus) (hx : x ∉ largeArc N i) :
    trimmed N q i e x = 0 := by
  simp only [trimmed,combinationPoly,zTimes, picked_out _ _ _ _ _ hx,mul_zero,sum_const_zero]

theorem trimmed_support (N q i : ℕ) [NeZero q] (e : ℝ) (x : Torus) (hx : x ∉ layerSet N i) :
    trimmed N q i e x = 0 :=
  trimmed_out N q i e x fun h => hx h.1

theorem trim_miss (N i : ℕ) (e : ℝ) (v : Torus) {x : Torus} (hx : x ∈ largeArc N i) :
    ‖missingPart N i e v x‖ ≤ 2 * envelope N e (x+v) := by
  by_cases ho : x ∈ omegaSet N i e v
  · rw [missingPart,Pi.sub_apply,picked,Set.indicator_of_mem ho,sub_self,norm_zero]
    exact mul_nonneg (by norm_num) (envelope_nonneg _ _ _)
  · rw [missingPart,Pi.sub_apply,picked,Set.indicator_of_notMem ho,sub_zero]
    exact le_of_not_gt fun h => ho ⟨hx,h⟩

theorem trim_dominate (N d i : ℕ) (e : ℝ) (v : Torus) {x : Torus}
    (hu : ‖uniformSum N d (x+v)‖ ≤ envelope N e (x+v)) :
    ‖picked N i e v x‖ ≤ 2*‖S N (x+v)-uniformSum N d (x+v)‖ := by
  by_cases ho : x ∈ omegaSet N i e v
  · rw [picked,Set.indicator_of_mem ho,move]
    have he : 2*envelope N e (x+v) < ‖S N (x+v)‖ := ho.2
    linarith only [hu,he,norm_sub_norm_le (S N (x+v)) (uniformSum N d (x+v))]
  · rw [picked,Set.indicator_of_notMem ho,norm_zero];positivity

theorem shifted_rep {N q : ℕ} [NeZero q] {a : ℕ → ℝ} (h : Supported N a) :
    shiftedPoly N q a = combinationPoly N q (fun v => move v (poly N a)) :=
  funext fun x => shiftedPoly_expansion h x

theorem trim_difference (N q i : ℕ) [NeZero q] (e : ℝ) :
    fourierError N q - trimmed N q i e = combinationPoly N q (arcRemainder N q i e) := by
  rw [error_sub,shifted_rep (prime_supported _), shifted_rep (model_supported _ _)]
  funext x
  simp only [trimmed, combinationPoly, zTimes, arcRemainder,Pi.sub_apply,
    mul_sub,sum_sub_distrib]

theorem combination_small {q : ℕ} [NeZero q] (V : ℕ → Set Torus)
    {a : ℕ → Torus → Torus → ℂ}
    (h : ∀ N, ∀ j : ZMod q, OnCircle (a N (shift j)))
    (hs : ∀ j : ZMod q, Sublinear fun N => onSet (V N) (a N (shift j))) :
    Sublinear fun N => onSet (V N) (combinationPoly N q (a N)) := by
  refine Sublinear.onSet_sum (f:=fun j N x =>
    wFourier q j * zTimes N (shift j) (a N (shift j)) x) univ V
    (fun j _ N => (mul_wave_L2 (h N j) _ _).const_mul _) ?_
  intro j _
  have hu := ((hs j).of_le (a:=fun N => onSet (V N) (zTimes N (shift j) (a N (shift j))))
    fun N => onSet_mul_wave_le _ (h N j) _ _).mul (‖wFourier q j‖^2) (sq_nonneg _)
  simp only [const_onSet]
  exact hu

end K3
end

/-! §§4 and 6. The approximation by the trimmed sum uses only the
low-denominator approximation and the large-denominator square estimates.
No pointwise bound for W is used in the bilinear range. -/
noncomputable section
open MeasureTheory Filter Finset
namespace K3

def PrimeClose : Prop :=
  Sublinear fun N => whole (poly N (P N) - S N)

def LowApprox (q : ℕ) [NeZero q] : Prop :=
  ∀ j : ZMod q, Sublinear fun N =>
    onSet (smallArc N) (move (shift j) (S N) - move (shift j) (poly N (model N q)))

def HighApprox (q i : ℕ) [NeZero q] : Prop :=
  ∀ j : ZMod q, Sublinear fun N =>
    onSet (largeArc N i) (move (shift j) (poly N (model N q)))

def Tube (q i : ℕ) [NeZero q] (e : ℝ) : Prop :=
  ∀ j : ZMod q, Sublinear fun N =>
    ∫ x in largeArc N i, (envelope N e (x+shift j))^2 ∂haar

def TestedW (q i : ℕ) [NeZero q] (e : ℝ) : Prop :=
  ∀ j : ZMod q, Sublinear fun N =>
    ‖testIntegral (zTimes N (shift j) (move (shift j) (poly N (W N i))))
      (trimmed N q i e)‖

theorem miss_bound (N i : ℕ) (e : ℝ) (v : Torus) :
    onSet (largeArc N i) (missingPart N i e v) ≤
    4*(∫ x in largeArc N i, (envelope N e (x+v))^2 ∂haar) := by
  have he : Continuous fun x : Torus => envelope N e (x+v)^2 :=
    ((continuous_envelope N e).comp (continuous_id.add continuous_const)).pow 2
  rw [← integral_const_mul]
  refine setIntegral_mono_on (int_sq (missing_L2 _ _ _ _)).integrableOn
    ((circle_int he).const_mul 4).integrableOn (large_meas _ _) ?_
  intro x hx
  exact (pow_le_pow_left₀ (norm_nonneg _) (trim_miss N i e v hx) 2).trans_eq (by ring)

theorem onSet_swap (V : Set Torus) (a b : Torus → ℂ) :
    onSet V (a-b) = onSet V (b-a) := by
  simp only [onSet, Pi.sub_apply,norm_sub_rev (a _) (b _)]

theorem small_component {q : ℕ} [NeZero q] (i : ℕ) (e : ℝ)
    (hl : LowApprox q) (j : ZMod q) :
    Sublinear fun N => onSet (layerSet N i ∩ smallArc N)
      (move (shift j) (poly N (model N q)) - missingPart N i e (shift j)) := by
  apply (hl j).of_le
  intro N
  have h1 : OnCircle (move (shift j) (S N)) :=
    move_L2 _ (continuous_L2 (continuous_S _))
  have h2 : OnCircle (move (shift j) (poly N (model N q))) :=
    move_L2 _ (continuous_L2 (continuous_poly _ _))
  rw [onSet_swap]
  refine le_trans ?_ (onSet_mono (U:=layerSet N i ∩ smallArc N) (h1.sub h2) Set.inter_subset_right)
  apply le_of_eq
  refine onSet_congr ((layerSet_meas N i).inter (small_meas N)) ?_
  intro x hx
  have hx' : x ∉ largeArc N i := fun h => h.2 hx.2
  rw [Pi.sub_apply,Pi.sub_apply,missingPart,Pi.sub_apply,picked_out _ _ _ _ _ hx',sub_zero]

theorem high_component {q i : ℕ} [NeZero q] {e : ℝ}
    (hh : HighApprox q i) (hu : Tube q i e) (j : ZMod q) :
    Sublinear fun N => onSet (largeArc N i)
      (move (shift j) (poly N (model N q)) - missingPart N i e (shift j)) := by
  exact Sublinear.onSet_sub (V:=fun N => largeArc N i)
    (f:=fun N => move (shift j) (poly N (model N q)))
    (g:=fun N => missingPart N i e (shift j))
    (fun _ => move_L2 _ (continuous_L2 (continuous_poly _ _)))
    (fun _ => missing_L2 _ _ _ _) (hh j)
    (((hu j).mul 4 (by norm_num)).of_le fun N => miss_bound N i e (shift j))

theorem approximation_component {q i : ℕ} [NeZero q] {e : ℝ}
    (hp : PrimeClose) (hl : LowApprox q) (hh : HighApprox q i) (hu : Tube q i e)
    (j : ZMod q) :
    Sublinear fun N => onSet (layerSet N i) (arcRemainder N q i e (shift j)) := by
  let a := fun N => move (shift j) (poly N (P N) - S N)
  let b := fun N => move (shift j) (poly N (model N q)) - missingPart N i e (shift j)
  have ha (N : ℕ) : OnCircle (a N) := move_L2 _
    (continuous_L2 ((continuous_poly _ _).sub (continuous_S _)))
  have hb (N : ℕ) : OnCircle (b N) := (move_L2 _ (continuous_L2 (continuous_poly _ _))).sub
    (missing_L2 _ _ _ _)
  have ha' : Sublinear fun N => onSet (layerSet N i) (a N) := by
    apply hp.of_le
    intro N
    exact (onSet_le (ha N)).trans_eq (whole_shift _ _)
  have hb' : Sublinear fun N => onSet (layerSet N i) (b N) := by
    apply ((small_component i e hl j).add (high_component hh hu j)).of_le
    exact fun N => (onSet_split (layerSet N i) (small_meas N) (hb N)).le
  have he (N : ℕ) : arcRemainder N q i e (shift j) = a N - b N := by
    funext x
    simp only [a,b,missingPart,arcRemainder,move,Pi.sub_apply]
    ring
  simp_rw [he]
  exact Sublinear.onSet_sub ha hb ha' hb'

theorem approximation {q i : ℕ} [NeZero q] {e : ℝ}
    (hp : PrimeClose) (hl : LowApprox q) (hh : HighApprox q i) (hu : Tube q i e) :
    Sublinear fun N => onSet (layerSet N i) (fourierError N q - trimmed N q i e) := by
  simp_rw [trim_difference]
  exact combination_small _ (fun _ _ => arcRemainder_L2 _ _ _ _ _)
    (approximation_component hp hl hh hu)

theorem full_linear {q : ℕ} [NeZero q] (hf : FullBound q) :
    LinearBound fun N => whole (fourierError N q) := by
  let B := 2.415*offDiag q+(1/4+0.001/2)*Real.log 2 * diagonal q + 1
  have h := hf 1 one_pos
  have hp : 0 < B := by
    have hu := offDiag_nonneg q
    have hv := diagonal_nonneg q
    have hw := Real.log_pos (show (1:ℝ)<2 by norm_num)
    unfold B
    positivity
  refine ⟨2*B,by positivity,?_⟩
  unfold EventuallyEven at *
  filter_upwards [h,eventually_gt_atTop 0] with N hN hn hev
  have h1 : totalEnergy N q ≤ B := hN hev
  unfold totalEnergy mass energy at h1
  rw [integral_div] at h1
  unfold whole
  exact ((div_le_iff₀ (by positivity)).mp h1).trans_eq (by ring)

theorem trim_linear {q i : ℕ} [NeZero q] {e : ℝ}
    (hf : FullBound q)
    (ha : Sublinear fun N => onSet (layerSet N i) (fourierError N q - trimmed N q i e)) :
    LinearBound fun N => whole (trimmed N q i e) := by
  apply (((full_linear hf).add ha.bounded).mul 2 (by norm_num)).mono
  refine ev_all (fun N => ?_)
  have hF : OnCircle (fourierError N q) := continuous_L2 (continuous_poly _ _)
  have hb := onSet_sub (layerSet N i) hF (hF.sub (trimmed_L2 N q i e))
  rw [sub_sub_cancel, whole_onSet (trimmed_support N q i e)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add (onSet_le hF) le_rfl) (by norm_num))

end K3


namespace K3

theorem tested_weighted {q i : ℕ} [NeZero q] {e : ℝ} (ht : TestedW q i e) :
    Sublinear fun N => ‖testIntegral (shiftedPoly N q (W N i)) (trimmed N q i e)‖ := by
  simp_rw [shifted_rep (W_supported _ _)]
  let a := fun (j : ZMod q) N x => wFourier q j *
    zTimes N (shift j) (move (shift j) (poly N (W N i))) x
  refine test_sum_small (a:=a) univ (fun j _ N => ?_) (fun _ => trimmed_L2 _ _ _ _) ?_
  · exact (mul_wave_L2 (move_L2 _ (continuous_L2 (continuous_poly _ _))) _ _).const_mul _
  · exact fun j _ => test_const_small (wFourier q j) (ht j)

theorem high_weighted {q i : ℕ} [NeZero q] (hh : HighApprox q i) :
    Sublinear fun N => onSet (largeArc N i) (shiftedPoly N q (model N q)) := by
  simp_rw [shifted_rep (model_supported _ _)]
  exact combination_small _ (fun _ _ => move_L2 _ (continuous_L2 (continuous_poly _ _))) hh

theorem tested_discrepancy {q i : ℕ} [NeZero q] {e : ℝ}
    (hh : HighApprox q i) (ht : TestedW q i e)
    (hb : LinearBound fun N => whole (trimmed N q i e)) :
    Sublinear fun N => ‖testIntegral (discrepancy N q i) (trimmed N q i e)‖ := by
  have hu := test_small (a:=fun N => shiftedPoly N q (model N q))
    (V:=fun N => largeArc N i) (fun _ => continuous_L2 (shiftedPoly_cont _ _ _))
    (fun _ => trimmed_L2 _ _ _ _) (fun _ => trimmed_out _ _ _ _)
    (high_weighted hh) hb
  apply ((tested_weighted ht).add hu).of_le
  intro N
  rw [discrepancy, test_sub (continuous_L2 (shiftedPoly_cont _ _ _))
    (continuous_L2 (shiftedPoly_cont _ _ _)) (trimmed_L2 N q i e)]
  exact norm_sub_le _ _

theorem has_tests {q i : ℕ} [NeZero q] {e : ℝ}
    (hf : FullBound q) (hp : PrimeClose) (hl : LowApprox q) (hh : HighApprox q i)
    (hu : Tube q i e) (ht : TestedW q i e) : HasTests q i := by
  have ha := approximation hp hl hh hu
  have hb := tested_discrepancy hh ht (trim_linear hf ha)
  intro ε hε
  exact ev_mono (ev_and (ha ε hε) (hb ε hε)) fun N h =>
    ⟨trimmed N q i e,trimmed_L2 _ _ _ _,trimmed_support _ _ _ _,h⟩

end K3
end
