import K3.LargeValues.Cover

/-! # Finite inequalities for the directional estimates -/

/-! Appendix D. Complex trigonometric polynomials and the finite
Fourier calculation for the doubling operator. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace K3.Mask

def synth (n : ℕ) (a : ℤ → ℂ) (x : Torus) :=
  ∑ k ∈ symBand n, a k*wave k x

theorem synth_cont (n : ℕ) (a : ℤ → ℂ) : Continuous (synth n a) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_wave _)

theorem synth_real {n : ℕ} {a : ℤ → ℂ} (h : ∀ j ∈ symBand n, a (-j)=conj (a j))
    (x : Torus) : (↑(synth n a x).re:ℂ) = synth n a x := by
  have he : conj (synth n a x) = synth n a x := by
    simp only [synth,map_sum,map_mul]
    refine sum_bij' (fun j _ => -j) (fun j _ => -j) ?_ ?_ ?_ ?_ ?_
    · intro j hj;rw [symBand,mem_Icc] at hj ⊢;omega
    · intro j hj;rw [symBand,mem_Icc] at hj ⊢;omega
    · exact fun _ _ => neg_neg _
    · exact fun _ _ => neg_neg _
    · intro j hj
      rw [h j hj,show wave (-j) x = conj (wave j x) from fourier_neg]
  rw [Complex.re_eq_add_conj,he];ring

theorem synth_norm (n : ℕ) (a : ℤ → ℂ) (x : Torus) :
    ‖synth n a x‖ ≤ ∑ k ∈ symBand n, ‖a k‖ := by
  apply (norm_sum_le _ _).trans_eq
  exact sum_congr rfl fun _ _ => by rw [norm_mul,wave_norm,mul_one]

theorem synth_one {n : ℕ} {a : ℤ → ℂ} (ha : a 0=1) (x : Torus) :
    ‖synth n a x - 1‖ ≤ ∑ j ∈ (symBand n).erase 0, ‖a j‖ := by
  have h0 : (0:ℤ) ∈ symBand n := by simp [symBand]
  rw [synth,← sum_erase_add _ _ h0,ha,show wave 0 x=1 from fourier_zero,one_mul,
    add_sub_cancel_right]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => by rw [norm_mul,wave_norm,mul_one])

theorem wave_double (k : ℤ) (x : Torus) :
    wave (2*k) x = wave k ((2:ℕ) • x) := by
  rw [wave_index,Nat.cast_ofNat,mul_comm]

theorem wave_antipode : wave 1 antipode = -1 := by
  have hh : wave 1 antipode ^2 = 1 := by
    rw [sq,← wave_add_arg,← two_smul ℕ,two_antipode]
    simp [wave,fourier_apply]
  rcases sq_eq_one_iff.mp hh with he|he
  · have hu : antipode=0 := by
      apply AddCircle.injective_toCircle one_ne_zero
      apply Subtype.ext
      rw [wave,fourier_apply,one_smul] at he
      rwa [AddCircle.toCircle_zero,Circle.coe_one]
    have hz : (1:ZMod 2)=0 := ZMod.toAddCircle_eq_zero.mp hu
    exact False.elim (one_ne_zero hz)
  · exact he

theorem wave_even_shift (k : ℤ) (x : Torus) :
    wave (2*k) (x+antipode) = wave (2*k) x := by
  rw [wave_double,wave_double,smul_add,two_antipode,add_zero]

theorem wave_odd_shift (k : ℤ) (x : Torus) :
    wave (2*k+1) (x+antipode) = -wave (2*k+1) x := by
  have he (y : Torus) : wave (2*k+1) y = wave (2*k) y * wave 1 y := fourier_add
  rw [he,he,wave_even_shift,wave_add_arg,wave_antipode,mul_neg_one,mul_neg]

theorem wave_halves (j : ℤ) (x : Torus) :
    (wave j x + wave j (x+antipode))/2 =
      if j%2=0 then wave (j/2) ((2:ℕ) • x) else 0 := by
  by_cases h : j%2=0
  · rw [ite_eq_left h,← wave_double,show 2*(j/2) = j by omega]
    have he := wave_even_shift (j/2) x
    rw [show 2*(j/2) = j by omega] at he
    rw [he];ring
  · have he := wave_odd_shift (j/2) x
    rw [show 2*(j/2)+1=j by omega] at he
    rw [ite_eq_right h,he];ring

end K3.Mask
end

/-! A polynomial approximation to the exponential of a real projection.
Truncate the two exponentials separately at degree 20. The Fourier
coefficient for m is an explicit finite sum over pairs with p-q=m. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace K3.Mask

def expTerm (w : ℂ) (m : ℕ) := w^m/(m.factorial:ℂ)
def shortExp (w : ℂ) := ∑ m ∈ range 21, expTerm w m
def truncError : ℝ := 8*2^21 / (Nat.factorial 21:ℝ)
def meshError : ℝ := 9/(2:ℝ)^50
def pressureError : ℝ := truncError + 41*meshError

theorem pressureError_nonneg : 0 ≤ pressureError := by
  unfold pressureError truncError meshError;positivity

theorem taylor_error {w : ℂ} (h : ‖w‖ ≤ 1) :
    ‖Complex.exp w - shortExp w‖ ≤ 2/(Nat.factorial 21:ℝ) := by
  apply (Complex.exp_bound h (by decide : 0 < 21)).trans
  apply (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) h)).trans
  norm_num [Nat.factorial]

theorem exp_norm_le {w : ℂ} (h : ‖w‖ ≤ 1) : ‖Complex.exp w‖ ≤ 3 :=
  (Complex.norm_exp_le_exp_norm _).trans ((Real.exp_le_exp.mpr h).trans Real.exp_one_lt_three.le)

theorem short_norm {w : ℂ} (h : ‖w‖ ≤ 1) : ‖shortExp w‖ ≤ 4 := by
  have hu := (norm_sub_le (Complex.exp w) (Complex.exp w-shortExp w)).trans
    (add_le_add (exp_norm_le h) (taylor_error h))
  rw [sub_sub_cancel] at hu
  exact hu.trans (by norm_num [Nat.factorial])

theorem double_exp_error {w : ℂ} (h : ‖w‖ ≤ 1) :
    ‖Complex.exp w * Complex.exp (conj w) - shortExp w * shortExp (conj w)‖ ≤
      truncError := by
  have h' : ‖conj w‖ ≤ 1 := by rw [Complex.norm_conj];exact h
  have he : Complex.exp w * Complex.exp (conj w) - shortExp w * shortExp (conj w) =
      Complex.exp w * (Complex.exp (conj w) - shortExp (conj w)) +
      (Complex.exp w - shortExp w)*shortExp (conj w) := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  apply (add_le_add (mul_le_mul (exp_norm_le h) (taylor_error h') (norm_nonneg _) (by norm_num))
    (mul_le_mul (taylor_error h) (short_norm h') (norm_nonneg _) (by positivity))).trans
  norm_num [truncError,Nat.factorial]

def amp (c : ℂ) (s : ℝ) := (↑(s/2):ℂ)*c

def truncCoeff (w : ℂ) (k : ℤ) :=
  ∑ p ∈ range 21, ∑ q ∈ range 21,
    if (p:ℤ)-q=k then expTerm w p*expTerm (conj w) q else 0

theorem expTerm_wave (w : ℂ) (x : Torus) (p q : ℕ) :
    expTerm (w*wave 1 x) p * expTerm (conj (w*wave 1 x)) q =
    (expTerm w p*expTerm (conj w) q)*wave ((p:ℤ)-q) x := by
  have h1 : wave 1 x ^ p = wave p x := by
    simpa only [Nat.cast_one,mul_one] using (wave_nat_pow 1 p x).symm
  have h2 : wave 1 x ^ q = wave q x := by
    simpa only [Nat.cast_one,mul_one] using (wave_nat_pow 1 q x).symm
  have he : wave ((p:ℤ)-q) x = wave p x*conj (wave q x) := by
    rw [sub_eq_add_neg]
    exact (show wave ((p:ℤ)+ -q) x = wave p x * wave (-(q:ℤ)) x from fourier_add).trans
      (congrArg (fun z => wave p x*z) fourier_neg)
  simp only [expTerm,map_mul,mul_pow,h1,← map_pow,h2,he]
  ring

theorem synth_trunc (w : ℂ) (x : Torus) :
    synth 20 (truncCoeff w) x = shortExp (w*wave 1 x)*shortExp (conj (w*wave 1 x)) := by
  have he (p : ℕ) (hp : p ∈ range 21) (q : ℕ) (hq : q ∈ range 21) :
      (∑ k ∈ symBand 20, (if (p:ℤ)-q=k then expTerm w p*expTerm (conj w) q else 0)*wave k x) =
      expTerm (w*wave 1 x) p * expTerm (conj (w*wave 1 x)) q := by
    have hm : (p:ℤ)-q ∈ symBand 20 := by
      simp only [symBand,mem_Icc,mem_range,Nat.cast_ofNat] at hp hq ⊢;omega
    rw [expTerm_wave]
    simp only [ite_mul,zero_mul,sum_ite_eq,ite_eq_left hm]
  simp only [synth,truncCoeff,shortExp,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [sum_comm,mul_sum]
  exact sum_congr rfl (he p hp)

theorem projected_exp (c : ℂ) (s : ℝ) (x : Torus) :
    (Real.exp (s*projection c 0 x):ℂ) =
      Complex.exp (amp c s*wave 1 x) * Complex.exp (conj (amp c s*wave 1 x)) := by
  rw [Complex.ofReal_exp,← Complex.exp_add,Complex.ofReal_mul,projection,
    Complex.re_eq_add_conj,amp,lac,pow_zero,Nat.cast_one]
  simp only [map_mul,Complex.conj_ofReal]
  push_cast
  congr 1;ring

theorem projected_trunc_error {c : ℂ} (hc : ‖c‖ = 1) {s : ℝ} (hs : |s| ≤ 2) (x : Torus) :
    ‖(Real.exp (s*projection c 0 x):ℂ) - synth 20 (truncCoeff (amp c s)) x‖ ≤ truncError := by
  rw [projected_exp,synth_trunc]
  apply double_exp_error
  rw [amp,norm_mul,norm_mul,wave_norm,hc,mul_one,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hs]

end K3.Mask
end

/-! The even-frequency convolution which appears in Tf. The index
limits 10, 20 and 15 are part of the finite certificate. -/
noncomputable section
open Finset
namespace K3.Mask

def convEven (v V : ℤ → ℂ) (k : ℤ) := ∑ j ∈ symBand 10, v j*V (2*k-j)

theorem even_band {j : ℤ} (hj : j ∈ symBand 10) {V : ℤ → ℂ}
    (hv : ∀ l ∉ symBand 20, V l=0) (x : Torus) :
    (∑ l ∈ symBand 20, V l*((wave (j+l) x + wave (j+l) (x+antipode))/2)) =
      ∑ k ∈ symBand 15, V (2*k-j)*wave k ((2:ℕ) • x) := by
  let S := (symBand 15).filter (fun k => 2*k-j ∈ symBand 20)
  have he : (∑ k ∈ S, V (2*k-j)*wave k ((2:ℕ) • x)) =
      ∑ k ∈ symBand 15, V (2*k-j)*wave k ((2:ℕ) • x) := by
    refine sum_subset (filter_subset _ _) fun k hk hn => ?_
    rw [hv _ (fun h => hn (mem_filter.mpr ⟨hk,h⟩)),zero_mul]
  rw [← he]
  simp only [wave_halves,mul_ite,mul_zero,← sum_filter]
  refine sum_bij' (fun l _ => (j+l)/2) (fun k _ => 2*k-j) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    simp only [S,mem_filter,symBand,mem_Icc,Nat.cast_ofNat] at hj hl ⊢;omega
  · intro k hk
    simp only [S,mem_filter] at hk ⊢;exact ⟨hk.2,by omega⟩
  · intro l hl;have h := (mem_filter.mp hl).2;omega
  · intro k _;omega
  · intro l hl
    have hu := (mem_filter.mp hl).2
    rw [show 2*((j+l)/2)-j=l by omega]

theorem even_product {V : ℤ → ℂ} (hv : ∀ l ∉ symBand 20, V l=0)
    (v : ℤ → ℂ) (x : Torus) :
    (synth 10 v x * synth 20 V x + synth 10 v (x+antipode)*synth 20 V (x+antipode))/2 =
      synth 15 (convEven v V) ((2:ℕ) • x) := by
  let A := fun j l : ℤ => v j*V l*((wave (j+l) x + wave (j+l) (x+antipode))/2)
  have he (j l : ℤ) : (v j*wave j x*(V l*wave l x) +
      v j*wave j (x+antipode)*(V l*wave l (x+antipode)))/2 = A j l := by
    have hh (y : Torus) : wave (j+l) y = wave j y * wave l y := fourier_add
    unfold A;rw [hh,hh];ring
  have ha (j) (hj : j ∈ symBand 10) :
      (∑ l ∈ symBand 20, A j l) =
      ∑ k ∈ symBand 15, v j*V (2*k-j)*wave k ((2:ℕ) • x) := by
    unfold A
    simp only [mul_assoc,← mul_sum]
    rw [even_band hj hv]
  unfold synth convEven
  simp only [sum_mul,mul_sum,← sum_add_distrib,sum_div,he]
  rw [sum_comm,sum_congr rfl ha,sum_comm]

def deltaCoeff (v V : ℤ → ℂ) (b : ℝ) (k : ℤ) := convEven v V k - (b:ℂ)*v k

theorem convolution_remainder {v V : ℤ → ℂ} (hv : ∀ l ∉ symBand 10, v l=0)
    (hV : ∀ l ∉ symBand 20, V l=0) (b : ℝ) (x : Torus) :
    ‖(synth 10 v x*synth 20 V x + synth 10 v (x+antipode)*synth 20 V (x+antipode))/2 -
      (b:ℂ)*synth 10 v ((2:ℕ) • x)‖ ≤ ∑ k ∈ symBand 15, ‖deltaCoeff v V b k‖ := by
  have he (y : Torus) : synth 10 v y = synth 15 v y := by
    refine sum_subset ?_ fun k _ hk => by rw [hv _ hk,zero_mul]
    intro j hj
    simp only [symBand,mem_Icc,Nat.cast_ofNat] at hj ⊢;omega
  rw [even_product hV, he]
  have hs (y : Torus) : synth 15 (convEven v V) y - (b:ℂ)*synth 15 v y =
      synth 15 (deltaCoeff v V b) y := by
    simp only [synth,deltaCoeff,mul_sum,sub_mul,sum_sub_distrib,mul_assoc]
  rw [hs]
  exact synth_norm _ _ _

end K3.Mask
end

/-! A finite residual certificate for a pointwise bound on the
doubling operator. The mesh test concerns 41 coefficients and the
residual concerns 31, including the constant coefficient. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace K3.Mask

structure PressureRow (c : ℂ) (s P δ b : ℝ) (v V : ℤ → ℂ) : Prop where
  unit : ‖c‖ = 1
  slope : |s| ≤ 2
  v_support : ∀ j ∉ symBand 10, v j=0
  V_support : ∀ j ∉ symBand 20, V j=0
  hermitian : ∀ j ∈ symBand 10, v (-j) = conj (v j)
  normalized : v 0 = 1
  positive : 0.01 ≤ δ
  minimum : (∑ j ∈ (symBand 10).erase 0, ‖v j‖) ≤ 1-δ
  mesh : ∀ j ∈ symBand 20, ‖truncCoeff (amp c s) j-V j‖ ≤ meshError
  allowance : 2*pressureError + ∑ j ∈ symBand 15, ‖deltaCoeff v V b j‖ ≤
    (Real.exp P-b)*δ

def realTest (v : ℤ → ℂ) (x : Torus) := (synth 10 v x).re

theorem realTest_cont (v : ℤ → ℂ) : Continuous (realTest v) :=
  Complex.continuous_re.comp (synth_cont _ _)

def testValue (s : ℝ) (c : ℂ) (v : ℤ → ℂ) (x : Torus) :=
  realTest v x * Real.exp (s*projection c 0 x)

namespace PressureRow

variable {c : ℂ} {s P δ b : ℝ} {v V : ℤ → ℂ} (h : PressureRow c s P δ b v V)
include h

theorem delta_pos : 0 < δ := (show (0:ℝ) < 0.01 by norm_num).trans_le h.positive

theorem bounds (x : Torus) : δ ≤ realTest v x ∧ realTest v x ≤ 2 := by
  have he := (synth_one h.normalized (n:=10) x).trans h.minimum
  have hv := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re,Complex.one_re] at hv
  unfold realTest
  constructor <;> linarith only [(abs_le.mp hv).1,(abs_le.mp hv).2,h.delta_pos]

theorem uniform (x : Torus) :
    ‖(Real.exp (s*projection c 0 x):ℂ) - synth 20 V x‖ ≤ pressureError := by
  have he := projected_trunc_error h.unit h.slope x
  apply (norm_sub_le_norm_sub_add_norm_sub _ (synth 20 (truncCoeff (amp c s)) x) _).trans
  refine add_le_add he ?_
  simp only [synth,← sum_sub_distrib,← sub_mul]
  apply (norm_sum_le _ _).trans
  have hu (j : ℤ) (hj : j ∈ symBand 20) :
      ‖(truncCoeff (amp c s) j-V j)*wave j x‖ ≤ meshError := by
    rw [norm_mul,wave_norm,mul_one];exact h.mesh j hj
  exact (sum_le_sum hu).trans_eq (by norm_num [symBand,sum_const,Int.card_Icc])

theorem approximation (x : Torus) :
    ‖(testValue s c v x:ℂ) - synth 10 v x*synth 20 V x‖ ≤ 2*pressureError := by
  have hx := h.bounds x
  have hv : 0 ≤ realTest v x := h.delta_pos.le.trans hx.1
  have hu : ‖synth 10 v x‖ ≤ 2 := by
    unfold realTest at hv
    rw [← synth_real h.hermitian,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hv]
    exact hx.2
  rw [testValue,realTest,Complex.ofReal_mul,synth_real h.hermitian,← mul_sub,norm_mul]
  exact mul_le_mul hu (h.uniform _) (norm_nonneg _) (by norm_num)

theorem averaged (x : Torus) :
    ‖(↑((testValue s c v x+testValue s c v (x+antipode))/2 : ℝ):ℂ) -
      (synth 10 v x*synth 20 V x + synth 10 v (x+antipode)*synth 20 V (x+antipode))/2‖
      ≤ 2*pressureError := by
  rw [Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat,← sub_div,
    add_sub_add_comm,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  exact (norm_add_le _ _).trans ((add_le_add (h.approximation x)
    (h.approximation (x+antipode))).trans_eq (by ring))

theorem unnormalized (x : Torus) :
    testValue s c v x + testValue s c v (x+antipode) ≤
      2*Real.exp P*realTest v ((2:ℕ) • x) := by
  let g := (testValue s c v x+testValue s c v (x+antipode))/2
  let u := realTest v ((2:ℕ) • x)
  have he := h.averaged x
  have hr := convolution_remainder h.v_support h.V_support b x
  have hb := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add he hr).trans h.allowance)
  have hu : (↑u:ℂ) = synth 10 v ((2:ℕ) • x) := synth_real h.hermitian _
  change ‖(g:ℂ)-(b:ℂ)*synth 10 v ((2:ℕ) • x)‖ ≤ _ at hb
  rw [← hu,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hb
  have hp := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hb) h.delta_pos
  have hh : δ ≤ u := (h.bounds _).1
  have hs := (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_left hh hp))
  change _ ≤ 2*Real.exp P*u
  unfold g at hs
  linarith only [hs]

theorem approved : ∃ f, PressureTest c s P 200 f := by
  have hd := h.delta_pos
  refine ⟨fun x => realTest v x/δ,
    (realTest_cont v).div_const _,fun x => (one_le_div hd).mpr (h.bounds _).1,
    fun x => (div_le_iff₀ hd).mpr ?_,fun x => ?_⟩
  · linarith only [(h.bounds x).2,h.positive]
  · simp only [div_mul_eq_mul_div,← add_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h.unnormalized x) hd.le

end PressureRow
end K3.Mask
end

/-! The remaining tests for Proposition 3 can be stated without any
large-N hypothesis, integral estimate, or upper bound on a function
throughout an interval. The witness is a finite table. This file
proves the sufficiency of its entries, not their numerical truth. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace K3.Mask

def slope (j : Fin 401) := ((j.val:ℝ)-200)/100

def Approved (c : ℂ) (s P : ℝ) : Prop :=
  (s=0 ∧ P=0) ∨
    (∃ δ b v V, PressureRow c s P δ b v V) ∨
    (∃ δ b v V, PressureRow (-conj c) (-s) P δ b v V)

theorem Approved.test {c : ℂ} {s P : ℝ} (h : Approved c s P) :
    ∃ f, PressureTest c s P 200 f := by
  rcases h with ⟨rfl,rfl⟩|⟨δ,b,v,V,hv⟩|⟨δ,b,v,V,hv⟩
  · exact ⟨fun _ => 1,continuous_const,fun _ => le_rfl,fun _ => by norm_num,fun _ => by norm_num⟩
  · exact hv.approved
  · obtain ⟨f,hf⟩ := hv.approved
    have he := hf.sign.reflect
    rw [neg_neg,neg_neg,starRingEnd_self_apply] at he
    exact ⟨_,he⟩

structure PressureTable (c : ℂ) where
  P : Fin 401 → ℝ
  approved : ∀ j, Approved c (slope j) (P j)

def PressureTable.data {c : ℂ} (W : PressureTable c) : PressureData c where
  s := slope
  P := W.P
  test j := (W.approved j).test

structure PolynomialRow {c : ℂ} (W : PressureTable c) (A : ℕ → ℝ)
    (β a d h t G r L : ℝ) : Prop where
  width : 0 < d
  above : a+d < h
  mass : 0 < β
  small : β < 1/3
  convex : Bernstein (insideP A).derivative.derivative (-1) 1
  positive : WeightTest A β
  pieces : PartitionTest W.data A a d G
  left : EndTest W.data A β a d G (-1)
  right : EndTest W.data A β a d G 1
  trial : 0 < r ∧ r ≤ 1 ∧ a+d*abscissa r ≤ h
  lower : L ≤ exterior (signedCoeffs A 1) β r
  gap : Real.log 2 * (t+maskSlack) ≤ L-G
  entropy_gap : entropy β - (L-G) ≤ Real.log 2 * (t-maskSlack)

theorem PolynomialRow.sufficient {c : ℂ} {W : PressureTable c} {A : ℕ → ℝ}
    {β a d h t G r L : ℝ} (hs : PolynomialRow W A β a d h t G r L) : MaskCriterion c h t :=
  ShapeTest.criterion (D:=W.data) (A:=A) (β:=β) (a:=a) (d:=d) (G:=G) (r:=r) (L:=L)
    ⟨hs.width,hs.above,hs.mass,hs.small,interior_convex hs.convex,
      fun _ hy => weight_positive hs.positive hy,hs.pieces,hs.left,hs.right,hs.trial,
      hs.lower,hs.gap,hs.entropy_gap⟩

end K3.Mask

namespace K3

/-- One common table of pressures per direction, and 104 rows. -/
def MaskTables :=
  ∀ j : ℤ, 0 ≤ j → j ≤ 64 → ∃ W : Mask.PressureTable (direction j),
    ∀ i < 104, ∃ A β a d G r L,
      Mask.PolynomialRow W A β a d (directionLevel (radius i) j) (meshT i) G r L

theorem masks_of_tables (hs : MaskTables) {i : ℕ} (hi : i < 104) : Masks i := by
  apply half_to_full
  intro j hj h
  obtain ⟨W,hw⟩ := hs j hj h
  obtain ⟨A,β,a,d,G,r,L,hr⟩ := hw i hi
  exact hr.sufficient

theorem table_cover (hs : MaskTables) {i : ℕ} (hi : i < 104) : SpectralCover i :=
  cover_from_masks hi (masks_of_tables hs hi)

end K3
end
