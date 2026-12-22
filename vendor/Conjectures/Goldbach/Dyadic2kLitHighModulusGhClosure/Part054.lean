import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part053


/- Source module R17RowSumUp

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {P : Finset (ℕ × ℕ)} {H M N Q D R e k J : ℕ} {s : Bool}
    {x : R6Axis} [hh : R6Large H]

theorem r17_row_sum_sharp (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hp : P ⊆ r5PhysP s H R e) (hc : ∀ a ∈ P, ∀ b ∈ P, a.1.Coprime b.2) :
    R6Up H (∑ r ∈ P, ∑ r' ∈ P, (r17RowZ r r':ℝ)*r17RowG r r') (2*x.wide+5*r6ι) := by
  let T := r5WSize (!s) R
  have hR := r6_from_eq h.r
  have hT := r6_from_eq h.t
  have hr : 0 < R := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.r)
  have ht := r5_wsize_pos (!s) hr
  have h₂ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h₁₆ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 16) (by norm_num)
  have h₁ := r6_log_factor (X:=2*R) hl (by positivity)
    (by push_cast;exact (h₂.times hR).raise (by unfold r6ι;linarith [x.r2]))
  have h₃ := r6_log_factor (X:=2*r5WSize (!s) R) hl (by positivity)
    (by push_cast;exact (h₂.times hT).raise (by unfold r6ι;linarith [x.r2,x.w0,x.wt]))
  push_cast at h₁ h₃
  have hs := ((((h₁₆.times (hR.power 2)).times (hT.power 2)).times h₁).times h₃)
  exact (hs.of_le (by positivity) (r17_row_sum hr hp hc)).raise
    (by unfold R6Axis.wide;push_cast;linarith)

theorem r17_row_sum_up (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hp : P ⊆ r5PhysP s H R e) (hc : ∀ a ∈ P, ∀ b ∈ P, a.1.Coprime b.2) :
    R6Up H (∑ r ∈ P, ∑ r' ∈ P, (r17RowZ r r':ℝ)*r17RowG r r') (2*x.wide+20*r6ι) :=
  (r17_row_sum_sharp hl h hp hc).raise (by linarith [r6_ιpos])

theorem r17_row_weight (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hp : P ⊆ r5PhysP s H R e) (hc : ∀ a ∈ P, ∀ b ∈ P, a.1.Coprime b.2)
    {W : (ℕ × ℕ) → (ℕ × ℕ) → ℝ} {b : ℝ}
    (hW : ∀ r ∈ P, ∀ r' ∈ P, 0 ≤ W r r' ∧
      W r r' ≤ (H:ℝ)^b*((r17RowZ r r':ℝ)*r17RowG r r')) :
    R6Up H (∑ r ∈ P, ∑ r' ∈ P, W r r') (b+2*x.wide+5*r6ι) := by
  have hc' := (r6_exact H b).times (r17_row_sum_sharp hl h hp hc)
  rw [add_assoc]
  refine hc'.of_le (sum_nonneg fun r hr => sum_nonneg fun r' hr' => (hW r hr r' hr').1) ?_
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  rw [mul_sum]
  exact sum_le_sum fun r' hr' => (hW r hr r' hr').2

theorem r17_row_log (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hp : P ⊆ r5PhysP s H R e) (hc : ∀ a ∈ P, ∀ b ∈ P, a.1.Coprime b.2)
    {W : (ℕ × ℕ) → (ℕ × ℕ) → ℝ} {b : ℝ}
    (hW : ∀ r ∈ P, ∀ r' ∈ P, R6Up H (W r r')
      (b+r6Log H (r17RowG r r')+r6Log H (r17RowZ r r'))) :
    R6Up H (∑ r ∈ P, ∑ r' ∈ P, W r r') (b+2*x.wide+5*r6ι) := by
  have hr : 0 < R := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.r)
  apply r17_row_weight hl h hp hc
  intro a ha a' ha'
  have h₁ := r17_row_coord hr (hp ha)
  have hg : 0 < r17RowG a a' := Nat.gcd_pos_of_pos_left _ (mem_Icc.mp h₁.2).1
  have hz : 0 < r17RowZ a a' := by
    rw [r17_row_z hr hp hc ha ha']
    exact Nat.gcd_pos_of_pos_left _ (mem_Icc.mp h₁.1).1
  have hw := hW a ha a' ha'
  refine ⟨hw.nn,hw.le.trans_eq ?_⟩
  rw [Real.rpow_add r6_pos,Real.rpow_add r6_pos,r6_log_eq hg,r6_log_eq hz]
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17RowSumFit

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {H M N Q D R e : ℕ} {s : Bool} {x : R6Axis} {r r' : ℕ × ℕ}

theorem r17_row_g_pos (hr : 0 < R) (h : r ∈ r5PhysP s H R e) (r' : ℕ × ℕ) :
    0 < r17RowG r r' :=
  Nat.gcd_pos_of_pos_left _ (mem_Icc.mp (r17_row_coord hr h).2).1

theorem r17_row_level (hg : 0 < r17RowG r r') (z : ℕ) :
    (r.1*r'.1) * (z*(r.2.lcm r'.2)) =
      (z*r17RowG r r') * r17RowL r r' * r17RowR r r' := by
  apply Nat.eq_of_mul_eq_mul_left hg
  calc
    _ = r.1*r'.1*z*(r.2.gcd r'.2 * r.2.lcm r'.2) := by unfold r17RowG;ring
    _ = z * (r'.1*r'.2) * (r.1*r.2) := by rw [Nat.gcd_mul_lcm];ring
    _ = _ := by rw [←r17_row_L_exact r r',←r17_row_R_exact r r']; ring

theorem r17_row_frequency (hg : 0 < r17RowG r r') (h k : ℤ) :
    dispersionSignedFrequency r.1 r'.1 r.2 r'.2 h k =
      (r17RowL r r':ℤ)*h - (r17RowR r r':ℤ)*k := by
  apply mul_right_cancel₀ (by positivity : (r17RowG r r':ℤ) ≠ 0)
  rw [show (r17RowG r r':ℤ) = (r.2.gcd r'.2:ℤ) by rfl,dispersionSignedFrequency_mul_gcd,
    ←r17_row_L_exact r r',←r17_row_R_exact r r']
  change h*↑(r17RowG r r'*r17RowL r r')-k*↑(r17RowG r r'*r17RowR r r') =
    ((r17RowL r r':ℤ)*h-(r17RowR r r':ℤ)*k)*(r17RowG r r':ℤ)
  push_cast
  ring

theorem r17_row_widths (hr : 0 < R)
    (h : r ∈ r5PhysP s H R e) (h' : r' ∈ r5PhysP s H R e) :
    let T := r5WSize (!s) R
    let g := r17RowG r r'
    let X := ((R:ℝ)*T)/g
    (r17RowL r r':ℝ) ∈ Set.Icc X (4*X) ∧
      (r17RowR r r':ℝ) ∈ Set.Icc X (4*X) ∧
      (r.2.lcm r'.2:ℝ) ∈ Set.Icc ((T:ℝ)^2/g) (4*((T:ℝ)^2/g)) := by
  intro T g X
  have hg : 0 < g := r17_row_g_pos hr h _
  have hg' : 0 < (g:ℝ) := by positivity
  have hn (a : ℕ × ℕ) (ha : a ∈ r5PhysP s H R e) :
      R*T ≤ a.1*a.2 ∧ a.1*a.2 ≤ 4*(R*T) ∧ T ≤ a.2 ∧ a.2 ≤ 2*T := by
    obtain ⟨h₁,h₂,h₃,_⟩ := r5_physP_bounds ha
    exact ⟨h₁,(Nat.mul_le_mul h₂ h₃).trans_eq (by unfold T;ring),
      (r5_wsize_bounds (mem_product.mp (mem_filter.mp ha).1).2).1,h₃⟩
  have he {z v p : ℕ} (hv : g*v=z) (hl : p ≤ z) (hu : z ≤ 4*p) :
      (v:ℝ) ∈ Set.Icc ((p:ℝ)/g) (4*((p:ℝ)/g)) := by
    rw [Set.mem_Icc,←mul_div_assoc,div_le_iff₀ hg',le_div_iff₀ hg']
    have h₁ : p ≤ v*g := by rw [mul_comm, hv];exact hl
    have h₂ : v*g ≤ 4*p := by rw [mul_comm,hv];exact hu
    exact_mod_cast And.intro h₁ h₂
  constructor
  · simpa only [X,Nat.cast_mul] using he (p:=R*T) (r17_row_L_exact r r') (hn _ h').1 (hn _ h').2.1
  constructor
  · simpa only [X,Nat.cast_mul] using he (p:=R*T) (r17_row_R_exact r r') (hn _ h).1 (hn _ h).2.1
  have hl : T^2 ≤ r.2*r'.2 := by
    rw [sq]
    exact Nat.mul_le_mul (hn _ h).2.2.1 (hn _ h').2.2.1
  have hu : r.2*r'.2 ≤ 4*T^2 :=
    (Nat.mul_le_mul (hn _ h).2.2.2 (hn _ h').2.2.2).trans_eq (by ring)
  simpa only [Nat.cast_pow] using he (p:=T^2) (v:=r.2.lcm r'.2) (Nat.gcd_mul_lcm _ _) hl hu

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17Expansion

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped ComplexConjugate FourierTransform SchwartzMap
open R15

variable {H N R M Q D k F B e : ℕ} {x : R6Axis} {s : Bool} {α t : ℤ} {r r' : ℕ × ℕ}
def r17X (s : Bool) (R : ℕ) (r r' : ℕ × ℕ) :=
  (R:ℝ)*r5WSize (!s) R / r17RowG r r'

def r17Vec (F B b v : ℕ) (α : ℤ) (r r' : ℕ × ℕ) (θ φ : ℝ) :=
  r17Vector B (r17Slice F b) α (r17RowL r r') (r17RowR r r') θ φ (2^v)

theorem r17_span (hr : 0 < R) (h : r ∈ r5PhysP s H R e)
    (h' : r' ∈ r5PhysP s H R e) {b : ℕ} (hb : b ∈ r17Slices k F)
    (hmax : 64*(F:ℝ)*((R:ℝ)*r5WSize (!s) R)*B ≤ (2:ℝ)^k) :
    r17Span b B (r17X s R r r') ≤ (2:ℝ)^k := by
  have hg : 0 < r17RowG r r' := r17_row_g_pos hr h r'
  have hg' : 1 ≤ (r17RowG r r':ℝ) := by exact_mod_cast hg
  have h₀ := div_le_self (show 0 ≤ (R:ℝ)*r5WSize (!s) R by positivity) hg'
  have h₁ : (2:ℝ)^b ≤ F := by exact_mod_cast (mem_filter.mp hb).2
  unfold r17Span r17X
  exact le_trans (by gcongr;norm_num) hmax

theorem r17_row_identity (hr : 0 < R) (h : r ∈ r5PhysP s H R e)
    (h' : r' ∈ r5PhysP s H R e) (hb : 0 < B) (hF : F ≤ 2^k)
    (hmax : 64*(F:ℝ)*((R:ℝ)*r5WSize (!s) R)*B ≤ (2:ℝ)^k)
    (hs : α = 1 ∨ α = -1) (θ φ : ℝ) (ξ : ℤ → ℕ × ℕ → ℂ) (A : ℂ)
    (hξ : ∀ i j : ℤ, ξ i r * conj (ξ j r') =
      A * rightWeight r16Cut r16Cut B θ φ (i,j)) (w : ℕ → ℂ) :
    (∑ f ∈ Icc 1 F, r17Raw B r r' α ξ w f) =
      A * ∑ b ∈ r17Slices k F, ∑ v ∈ r17Cells k (r17Span b B (r17X s R r r')),
        ∑ n ∈ leftBand (2^v), star (r17Vec F B b v α r r' θ φ n) * w n := by
  obtain ⟨hL,hR,_⟩ := r17_row_widths hr h h'
  have hr₂ := (r5_wsize_pos (!s) hr).trans_le (r5_wsize_bounds (mem_product.mp (mem_filter.mp h).1).2).1
  rw [r17_slices hF,mul_sum]
  refine sum_congr rfl fun b hh => r17_cell_row hb (fun _ hf => (r17_slice_range hf).1) hr₂ hs
    θ φ ξ A hξ w k (r17Span b B (r17X s R r r')) ?_
  intro f hf p hp _
  have hv := r17_span_mode hs hf hL.2 hR.2 hp
  exact ⟨hv,hv.trans (r17_span hr h h' hh hmax)⟩

def r17Value (k F B R : ℕ) (s : Bool) (α : ℤ) (r r' : ℕ × ℕ) (θ φ : ℝ)
    (w : ℕ × ℕ × ℕ → ℂ) :=
  ∑ b ∈ r17Slices k F, ∑ v ∈ r17Cells k (r17Span b B (r17X s R r r')),
    ∑ n ∈ leftBand (2^v), star (r17Vec F B b v α r r' θ φ n) * w (n,r.1*r'.1,r.2.lcm r'.2)

theorem r17_expand (hr : 0 < R) {P : Finset (ℕ × ℕ)} (hp : P ⊆ r5PhysP s H R e)
    (hb : 0 < B) (hF : F ≤ 2^k)
    (hmax : 64*(F:ℝ)*((R:ℝ)*r5WSize (!s) R)*B ≤ (2:ℝ)^k)
    (hs : α = 1 ∨ α = -1) (ht : t = 1 ∨ t = -1) (d : ℕ) (M R' y : ℝ)
    (c : ℕ × ℕ → ℂ) (w : ℕ × ℕ × ℕ → ℂ) :
    (∑ j ∈ r3J (2*B) (Icc 1 F) P α,
      r3β (2*B) (Icc 1 F) P α (fun i => r16Xi d M R' c y B (t*i)) j * w j) =
      ∑ r ∈ P, ∑ r' ∈ P,
        (r16Row R' c r * conj (r16Row R' c r')) *
        r17Value k F B R s α r r' (r16Slope d M y t r) (-(r16Slope d M y t r')) w := by
  have h₂ : ∀ r ∈ P, 0 < r.2 := fun r h => (r5_wsize_pos (!s) hr).trans_le
    (r5_wsize_bounds (mem_product.mp (mem_filter.mp (hp h)).1).2).1
  rw [r17_flatten _ _ _ hs h₂]
  exact sum_congr rfl fun r h => sum_congr rfl fun r' h' =>
    r17_row_identity hr (hp h) (hp h') hb hF hmax hs _ _ _ _
      (fun i j => r16_pair_weight d M R' c y B ht i j r r') _

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17Shift

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped ComplexConjugate FourierTransform SchwartzMap
open R15

variable {H k j ℓ w : ℕ} [hh : R6Large H] {x : R6Axis} {γ f₁ δ β : ℝ}

structure R17Shift (H k j ℓ w : ℕ) (x : R6Axis) (β f₁ γ δ : ℝ) : Prop where
  sum : k = j+ℓ+w+2
  l : (2:ℝ)^ℓ ≤ (H:ℝ)^(2*x.wide-γ)
  j₀ : (2:ℝ)^j ≤ (H:ℝ)^(x.amplify β f₁ δ)
  l' : (H:ℝ)^(2*x.wide-γ) ≤ 2*(2:ℝ)^ℓ
  j' : (H:ℝ)^(x.amplify β f₁ δ) ≤ 2*(2:ℝ)^j

theorem r17_shift_exists (hk : H = 2^k) (hm : x.middle) (hβ : β ≤ x.b+10*r6ι)
    (hf : 0 ≤ f₁) (hf' : f₁ ≤ x.f) (hδ : δ ≤ β) (hg : 0 ≤ γ) (hγ : γ ≤ 2*x.wide)
    (hv : 0 ≤ f₁+x.wide-γ+δ) : ∃ j ℓ w, R17Shift H k j ℓ w x β f₁ γ δ := by
  obtain ⟨hj,hs,_,_⟩ := R6Axis.available hm hβ hf hf' hδ hg hv
  have h₁ : 1 ≤ (H:ℝ)^(x.amplify β f₁ δ) := Real.one_le_rpow hh.large.le (by linarith)
  have h₂ : 1 ≤ (H:ℝ)^(2*x.wide-γ) := Real.one_le_rpow hh.large.le (by linarith)
  obtain ⟨j,hj₀,hj₁⟩ := exists_nat_pow_near h₁ (by norm_num : (1:ℝ)<2)
  obtain ⟨ℓ,hl₀,hl₁⟩ := exists_nat_pow_near h₂ (by norm_num : (1:ℝ)<2)
  rw [pow_succ'] at hj₁ hl₁
  have hsum : (2:ℝ)^(j+ℓ+2) ≤ 2^k := calc
    _ = (2:ℝ)^j*2^ℓ*4 := by rw [pow_add,pow_add];norm_num
    _ ≤ (H:ℝ)^(x.amplify β f₁ δ)*(H:ℝ)^(2*x.wide-γ)*(H:ℝ)^r6ι :=
      mul_le_mul (mul_le_mul hj₀ hl₀ (by positivity) (by positivity))
        ((by norm_num : (4:ℝ) ≤ 64).trans hh.small) (by positivity) (by positivity)
    _ ≤ (H:ℝ)^(1:ℝ) := by
      rw [←Real.rpow_add r6_pos,←Real.rpow_add r6_pos]
      exact r6_mono (by unfold r6ι;linarith only [hs])
    _ = _ := by rw [Real.rpow_one,hk];push_cast;rfl
  have h₃ := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp hsum
  exact ⟨j,ℓ,k-(j+ℓ+2),by omega,hl₀,hj₀,hl₁.le,hj₁.le⟩

theorem R17Shift.upper (h : R17Shift H k j ℓ w x β f₁ γ δ) (hk : H = 2^k) :
    (2:ℝ)^(j+1) ≤ H ∧ (2:ℝ)^ℓ ≤ H := by
  have h₁ := h.sum
  rw [hk]
  push_cast
  constructor <;> apply pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) <;> omega

theorem r17_pow_max (H : ℕ) [h : R6Large H] (δ : ℝ) :
    (H:ℝ)^max 0 δ = max 1 ((H:ℝ)^δ) := by
  rcases le_total 0 δ with hn|hn
  · rw [max_eq_right hn,max_eq_right (Real.one_le_rpow h.large.le hn)]
  rw [max_eq_left hn,Real.rpow_zero,max_eq_left (by simpa using (r6_mono (H:=H) hn))]

theorem R17Shift.overlap (h : R17Shift H k j ℓ w x β f₁ γ δ)
    (hm : x.middle) (hβ : β ≤ x.b+10*r6ι)
    (hf : 0 ≤ f₁) (hf' : f₁ ≤ x.f) (hδ : δ ≤ β) (hg : 0 ≤ γ)
    (hv : 0 ≤ f₁+x.wide-γ+δ)
    {P V D : ℝ} (hP : (H:ℝ)^(2*x.wide-γ) ≤ P)
    (hV : (H:ℝ)^(f₁+x.wide-γ+δ) = V) (hD : (H:ℝ)^δ = D) :
    (2:ℝ)^(j+1)*V/P ≤ 64*max 1 D := by
  have hx := (R6Axis.available hm hβ hf hf' hδ hg hv).2.2.2
  have ha := ((r6_from_eq hV).times (r6_exact H (x.amplify β f₁ δ))).over hP
  have hj := h.j₀
  have hp := (Real.rpow_pos_of_pos r6_pos _).trans_le hP
  have hv' := (Real.rpow_pos_of_pos r6_pos _).trans_eq hV
  calc
    _ = 2*(V*2^j/P) := by rw [pow_succ'];ring
    _ ≤ 64*(V*(H:ℝ)^(x.amplify β f₁ δ)/P) := by gcongr;norm_num
    _ ≤ 64*((H:ℝ)^max 0 δ) :=
      mul_le_mul_of_nonneg_left (ha.raise (by linarith only [hx])).le (by norm_num)
    _ = _ := by rw [r17_pow_max,hD]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17Long

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped ComplexConjugate FourierTransform SchwartzMap
open R15

variable {H k j ℓ w : ℕ} [hh : R6Large H] {x : R6Axis} {γ f₁ δ β : ℝ}

theorem R17Shift.long (h : R17Shift H k j ℓ w x β f₁ γ δ)
    (hm : x.middle) (hβ : β ≤ x.b+10*r6ι)
    (hf : 0 ≤ f₁) (hf' : f₁ ≤ x.f) (hδ : δ ≤ β) (hg : 0 ≤ γ)
    (hv : 0 ≤ f₁+x.wide-γ+δ)
    {P G F B D : ℝ} (hP : (H:ℝ)^(2*x.wide-γ) ≤ P) (hG : (H:ℝ)^γ ≤ G)
    (hF : (H:ℝ)^f₁ = F) (hB : R6Up H (64*B) β) (hD : (H:ℝ)^δ = D) (hd : 1 ≤ D) :
    (rightC (j+1) F + D)^2 * F * (64*B) ≤ 64 * P * D * G := by
  have hd' : 0 ≤ δ := r6_exp_le (H:=H) (by rw [Real.rpow_zero,hD]; exact hd)
  let E := (H:ℝ)^(x.amplify β f₁ δ + f₁)
  have he : 0 < E := Real.rpow_pos_of_pos r6_pos _
  have ha := (R6Axis.available hm hβ hf hf' hδ hg hv).2.2.1
  have hde : D ≤ E := hD.symm.le.trans (r6_mono ha)
  have hp := (Real.rpow_pos_of_pos r6_pos _).trans_le hP
  have hg' := (Real.rpow_pos_of_pos r6_pos _).trans_le hG
  have hf'' := (Real.rpow_pos_of_pos r6_pos _).trans_eq hF
  have hc : rightC (j+1) F ≤ 4*E := calc
    _ = 4*((2:ℝ)^j*F) := by unfold rightC;rw [pow_succ];ring
    _ ≤ 4*((H:ℝ)^(x.amplify β f₁ δ)*F) := by gcongr; exact h.j₀
    _ = _ := by unfold E;rw [Real.rpow_add r6_pos,hF]
  have hc' : 0 ≤ rightC (j+1) F := by unfold rightC;positivity
  have ht : E^2 * F * (64*B) ≤ P*D*G := by
    have hx := (((r6_exact H (x.amplify β f₁ δ + f₁)).power 2).times (r6_from_eq hF)).times hB
    exact hx.le.trans ((r6_mono (by
      unfold R6Axis.amplify
      rw [ite_eq_left hd'];push_cast;linarith)).trans (r6_lower_mul (r6_lower_mul hP hD.le) hG))
  have h₁ := hB.nn
  have h₂ := zero_lt_one.trans_le hd
  calc
    _ ≤ (5*E)^2 * F * (64*B) := by gcongr; linarith
    _ = 25*(E^2*F*(64*B)) := by ring
    _ ≤ 64*(P*D*G) := by gcongr;norm_num
    _ = _ := by ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R16SpecEnergy

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {B : Ω → ℕ → ℂ} {t : Ω → ℝ}
    {S : Finset ℕ} {a : ℕ → ℂ} {M D : ℝ} {u : ℕ}

def Paid (μ : Measure Ω) (f : Ω → ℂ) (M : ℝ) : Prop :=
  MemLp f 2 μ ∧ (∫ i, ‖f i‖^2 ∂μ) ≤ M

theorem Paid.int {f : Ω → ℂ} (h : Paid μ f M) :
    Integrable (fun i => ‖f i‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm h.1.aestronglyMeasurable).mp h.1

theorem Paid.mono {f : Ω → ℂ} (h : Paid μ f M) (hD : M ≤ D) : Paid μ f D :=
  ⟨h.1,h.2.trans hD⟩

theorem Paid.nn {f : Ω → ℂ} (h : Paid μ f M) : 0 ≤ M :=
  (integral_nonneg (fun _ => sq_nonneg _)).trans h.2

theorem Paid.sum {ι : Type} {R : Finset ι} {f : ι → Ω → ℂ}
    (h : ∀ l ∈ R, Paid μ (f l) M) :
    Paid μ (fun i => ∑ l ∈ R, f l i) ((R.card:ℝ)^2 * M) := by
  have hi := memLp_finsetSum R (fun x hx => (h x hx).1)
  have hj := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi
  have hk := (integrable_finsetSum R (fun x hx => (h x hx).int)).const_mul (R.card:ℝ)
  refine ⟨hi,(integral_mono hj hk ?_).trans ?_⟩
  · intro i
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le R (fun l => f l i)) 2).trans
      (sq_sum_le_card_mul_sum_sq (s:=R) (f:=fun l => ‖f l i‖))
  · rw [integral_const_mul,integral_finsetSum R (fun x hx => (h x hx).int)]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun l hl => (h l hl).2)
      (by positivity : 0 ≤ (R.card:ℝ))).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,sq,mul_assoc]

def leftRow (S : Finset ℕ) (u d : ℕ) := up (down S d) (u-d)
def leftWeight (a : ℕ → ℂ) (u d : ℕ) := upC (downC a d) (u-d)
def previous (u : ℕ) := u-1

def leftPacket (B : Ω → ℕ → ℂ) (t : Ω → ℝ) (S : Finset ℕ) (a : ℕ → ℂ)
    (u : ℕ) (i : Ω) := (heckePrimePower (t i) u : ℂ) * packet B S a 0 i

theorem paid_left (h : onRay B t) (hS : ∀ n ∈ S, 0 < n)
    (hb : ∀ d ≤ u, Bound μ B (leftRow S u d) (leftWeight a u d) M) :
    Paid μ (leftPacket B t S a u) (((u:ℝ)+1)^2*M) := by
  have hh := Paid.sum (R:=range (u+1))
    (f:=fun d => packet B (leftRow S u d) (leftWeight a u d) 0)
    (M:=M) (μ:=μ) (fun l hl => hb l (Nat.le_of_lt_succ (Finset.mem_range.mp hl)))
  simp only [card_range,Nat.cast_add,Nat.cast_one,leftRow,leftWeight,
    ← whole_packet h _ hS a u] at hh
  exact hh

theorem paid_right (hb : Bound μ B (up S u) (upC a u) M) : Paid μ (packet B S a u) M := by
  unfold Bound at hb
  rwa [up_packet] at hb

def energy (f g : Ω → ℂ) (i : Ω) := ‖f i‖^2 + ‖g i‖^2

theorem energy_paid {f g : Ω → ℂ} (h : Paid μ f M) (h' : Paid μ g M) :
    Integrable (energy f g) μ ∧ (∫ i, energy f g i ∂μ) ≤ 2*M := by
  refine ⟨h.int.add h'.int,?_⟩
  unfold energy
  rw [integral_add h.int h'.int,two_mul]
  exact add_le_add h.2 h'.2

omit [MeasurableSpace Ω] in
theorem energy_le (f g : Ω → ℂ) (i : Ω) :
    ‖f i‖ ≤ Real.sqrt (energy f g i) ∧ ‖g i‖ ≤ Real.sqrt (energy f g i) := by
  unfold energy
  exact ⟨Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)),
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))⟩

def satakeCost (w : ℕ) : ℝ := ((w:ℝ)+1) * ((2:ℝ)^w)^(1/4:ℝ)

theorem satakeCost_pos (w : ℕ) : 0 < satakeCost w := by
  unfold satakeCost
  positivity

theorem split_le {t : ℝ} (ht : |t| ≤ r7Radius (1/4))
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (ℓ v w : ℕ) (hv : v ≤ w)
    (hl : A * |heckePrimePower t ℓ| ≤ D)
    (hl' : A * |heckePrimePower t (previous ℓ)| ≤ D) :
    A * |heckePrimePower t (ℓ+v)| ≤ 2 * satakeCost w * D := by
  have hp (l : ℕ) (hl : l ≤ w) : |heckePrimePower t l| ≤ satakeCost w := by
    refine (of_real_eigenvalue (by norm_num : (0:ℝ) ≤ 1/4) ht l).trans ?_
    unfold satakeCost
    gcongr; norm_num
  have h := satakeCost_pos w
  rcases ℓ with _|ℓ
  · simp only [heckePrimePower,abs_one,mul_one] at hl
    rw [Nat.zero_add,mul_comm]
    exact (mul_le_mul (hp v hv) hl hA h.le).trans (by nlinarith)
  rcases v with _|v
  · rw [Nat.add_zero]
    have hh : 1 ≤ satakeCost w := by simpa [heckePrimePower] using hp 0 (Nat.zero_le _)
    exact hl.trans (le_mul_of_one_le_left hD (by linarith))
  rw [show ℓ.succ + v.succ = ℓ+v+2 by omega,heckePrimePower_add_two]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hA).trans ?_
  rw [abs_mul,abs_mul,mul_add,← mul_assoc,← mul_assoc]
  exact (add_le_add (mul_le_mul hl (hp _ hv) (abs_nonneg _) hD)
    (mul_le_mul hl' (hp _ (by omega : v≤w)) (abs_nonneg _) hD)).trans_eq (by ring)

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R16SpecBlock

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {B B' : Ω → ℕ → ℂ} {t : Ω → ℝ} {S T : Finset ℕ} {a b : ℕ → ℂ}
    {M D : ℝ} {k j ℓ w : ℕ}

def leftEnergy (B : Ω → ℕ → ℂ) (t : Ω → ℝ) (S : Finset ℕ) (a : ℕ → ℂ) (ℓ : ℕ) :=
  energy (leftPacket B t S a ℓ) (leftPacket B t S a (previous ℓ))

def rightEnergy (B' : Ω → ℕ → ℂ) (T : Finset ℕ) (b : ℕ → ℂ) (j : ℕ) :=
  energy (packet B' T b j) (packet B' T b (j+1))

omit [MeasurableSpace Ω] in
theorem whole_le (hB' : onRay B' t) (ht : ∀ i, |t i| ≤ r7Radius (1/4))
    (hT : ∀ n ∈ T, 0 < n) (hk : k = j+ℓ+w+2)
    (B : Ω → ℕ → ℂ) (S : Finset ℕ) (a b : ℕ → ℂ) (i : Ω) :
    ‖packet B S a 0 i‖ * ‖packet B' T b k i‖ ≤
      4 * satakeCost (w+1) * (Real.sqrt (leftEnergy B t S a ℓ i) *
        Real.sqrt (rightEnergy B' T b j i)) := by
  let L := Real.sqrt (leftEnergy B t S a ℓ i)
  let R := Real.sqrt (rightEnergy B' T b j i)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hl := energy_le (leftPacket B t S a ℓ) (leftPacket B t S a (previous ℓ)) i
  change ‖leftPacket B t S a ℓ i‖ ≤ L ∧ ‖leftPacket B t S a (previous ℓ) i‖ ≤ L at hl
  simp only [leftPacket,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_comm _ ‖packet B S a 0 i‖] at hl
  have hh (v : ℕ) (hv : v ≤ w+1) (x : ℂ) (hx : ‖x‖ ≤ R) :
      ‖packet B S a 0 i‖ * ‖(heckePrimePower (t i) (ℓ+v):ℂ)*x‖ ≤
        2 * satakeCost (w+1) * L * R := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
    have := satakeCost_pos (w+1)
    exact mul_le_mul (split_le (ht i) (norm_nonneg _) hL ℓ v (w+1) hv hl.1 hl.2)
      hx (norm_nonneg _) (by positivity)
  have hr := energy_le (packet B' T b j) (packet B' T b (j+1)) i
  rw [show k = j+(ℓ+w)+2 by omega,whole_right hB' i hT b,Nat.add_assoc ℓ w 1]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
  rw [mul_add]
  refine (add_le_add (hh _ le_rfl _ hr.2) (hh _ (Nat.le_succ _) _ hr.1)).trans_eq ?_
  unfold L R
  ring

def shiftCost (ℓ w : ℕ) := 8 * satakeCost (w+1) * ((ℓ:ℝ)+1)

theorem shiftCost_pos (ℓ w : ℕ) : 0 < shiftCost ℓ w := by
  have := satakeCost_pos (w+1)
  unfold shiftCost
  positivity

def LeftRows (μ : Measure Ω) (B : Ω → ℕ → ℂ) (S : Finset ℕ) (a : ℕ → ℂ) (ℓ : ℕ)
    (M : ℝ) : Prop := ∀ u, (u = ℓ ∨ u = previous ℓ) → ∀ d ≤ u,
      Bound μ B (leftRow S u d) (leftWeight a u d) M

def RightRows (μ : Measure Ω) (B : Ω → ℕ → ℂ) (T : Finset ℕ) (b : ℕ → ℂ) (j : ℕ)
    (D : ℝ) : Prop := ∀ u, (u = j ∨ u = j+1) → Bound μ B (up T u) (upC b u) D

set_option maxHeartbeats 500000 in
theorem whole_block (hB : onRay B t) (hB' : onRay B' t)
    (ht : ∀ i, |t i| ≤ r7Radius (1/4))
    (hS : ∀ n ∈ S, 0 < n) (hT : ∀ n ∈ T, 0 < n) (hk : k = j+ℓ+w+2)
    (hL : LeftRows μ B S a ℓ M) (hR : RightRows μ B' T b j D)
    {K : Ω → ℂ} (hm : AEStronglyMeasurable (paired B B' S T a b k 0 0 K) μ)
    {W : ℝ} (hW : 0 ≤ W) (hK : ∀ᵐ i ∂μ, ‖K i‖ ≤ W) :
    Integrable (paired B B' S T a b k 0 0 K) μ ∧
      (∫ i, ‖paired B B' S T a b k 0 0 K i‖ ∂μ) ≤
        W * shiftCost ℓ w * (Real.sqrt M * Real.sqrt D) := by
  have hM := Paid.nn (f:=packet B (leftRow S ℓ 0) (leftWeight a ℓ 0) 0) (μ:=μ) (M:=M)
    (hL _ (Or.inl rfl) 0 (Nat.zero_le _))
  have hx := paid_left hB hS (hL ℓ (Or.inl rfl))
  have hy := paid_left hB hS (hL _ (Or.inr rfl))
  have hm' : ((previous ℓ:ℝ)+1)^2 * M ≤ ((ℓ:ℝ)+1)^2 * M := by
    unfold previous
    gcongr
    omega
  obtain ⟨hi₁,hq₁⟩ := energy_paid hx (hy.mono hm')
  obtain ⟨hi₂,hq₂⟩ := energy_paid (paid_right (hR _ (Or.inl rfl)))
    (paid_right (hR _ (Or.inr rfl)))
  have hs := satakeCost_pos (w+1)
  have h := integrated_majorant hi₁ hi₂ (fun i => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun i => add_nonneg (sq_nonneg _) (sq_nonneg _)) hq₁ hq₂
    (by positivity : 0 ≤ W * (4 * satakeCost (w+1))) hm
  have hb : ∀ᵐ i ∂μ, ‖paired B B' S T a b k 0 0 K i‖ ≤ W * (4 * satakeCost (w+1)) *
      (Real.sqrt (leftEnergy B t S a ℓ i) * Real.sqrt (rightEnergy B' T b j i)) := by
    filter_upwards [hK] with i hi
    simp only [paired,Nat.add_zero,norm_mul,norm_star]
    rw [mul_assoc W]
    exact mul_le_mul hi (whole_le hB' ht hT hk B S a b i) (by positivity) hW
  obtain ⟨hi,hq⟩ := h hb
  refine ⟨hi,hq.trans_eq ?_⟩
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  unfold shiftCost
  linear_combination (norm:=ring) W * (4*satakeCost (w+1)) * ((ℓ:ℝ)+1) * Real.sqrt M *
    Real.sqrt D * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R16GramCoarse

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open Filter Set MeasureTheory BilateralLocal BilateralLocal.Petersson R15Gram
open scoped UpperHalfPlane MatrixGroups Pointwise Classical ENNReal
noncomputable section

variable {s : ℍ → ℂ} {a b : ℝ}

theorem strip_mass (ha : 0 < a) (hs : Continuous s) (hb : Supported s a b) :
    Integrable (fun z => ‖R13Mass.cuspStrip.indicator s z‖^2) ∧
    (∫ z, ‖R13Mass.cuspStrip.indicator s z‖^2) = ∫ z in R13Mass.cuspStrip, ‖s z‖^2 := by
  have hc : IsCompact (box (Icc 0 1) (Icc a b)) :=
    box_compact isCompact_Icc isCompact_Icc (fun _ hy => ha.trans_le hy.1)
  have hi : IntegrableOn (fun z => ‖s z‖^2) (slab a b) :=
    ((hs.norm.pow 2).continuousOn.integrableOn_compact hc).mono_set
      (fun _ hz => ⟨Ico_subset_Icc_self hz.1,hz.2⟩)
  have he : (fun z => ‖R13Mass.cuspStrip.indicator s z‖^2) =
      (slab a b).indicator (fun z => ‖s z‖^2) := by
    funext z
    by_cases hz : z ∈ R13Mass.cuspStrip
    · by_cases hy : z.im ∈ Icc a b
      · simp only [indicator_of_mem hz,indicator_of_mem (show z ∈ slab a b from ⟨hz,hy⟩)]
      · have hu : z ∉ slab a b := fun h => hy h.2
        simp [hz,hb z hy,hu]
    · have hu : z ∉ slab a b := fun h => hz h.1
      simp [hz,hu]
  refine ⟨he.symm ▸ hi.integrable_indicator (slab_meas a b),?_⟩
  rw [←integral_indicator strip_meas]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ R13Mass.cuspStrip <;> simp [hz]

theorem orbit_coarse (N : ℕ) [NeZero N] (ha : 0 < a) (hs : Continuous s) (hb : Supported s a b) :
    (∫ z, orbit N s z^2 ∂levelMeasure N) ≤
      (2+4/((N:ℝ)*a)) * ∫ z in R13Mass.cuspStrip, ‖s z‖^2 := by
  let F := fun z => (‖R13Mass.cuspStrip.indicator s z‖:ℂ)
  have hm : Measurable F := Complex.measurable_ofReal.comp (hs.measurable.indicator strip_meas).norm
  have hv : ∀ z ∉ peterssonHighStrip a, F z = 0 := by
    intro z hz
    simp only [F,hb.strip z hz,norm_zero,Complex.ofReal_zero]
  have he (z : ℍ) : ‖periodize N F z‖^2 = orbit N s z^2 := by
    have heq : periodize N F z = (orbit N s z:ℂ) := by
      rw [orbit,Complex.ofReal_tsum]
      rfl
    rw [heq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hf (z : ℍ) : ‖F z‖^2 = ‖R13Mass.cuspStrip.indicator s z‖^2 := by simp [F]
  have h := periodize_mass N ha hm hv
  simp_rw [he,hf] at h
  obtain ⟨hi,hj⟩ := strip_mass ha hs hb
  rw [←ofReal_integral_eq_lintegral_ofReal (orbit_integrable N ha hs hb)
      (Eventually.of_forall fun _ => sq_nonneg _),
    ←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),hj,
    ←ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun _ => sq_nonneg _))).mp h

theorem positive_coarse (N : ℕ) [NeZero N] {ε : ℤ} (hε : ε ≠ 0) (U : ℝ)
    {d J : ℝ} (hd : 0<d) (hJ : 0<J) {S : Finset ℕ}
    (h : ∀ n∈S,J/2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*J) (c : ℕ → ℂ) :
    R15Spec.positiveCost N ε (R15Spec.profile U d) S c ≤
      (2+4/((N:ℝ)*lowHeight d J)) * (18 * coeffSq S c) := by
  obtain ⟨ha,hab,hlog⟩ := broad_heights hd hJ
  have hp := (R15Spec.profile_smooth U hd).continuous
  have hv := broad_scaled U hd hJ h
  refine (orbit_coarse N ha (packet_continuous ε hp S c) (packet_supported ε hv c)).trans ?_
  exact mul_le_mul_of_nonneg_left ((packet_diagonal hε ha hab hp hv (profile_bound U d) c).trans
    (mul_le_mul_of_nonneg_right hlog (coeffSq_nonneg S c))) (by positivity)

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15SpecOp

-/
section
open Filter MeasureTheory Set
open scoped ContDiff
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
noncomputable section

variable {ε Λ : ℂ} {X A B u : ℝ} {φ K : ℝ → ℂ}

def opLoss (k : ℕ) : ℝ := 1 + (∑ n ∈ Finset.range (k+1),
  ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) * 2^i) * Real.exp 16

theorem opLoss_pos (k : ℕ) : 0 < opLoss k := by
  unfold opLoss
  positivity

theorem potential_derivs (ε : ℂ) (X : ℝ) (n : ℕ) :
    iteratedDeriv n (r7Potential ε X) = fun x => (2:ℂ)^n * r7Potential ε X x := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [iteratedDeriv_succ,h]
    funext x
    rw [((r7_potential_deriv ε X x).const_mul ((2:ℂ)^n)).deriv,pow_succ,mul_assoc]

theorem op_estimate {k n : ℕ} (hn : n+2 ≤ k) (hx : 0 ≤ X)
    (he : ‖ε‖ ≤ 1) (ha : 0 ≤ A) (hf : ContDiff ℝ ∞ φ)
    (hu : u ∈ Icc (-8:ℝ) 8) (hφ : ∀ m : ℕ, m ≤ n+2 → ‖iteratedDeriv m φ u‖ ≤ A) :
    ‖iteratedDeriv n (r7Op (r7Potential ε X) φ) u‖ ≤ opLoss k * (1+X)^2 * A := by
  let V := r7Potential ε X
  let C m := ∑ i ∈ Finset.range (m+1), ((Nat.choose m i):ℝ) * 2^i
  have ht : C n ≤ ∑ m ∈ Finset.range (k+1), C m :=
    Finset.single_le_sum (fun _ _ => by unfold C; positivity) (Finset.mem_range.mpr (by omega))
  have hv : ContDiffAt ℝ n V u := (r7_potential_smooth ε X).contDiffAt.of_le (by simp)
  have hg := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2
  have h₀ : ‖iteratedDeriv n (deriv (deriv φ)) u‖ ≤ A := by
    rw [← iteratedDeriv_succ',← iteratedDeriv_succ']
    exact hφ _ le_rfl
  have h₁ : ‖iteratedDeriv n (V*φ) u‖ ≤ C n * (Real.exp 16 * (1+X)^2 * A) := by
    rw [iteratedDeriv_mul hv (hf.contDiffAt.of_le (by simp))]
    unfold C
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [norm_mul,norm_mul,Complex.norm_natCast,show iteratedDeriv i V = _ from potential_derivs _ _ _,
      norm_mul,norm_pow,Complex.norm_ofNat]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (r7_potential_bound he hx hu) (by positivity)) (by positivity))
      (hφ (n-i) (by omega)) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  erw [r7Op,iteratedDeriv_add (hg.contDiffAt.of_le (by simp)) (hv.mul (hf.contDiffAt.of_le (by simp)))]
  refine (norm_add_le _ _).trans ((add_le_add h₀ h₁).trans ?_)
  have h₂ : 1 ≤ (1+X)^2 := one_le_pow₀ (by linarith)
  have h₃ := add_le_add (le_mul_of_one_le_left ha h₂)
    (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ Real.exp 16 * (1+X)^2 * A))
  exact h₃.trans_eq (by unfold opLoss C; ring)

theorem kernel_power {k n : ℕ} (hn : 2*n ≤ k)
    (hx : 0 ≤ X) (he : ‖ε‖ ≤ 1) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ContDiff ℝ ∞ φ) (hs : Function.support φ ⊆ Icc (-8:ℝ) 8)
    (hφ : ∀ u ∈ Icc (-8:ℝ) 8, ∀ m : ℕ, m ≤ 2*n → ‖iteratedDeriv m φ u‖ ≤ A)
    (hg : ContDiff ℝ 2 K) (heq : r7Op (r7Potential ε X) K = fun u => Λ*K u)
    (hk : ∀ u ∈ Icc (-8:ℝ) 8, ‖K u‖ ≤ B) :
    ‖Λ‖^n * ‖∫ u : ℝ, φ u * K u‖ ≤
      16 * opLoss k ^ n * (1+X)^(2*n) * A * B := by
  induction n generalizing φ A with
  | zero =>
    simp only [pow_zero,mul_zero,mul_one,one_mul]
    exact r7_integral_norm hs ha (fun u hu => by simpa using hφ u hu 0 (by simp)) hk
  | succ n ih =>
    have hop := r7_op_smooth (r7_potential_smooth ε X) hf
    have hsup := r7_op_support (r7Potential ε X) hs
    have hsc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
    have h := ih (by omega) (A:=opLoss k * (1+X)^2*A) (by have := opLoss_pos k; positivity)
      hop hsup (fun u hu m hm => op_estimate (by omega) hx he ha hf hu
        (fun i hi => hφ u hu i (by omega)))
    rw [pow_succ,mul_assoc,← norm_mul,
      r7_kernel_transfer hf hsc hg (r7_potential_smooth ε X).continuous heq]
    exact h.trans_eq (by rw [pow_succ,Nat.mul_succ,pow_add];ring)

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R15SpecDecay

-/
section
open Filter MeasureTheory Set
open scoped ContDiff
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
noncomputable section

variable {j : ℕ} {Λ : ℂ} {X A B : ℝ} {φ K : ℝ → ℂ}

def loss (n : ℕ) := 16*(2^(4*n+7) + opLoss (2*n+4)^(n+2)*16^(n+2))

theorem loss_pos (n : ℕ) : 0 < loss n := by
  have := opLoss_pos (2*n+4)
  unfold loss
  positivity

theorem freq (n : ℕ) (h : (2:ℝ)^(4*j) ≤ 16*‖Λ‖) :
    ((j:ℝ)+1)*((2:ℝ)^j)^(4*n+7) ≤ 16^(n+2)*‖Λ‖^(n+2) := by
  have hj : (j:ℝ)+1 ≤ (2:ℝ)^j := by exact_mod_cast (Nat.lt_two_pow_self (n:=j))
  refine (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ ((2:ℝ)^j)^(4*n+7))).trans ?_
  rw [← pow_succ',← mul_pow]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) h (n+2))
  rw [← pow_mul,← pow_mul]
  congr 1
  ring

set_option maxHeartbeats 550000 in
theorem kernel_decay (n : ℕ) (hx : 0 ≤ X) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ContDiff ℝ ∞ φ) (hs : Function.support φ ⊆ Icc (-8:ℝ) 8)
    (hφ : ∀ u ∈ Icc (-8:ℝ) 8, ∀ m : ℕ, m ≤ 2*n+4 → ‖iteratedDeriv m φ u‖ ≤ A)
    (hk : R7LogKernel j X B K) :
    ‖∫ u : ℝ, φ u * K u‖ ≤ loss n * A * B * (1+X)^(2*n+4) / ((2:ℝ)^j)^(4*n+7) := by
  rw [le_div_iff₀ (by positivity)]
  have hp := opLoss_pos (2*n+4)
  have hLoss := loss_pos n
  rcases hk with ⟨hj,hk⟩|⟨ε,Λ,he,hlam,hg,heq,hk⟩
  · have hφ' (u : ℝ) (hu : u ∈ Icc (-8:ℝ) 8) : ‖φ u‖ ≤ A :=
      by simpa using hφ _ hu 0 (by omega)
    have h₂ : ((2:ℝ)^j)^(4*n+7) ≤ 2^(4*n+7) := by
      apply pow_le_pow_left₀ (by positivity)
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans_eq (pow_one _)
    have h₁ : 16*(2:ℝ)^(4*n+7) ≤ loss n :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    calc
      _ ≤ 16*A*(B*(1+X)^4)*2^(4*n+7) := mul_le_mul (r7_integral_norm hs ha hφ' hk) h₂
        (by positivity) (by positivity)
      _ = 16*2^(4*n+7)*A*B*(1+X)^4 := by ring
      _ ≤ _ := by gcongr <;> first | omega | linarith
  · have hP := kernel_power (k:=2*n+4) (n:=n+2) (by omega) hx he ha
      (by positivity : 0 ≤ B*((j:ℝ)+1)) hf hs (fun u hu m hm => hφ u hu m (by omega)) hg heq hk
    rw [show 2*(n+2)=2*n+4 by omega] at hP
    have hv : 0 < ‖Λ‖ := by
      have h : 0 < (2:ℝ)^(4*j) := by positivity
      linarith
    apply le_of_mul_le_mul_left _ (pow_pos hv (n+2))
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hP (by positivity : 0 ≤ ((2:ℝ)^j)^(4*n+7))).trans ?_
    have h₁ : 16*(opLoss (2*n+4)^(n+2)*16^(n+2)) ≤ loss n :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    calc
      _ = (16*opLoss (2*n+4)^(n+2)*(1+X)^(2*n+4)*A*B) * (((j:ℝ)+1)*((2:ℝ)^j)^(4*n+7)) := by ring
      _ ≤ (16*opLoss (2*n+4)^(n+2)*(1+X)^(2*n+4)*A*B) * (16^(n+2)*‖Λ‖^(n+2)) :=
        mul_le_mul_of_nonneg_left (freq n hlam) (by positivity)
      _ = ‖Λ‖^(n+2) * (16*(opLoss (2*n+4)^(n+2)*16^(n+2))*A*B*(1+X)^(2*n+4)) := by ring
      _ ≤ _ := by gcongr

def majorant (n m : ℕ) (D X s : ℝ) (j : ℕ) (ξ : ℂ) :=
  D * (1+|Real.log X|) * (1+X)^(2*n+4) / ((1+‖ξ‖)^m * ((2:ℝ)^j)^(4*n+7)) *
    (max 1 ((4*Real.pi/X)^2))^s

theorem transform_decay {A : ℝ} (hA : 0 ≤ A) (L n m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ X Y : ℝ, 0 < X → ∀ (j : ℕ) (s : ℝ) (K : ℝ → ℂ),
      R7LogKernel j X (A*(1+|Real.log X|)^L * (max 1 ((4*Real.pi/X)^2))^s)
        (fun u => K (X*Real.exp u)) →
      ∀ ξ : ℂ, ‖r7Transform X Y K ξ‖ ≤
      D * (1+|Real.log X|)^L * (1+X)^(2*n+4) / ((1+‖ξ‖)^m * ((2:ℝ)^j)^(4*n+7)) *
        (max 1 ((4*Real.pi/X)^2))^s := by
  obtain ⟨C,hC,hb⟩ := r6_box_profile_uniform (2*n+4) m
  have := loss_pos n
  refine ⟨loss n*C*A,by positivity,?_⟩
  intro X Y hx j s K hk ξ
  rw [r7_transform_full hx]
  exact (kernel_decay n hx.le (A:=C/(1+‖ξ‖)^m) (by positivity) (by positivity)
    (r6_box_profile_smooth Y ξ) (r6_box_profile_support Y ξ) (fun u _ => hb Y ξ u) hk).trans_eq (by ring)

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R16SpecPlan

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {N : ℕ} [NeZero N] {S T : Finset ℕ} {a b : ℕ → ℂ}
    {M D J : ℝ} {h k j ℓ w : ℕ}

def ordinary (N : ℕ) (J : ℝ) (S : Finset ℕ) (a : ℕ → ℂ) :=
  (2+4/((N:ℝ)*lowHeight small J)) * (18*coeffSq S a)

theorem ordinary_nn (N : ℕ) (hJ : 0 < J) (S : Finset ℕ) (a : ℕ → ℂ) :
    0 ≤ ordinary N J S a := by
  have := small_pos
  have := coeffSq_nonneg S a
  unfold ordinary lowHeight
  positivity

theorem ordinary_bound (N h : ℕ) [NeZero N] (hJ : 0 < J)
    (hS : ∀ n ∈ S, J/2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*J) (a : ℕ → ℂ) :
    Dominates N h S a (ordinary N J S a) := by
  intro ε he U d _ hd _
  have he' : ε ≠ 0 := by intro hz; simp [hz] at he
  refine (R15.positive_coarse N he' U (small_pos.trans_le hd) hJ hS a).trans ?_
  have := small_pos
  have := coeffSq_nonneg S a
  unfold ordinary lowHeight
  have hN := NeZero.pos N
  gcongr

omit [NeZero N] in
theorem Dominates.min (h₁ : Dominates N h S a M) (h₂ : Dominates N h S a D) :
    Dominates N h S a (min M D) := by
  intro ε he U d hu hd hd'
  exact le_min (h₁ _ he _ _ hu hd hd') (h₂ _ he _ _ hu hd hd')

theorem Dominates.prefer (h₁ : Dominates N h S a M) (hJ : 0 < J)
    (hS : ∀ n ∈ S, J/2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*J) :
    Dominates N h S a (Min.min M (R15Spec.ordinary N J S a)) :=
  h₁.min (ordinary_bound N h hJ hS a)

omit [NeZero N] in
theorem Dominates.nn (h₁ : Dominates N h S a M) : 0 ≤ M := by
  have hh := h₁ 1 (by norm_num) 0 small (by simp) le_rfl
    (by linarith [small_le_one,lowCenter_ge, Nat.cast_nonneg (α:=ℝ) h])
  exact (integral_nonneg fun _ => sq_nonneg _).trans hh

def Plan (N h ℓ j : ℕ) (S T : Finset ℕ) (a b : ℕ → ℂ) (M D : ℝ) : Prop :=
  (∀ u : ℕ, u = ℓ ∨ u = ℓ-1 → ∀ d ≤ u,
    Dominates N (2^(2*h)) (up (down S d) (u-d)) (upC (downC a d) (u-d)) M) ∧
  (∀ u : ℕ, u = j ∨ u = j+1 → Dominates N (2^(2*h)) (up T u) (upC b u) D)

omit [NeZero N] in
theorem Plan.mono (p : Plan N h ℓ j S T a b M D) {M' D' : ℝ} (hm : M ≤ M') (hd : D ≤ D') :
    Plan N h ℓ j S T a b M' D' :=
  ⟨fun u hu d hd' => (p.1 u hu d hd').mono hm,fun u hu => (p.2 u hu).mono hd⟩

omit [NeZero N] in
theorem Plan.nn (p : Plan N h ℓ j S T a b M D) : 0 ≤ M ∧ 0 ≤ D :=
  ⟨(p.1 ℓ (Or.inl rfl) _ (Nat.zero_le _)).nn,(p.2 j (Or.inl rfl)).nn⟩

variable {r s : ℕ} [NeZero (r*s)] {ε : ℤ} {A : ℝ} {L : ℕ} {P : R7Resolution r s ε A L}

def bandCost (h : ℕ) := priceConstant * ((2:ℝ)^(2*h))^3

theorem bandCost_pos (h : ℕ) : 0 < bandCost h := by
  have := priceConstant_pos
  unfold bandCost
  positivity

theorem Resolved.control (p : Resolved P) (he : |ε| = 1)
    (hS : ∀ n ∈ S, 0 < n) (hT : ∀ n ∈ T, 0 < n)
    (q : Plan (r*s) h ℓ j S T a b M D) :
    let _ := P.mΩ
    LeftRows (P.μd h+P.μc h) P.B S a ℓ (bandCost h * M) ∧
    RightRows (P.μd h+P.μc h) P.B' T b j (bandCost h * D) := by
  let _ := P.mΩ
  constructor
  · intro u hu d hd
    exact p.1.apply (by norm_num) q.nn.1 (up_pos (down_pos hS d) (u-d)) (q.1 u hu d hd)
  · intro u hu
    exact p.2.apply he q.nn.2 (up_pos hT u) (q.2 u hu)

theorem Resolved.pair_meas (p : Resolved P) (hS : ∀ n ∈ S, 0 < n) (hT : ∀ n ∈ T, 0 < n)
    (a b : ℕ → ℂ) (k h : ℕ) :
    let _ := P.mΩ
    ∀ K : P.Ω → ℂ, AEStronglyMeasurable K (P.μd h + P.μc h) →
      AEStronglyMeasurable (paired P.B P.B' S T a b k 0 0 K) (P.μd h + P.μc h) := by
  let _ := P.mΩ
  intro _ K hm
  have hf := (p.1 h S hS a).1.aestronglyMeasurable
  have hg := (p.2 h _ (up_pos hT k) (upC b k)).1.aestronglyMeasurable
  rw [up_packet] at hg
  exact hm.mul (hf.mul (continuous_star.comp_aestronglyMeasurable hg))

theorem Resolved.block (p : Resolved P) (he : |ε| = 1) (ho : Odd (r*s))
    (hS : ∀ n ∈ S, 0 < n) (hT : ∀ n ∈ T, 0 < n) (hk : k = j+ℓ+w+2)
    (q : Plan (r*s) h ℓ j S T a b M D) :
    let _ := P.mΩ
    let μ := P.μd h+P.μc h
    ∀ K : P.Ω → ℂ, AEStronglyMeasurable K μ → ∀ W : ℝ, 0 ≤ W →
      (∀ᵐ i ∂μ, ‖K i‖ ≤ W) →
      Integrable (paired P.B P.B' S T a b k 0 0 K) μ ∧
      (∫ i, ‖paired P.B P.B' S T a b k 0 0 K i‖ ∂μ) ≤
        W * shiftCost ℓ w * (bandCost h * (Real.sqrt M * Real.sqrt D)) := by
  let _ := P.mΩ
  intro _ μ K hm W hW hK
  obtain ⟨hL,hR⟩ := p.control he hS hT q
  have h₁ := fun i => (P.modeL i).out_quarter ho
  have h₂ := fun i => (P.modeR i).out_quarter ho
  obtain ⟨hi,hq⟩ := whole_block (t:=P.t) (fun i => (h₁ i).2) (fun i => (h₂ i).2)
    (fun i => (h₁ i).1) hS hT hk hL hR (p.pair_meas hS hT a b k h K hm) hW hK
  refine ⟨hi,hq.trans_eq ?_⟩
  rw [Real.sqrt_mul (bandCost_pos h).le,Real.sqrt_mul (bandCost_pos h).le,
    mul_mul_mul_comm (Real.sqrt (bandCost h)),←sq,Real.sq_sqrt (bandCost_pos h).le]

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R16SpecTotal

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {r s : ℕ} [NeZero (r*s)] {ε : ℤ} {A : ℝ} {L : ℕ} {P : R7Resolution r s ε A L}
    {S T : Finset ℕ} {a b : ℕ → ℂ}
    {M D X C : ℝ} {h k j ℓ w n m : ℕ}

def allowance (n m h : ℕ) (ξ : ℂ) : ℝ := (1+‖ξ‖)^m * ((2:ℝ)^h)^(4*n)

theorem allowance_ge (n m h : ℕ) (ξ : ℂ) : 1 ≤ allowance n m h ξ :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) (one_le_pow₀ (one_le_pow₀ (by norm_num)))

def Decay (A : ℝ) (L n m : ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ X Y : ℝ, 0 < X → ∀ (h : ℕ) (s : ℝ) (K : ℝ → ℂ),
      R7LogKernel h X (A*(1+|Real.log X|)^L * (max 1 ((4*Real.pi/X)^2))^s)
        (fun u => K (X*Real.exp u)) →
      ∀ ξ : ℂ, ‖r7Transform X Y K ξ‖ ≤
      C * (1+|Real.log X|)^L * (1+X)^(2*n+4) / ((1+‖ξ‖)^(m+4) * ((2:ℝ)^h)^(4*n+7)) *
        (max 1 ((4*Real.pi/X)^2))^s

theorem decay (hA : 0 ≤ A) (L n m : ℕ) : ∃ C : ℝ, Decay A L n m C :=
  transform_decay hA L n (m+4)

def kernelFee (C X : ℝ) (L n : ℕ) : ℝ :=
  C * (1+|Real.log X|)^L * (1+X)^(2*n+4) * (max 1 ((4*Real.pi/X)^2))^(1/4:ℝ)

def fee (C X : ℝ) (L n ℓ w : ℕ) (M D : ℝ) : ℝ :=
  kernelFee C X L n * shiftCost ℓ w * (priceConstant * (Real.sqrt M * Real.sqrt D)) * 2

def weight (C X : ℝ) (L n m h : ℕ) (ξ : ℂ) : ℝ :=
  C * (1+|Real.log X|)^L * (1+X)^(2*n+4) / ((1+‖ξ‖)^(m+4) * ((2:ℝ)^h)^(4*n+7)) *
    (max 1 ((4*Real.pi/X)^2))^(1/4:ℝ)

theorem Decay.kernel (c : Decay A L n m C) (ha : ∀ i, P.a i ≤ 1/4)
    (hX : 0 < X) (Y : ℝ) (ξ : ℂ) (h : ℕ) :
    let _ := P.mΩ
    ∀ᵐ i ∂(P.μd h + P.μc h), ‖r7Transform X Y (P.K i) ξ‖ ≤ weight C X L n m h ξ := by
  let _ := P.mΩ
  have := c.1
  filter_upwards [P.kernel h X hX] with i hi
  exact (c.2 X Y hX h (P.a i) _ hi ξ).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (ha i))
      (by positivity))

set_option maxHeartbeats 450000 in
theorem weight_identity (C X M D : ℝ) (L n m h ℓ w : ℕ) (ξ : ℂ) :
    weight C X L n m h ξ * shiftCost ℓ w *
      (bandCost h * (Real.sqrt (allowance n m h ξ*M) * Real.sqrt (allowance n m h ξ*D))) =
    (kernelFee C X L n * shiftCost ℓ w * (priceConstant * (Real.sqrt M * Real.sqrt D)) *
      r7FourierWeight ξ) * (1/2)^h := by
  have hh := zero_le_one.trans (allowance_ge n m h ξ)
  rw [Real.sqrt_mul hh,Real.sqrt_mul hh,mul_mul_mul_comm (Real.sqrt (allowance n m h ξ)),
    ←sq,Real.sq_sqrt hh]
  unfold weight allowance bandCost kernelFee r7FourierWeight
  rw [pow_add _ m 4,pow_add _ (4*n) 7,mul_comm 2 h,pow_mul (2:ℝ) h 2,div_pow (1:ℝ) 2 h,one_pow]
  field_simp
  <;> ring

def Budget (N ℓ j n m : ℕ) (S T : Finset ℕ) (a b : ℕ → ℂ) (M D : ℝ) (ξ : ℂ) : Prop :=
  ∀ h : ℕ, Plan N h ℓ j S T a b (allowance n m h ξ*M) (allowance n m h ξ*D)

theorem Resolved.total (p : Resolved P) (ha : ∀ i, P.a i ≤ 1/4)
    (he : |ε| = 1) (ho : Odd (r*s))
    (hS : ∀ z ∈ S, 0 < z) (hT : ∀ z ∈ T, 0 < z) (hk : k = j+ℓ+w+2)
    (c : Decay A L n m C) (hX : 0 < X) (Y : ℝ) (ξ : ℂ)
    (q : Budget (r*s) ℓ j n m S T a b M D ξ) :
    let _ := P.mΩ
    let μ := Measure.sum (fun h => P.μd h+P.μc h)
    let K := fun i => r7Transform X Y (P.K i) ξ
    Integrable (paired P.B P.B' S T a b k 0 0 K) μ ∧
    (∫ i, ‖paired P.B P.B' S T a b k 0 0 K i‖ ∂μ) ≤
      fee C X L n ℓ w M D * r7FourierWeight ξ := by
  let _ := P.mΩ
  have hC := c.1
  have hm := (r7_trace_profile P (Nat.pos_of_mul_pos_right ho.pos) hX Y ξ).1
  have hb := fun h => p.block he ho hS hT hk (q h) _ (hm h) _
    (by unfold weight; positivity : 0 ≤ weight C X L n m h ξ) (c.kernel ha hX Y ξ h)
  simp_rw [weight_identity] at hb
  obtain ⟨hi,hq⟩ := integral_norm_dyadic hb
  exact ⟨hi,hq.trans_eq (by unfold fee;ring)⟩

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R16SpecGeometric

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {r s : ℕ} [NeZero (r*s)] {ε : ℤ} {A : ℝ} {L : ℕ} {P : R7Resolution r s ε A L}
    {S T : Finset ℕ} {a b : ℕ → ℂ}
    {M D X C : ℝ} {h k j ℓ w n m : ℕ}

theorem Budget.singleton (N n m : ℕ) [NeZero N] (ξ : ℂ) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) :
    ∃ M D : ℝ, Budget N 0 0 n m {x} {y} (fun _ => 1) (fun _ => 1) M D ξ := by
  let c : ℕ → ℂ := fun _ => 1
  let U := ordinary N x {x} c
  let V := ordinary N y {y} c
  let W := ordinary N (2*y) {2*y} c
  have hx' : (0:ℝ) < x := by positivity
  have hy' : (0:ℝ) < y := by positivity
  have hu : 0 ≤ U := ordinary_nn _ hx' _ _
  have hv : 0 ≤ V := ordinary_nn _ hy' _ _
  have hw : 0 ≤ W := ordinary_nn _ (by positivity) _ _
  have ho {l : ℕ} (hl : 0 < l) (z : ℕ) : Dominates N z {l} c (ordinary N l {l} c) := by
    refine ordinary_bound N z (by positivity) ?_ _
    intro i hi
    obtain rfl := mem_singleton.mp hi
    constructor <;> linarith [(Nat.cast_pos (α:=ℝ)).mpr hl]
  refine ⟨U,V+W,fun i => ?_⟩
  apply Plan.mono (M:=U) (D:=V+W) _ (le_mul_of_one_le_left hu (allowance_ge n m i ξ))
    (le_mul_of_one_le_left (add_nonneg hv hw) (allowance_ge n m i ξ))
  constructor
  · intro u hu d hd
    obtain rfl : u = 0 := by omega
    obtain rfl : d = 0 := by omega
    simpa [up,down,upC,downC,c,U] using! ho hx (2^(2*i))
  · intro u hh
    rcases hh with rfl|rfl
    · simpa [up,upC,c] using! (ho hy (2^(2*i))).mono (le_add_of_nonneg_right hw)
    · have hh := ho (show 0 < 2*y by positivity) (2^(2*i))
      push_cast at hh
      simpa [up,upC,c] using! hh.mono (le_add_of_nonneg_left hv)

theorem Resolved.entry (p : Resolved P) (ha : ∀ i, P.a i ≤ 1/4)
    (he : |ε| = 1) (ho : Odd (r*s))
    (hk : 2 ≤ k) (c : Decay A L n m C) (hX : 0 < X) (Y : ℝ) (ξ : ℂ)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    let _ := P.mΩ
    let μ := Measure.sum (fun h => P.μd h+P.μc h)
    let K := fun i => r7Transform X Y (P.K i) ξ
    Integrable (atom P.B P.B' K x (2^k*y)) μ := by
  let _ := P.mΩ
  obtain ⟨M,D,q⟩ := Budget.singleton (r*s) n m ξ hx hy
  have hi := (p.total ha he ho (by simpa using hx : ∀ z ∈ ({x}:Finset ℕ),0<z)
    (by simpa using hy : ∀ z ∈ ({y}:Finset ℕ),0<z)
    (by omega : k = 0+0+(k-2)+2) c hX Y ξ q).1
  rwa [pair_atom] at hi

def bilinear (r s : ℕ) (ε : ℤ) (X Y : ℝ) (k : ℕ) (S T : Finset ℕ) (a b : ℕ → ℂ) (ξ : ℂ) :=
  ∑ u ∈ S, ∑ v ∈ T, a u * star (b v) * geom r s ε (r7ProfileFourier X Y ξ) u (2^k*v)

theorem Resolved.geom (p : Resolved P) (ha : ∀ i, P.a i ≤ 1/4)
    (he : |ε| = 1) (ho : Odd (r*s))
    (hS : ∀ z ∈ S, 0 < z) (hT : ∀ z ∈ T, 0 < z) (hk : k = j+ℓ+w+2)
    (c : Decay A L n m C) (hX : 0 < X) (Y : ℝ) (ξ : ℂ)
    (q : Budget (r*s) ℓ j n m S T a b M D ξ) :
    ‖bilinear r s ε X Y k S T a b ξ‖ ≤ fee C X L n ℓ w M D * r7FourierWeight ξ := by
  let _ := P.mΩ
  have h := (p.total ha he ho hS hT hk c hX Y ξ q).2
  have hf := (r7_trace_profile P (Nat.pos_of_mul_pos_right ho.pos) hX Y ξ).2
  refine le_trans ?_ ((norm_integral_le_integral_norm _).trans h)
  rw [integrate_paired a b k (fun u hu v hv =>
    p.entry ha he ho (by omega : 2 ≤ k) c hX Y ξ (hS u hu) (hT v hv))]
  exact le_of_eq (congrArg norm (sum_congr rfl fun u hu => sum_congr rfl fun v hv => by
    rw [hf u (2^k*v) (hS u hu) (Nat.mul_pos (by positivity) (hT v hv))]))

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R16SpecPhysical

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

open scoped ContDiff FourierTransform SchwartzMap

variable {U V : ℝ} {S T : Finset ℕ}

def Broad (S : Finset ℕ) (U : ℝ) : Prop :=
  0 < U ∧ ∀ m ∈ S, U/2 ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*U

theorem Broad.pos (h : Broad S U) : ∀ m ∈ S, 0 < m :=
  fun m hm => Nat.cast_pos (α:=ℝ) |>.mp ((half_pos h.1).trans_le (h.2 m hm).1)

theorem Broad.coord (h : Broad S U) {m : ℕ} (hm : m ∈ S) :
    |Real.log (m/U)/2| ≤ 1 := by
  have hx := h.1
  have hm' := h.pos m hm
  obtain ⟨h₁,h₂⟩ := h.2 m hm
  have hu := (div_le_iff₀ hx).mpr h₂
  have hl : U/m ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hh := Real.log_le_sub_one_of_pos (show 0 < U/m by positivity)
  rw [←inv_div,Real.log_inv] at hh
  rw [←inv_div] at hl
  have hv := Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)/U by positivity)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Broad.cutoff (h : Broad S U) (h' : Broad T V) {m n : ℕ} (hm : m ∈ S) (hn : n ∈ T) :
    BilateralLocal.cutoff (leftCoord U m - rightCoord V n) = 1 := by
  apply BilateralLocal.cutoff.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [coord_re,coord_im]
  change _ ≤ (2:ℝ)
  linarith [h.coord hm,h'.coord hn]

theorem left_phase (U : ℝ) (m : ℕ) (ξ : ℂ) :
    phase ξ (leftCoord U m) = spectralPhase (Real.pi*ξ.re) (Real.log (m/U)) := by
  rw [phase,spectralPhase,real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  congr 1
  change ((2 * Real.pi * (leftCoord U m * (starRingEnd ℂ) ξ).re:ℝ):ℂ) * Complex.I = _
  simp only [leftCoord,Complex.mul_re,Complex.conj_re,zero_mul,sub_zero]
  push_cast
  ring

theorem right_phase (V : ℝ) (n : ℕ) (ξ : ℂ) :
    phase ξ (rightCoord V n) = spectralPhase (-Real.pi*ξ.im) (Real.log (n/V)) := by
  rw [phase,spectralPhase,real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  congr 1
  change ((2 * Real.pi * (rightCoord V n * (starRingEnd ℂ) ξ).re:ℝ):ℂ) * Complex.I = _
  simp only [rightCoord,Complex.mul_re,Complex.conj_im,zero_mul,zero_sub]
  push_cast
  ring

def twist (a : ℕ → ℂ) (J x : ℝ) : ℕ → ℂ := fun n =>
  a n * spectralPhase x (Real.log (n/J))

variable {ρ σ z e C N k : ℕ} {t τ : ℤ}

set_option maxHeartbeats 500000 in
theorem broad_entry (he : 0 < e) (hρ : 0 < ρ) (hσ : 0 < σ) (hC : 0 < C)
    (hN : 0 < N) (hz : 0 < z) (hS : Broad S U) (hT : Broad T V) (k : ℕ) (t τ : ℤ)
    {m n : ℕ} (hm : m ∈ S) (hn : n ∈ T) :
    let X := xScale ρ σ k C U V
    let Y := dualScale τ e σ C N U
    let g := fun ξ : ℂ => phase ξ (leftCoord U m) * star (phase ξ (rightCoord V n)) *
      geom ρ (z*σ) (τ*t) (r7ProfileFourier X Y ξ) m (2^k*n)
    Integrable g volume ∧
    r3Entry ρ (z*σ) t τ (2^k) (r3Divided (Finset.Icc C (2*C)) z)
      (r3GeoWeight e (z*σ) (fun c => r5CW ((c:ℝ)/((C:ℝ)/z))) r5DispersionSchwartzTest N τ)
      m n = ∫ ξ, g ξ := by
  let g := 𝓕 r5DispersionSchwartzTest
  let X := xScale ρ σ k C U V
  let Y := dualScale τ e σ C N U
  let f := BilateralLocal.profile r6_CW_complex (g.smooth ⊤) Y X
  have hX := xScale_pos hρ hσ k (Nat.cast_pos.mpr hC) hS.1 hT.1
  have hφ : ∀ x : ℝ, (r5CW x:ℂ) ≠ 0 → 1 ≤ x ∧ x ≤ 2 :=
    fun x h => r5_CW_support (by simpa using h)
  have hd := profile_lower r6_CW_complex (g.smooth ⊤) zero_lt_one (by norm_num) hX hφ Y
  have h := schwartz_separation hρ (Nat.mul_pos hz hσ)
    (by positivity : 0 < Real.exp (-6)/2*xScale ρ σ k C U V) (τ*t) m (2^k*n)
    (leftCoord U m) (rightCoord V n) f hd
  refine ⟨h.2.1,Eq.trans ?_ h.2.2⟩
  rw [r3_entry_tsum]
  have hscale : xScale ρ (z*σ) k ((C:ℝ)/z) U V = X ∧
      dualScale τ e (z*σ) ((C:ℝ)/z) N U = Y := by
    unfold X Y xScale dualScale
    push_cast
    constructor <;> congr 1 <;> field_simp
  refine tsum_congr fun c => ?_
  have hm' := hS.pos _ hm
  have hn' := hT.pos _ hn
  have hx := coord_scale hρ (Nat.mul_pos hz hσ) k c (by positivity : 0 < (C:ℝ)/z)
    hS.1 hT.1 hm' hn'
  have hh := dual_exact τ he (Nat.mul_pos hz hσ) (by positivity : 0 < (C:ℝ)/z)
    (Nat.cast_pos.mpr hN) hS.1 _ _ hm' (coord_re U V m n) c hx
  rw [hscale.1] at hx
  rw [hscale.1,hscale.2] at hh
  unfold f
  rw [BilateralLocal.profile_eq,rawProfile,hS.cutoff hT hm hn,one_smul,hh,hx]
  by_cases hc : c ∈ r3Divided (Finset.Icc C (2*C)) z
  · rw [ite_eq_left hc]
    simp only [r3GeoWeight,r3Transformed,g,SchwartzMap.fourier_coe]
  · rw [ite_eq_right hc,r6_complete_support hC hz _ hc]
    simp

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R16SpecApply

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {U V : ℝ} {S T : Finset ℕ}
    {ρ σ z e C N k : ℕ} {t τ : ℤ}

theorem broad_inversion (he : 0 < e) (hρ : 0 < ρ) (hσ : 0 < σ) (hC : 0 < C)
    (hN : 0 < N) (hz : 0 < z) (hS : Broad S U) (hT : Broad T V) (k : ℕ) (t τ : ℤ)
    (a b : ℕ → ℂ) :
    let X := xScale ρ σ k C U V
    let Y := dualScale τ e σ C N U
    let g := fun ξ : ℂ => bilinear ρ (z*σ) (τ*t) X Y k S T
      (twist a U (Real.pi*ξ.re)) (twist b V (-Real.pi*ξ.im)) ξ
    Integrable g volume ∧
    r6CompleteBox (2^k) ρ σ e N C z t τ S T a b = ∫ ξ, g ξ := by
  intro X Y g
  let f := fun m n (ξ : ℂ) => a m * star (b n) *
    (phase ξ (leftCoord U m) * star (phase ξ (rightCoord V n)) *
      geom ρ (z*σ) (τ*t) (r7ProfileFourier X Y ξ) m (2^k*n))
  have hb := fun m hm n hn => broad_entry he hρ hσ hC hN hz hS hT k t τ (m:=m) (n:=n) hm hn
  have hg : g = fun ξ => ∑ m ∈ S, ∑ n ∈ T, f m n ξ := by
    funext ξ
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    simp only [twist,f,star_mul,left_phase,right_phase]
    ring
  have hi (m : ℕ) (hm : m ∈ S) (n : ℕ) (hn : n ∈ T) : Integrable (f m n) volume :=
    (hb m hm n hn).1.const_mul _
  have hj := fun m hm => integrable_finsetSum T (hi m hm)
  rw [hg]
  refine ⟨integrable_finsetSum S hj,?_⟩
  rw [integral_finsetSum S hj]
  refine sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum T (hi m hm)]
  refine sum_congr rfl fun n hn => ?_
  unfold f
  rw [integral_const_mul]
  exact congrArg (_ * ·) (hb m hm n hn).2

def Inputs (P ℓ j n m : ℕ) (U V : ℝ) (S T : Finset ℕ) (a b : ℕ → ℂ) (M D : ℝ) : Prop :=
  ∀ ξ : ℂ, Budget P ℓ j n m S T (twist a U (Real.pi*ξ.re))
    (twist b V (-Real.pi*ξ.im)) M D ξ

def shape (n : ℕ) (X : ℝ) : ℝ :=
  (1+|Real.log X|) * (1+X)^(2*n+4) * (max 1 ((4*Real.pi/X)^2))^(1/4:ℝ)

theorem shape_nn (n : ℕ) {X : ℝ} (hX : 0 < X) : 0 ≤ shape n X := by
  unfold shape
  positivity

set_option maxHeartbeats 950000 in
theorem physical (n m : ℕ) :
    ∃ Q : ℝ, 1 ≤ Q ∧
      ∀ {ρ σ z e C N k j ℓ w : ℕ} {t τ : ℤ} {S T : Finset ℕ}
        {U V M D : ℝ} {a b : ℕ → ℂ},
      Odd ρ → Odd (z*σ) → ρ.Coprime (z*σ) → |τ*t| = 1 →
      0 < e → 0 < C → 0 < N → Broad S U → Broad T V → k = j+ℓ+w+2 →
      Inputs (ρ*(z*σ)) ℓ j n m U V S T a b M D →
      ‖r6CompleteBox (2^k) ρ σ e N C z t τ S T a b‖ ≤
        Q * shape n (xScale ρ σ k C U V) * shiftCost ℓ w * (Real.sqrt M * Real.sqrt D) := by
  obtain ⟨A,hA,hh⟩ := resolution
  obtain ⟨R,hR⟩ := decay hA 1 n m
  let Q := R*priceConstant*2*(∫ ξ, r7FourierWeight ξ)
  refine ⟨max 1 Q,le_max_left _ _,?_⟩
  intro ρ σ z e C N k j ℓ w t τ S T U V M D a b hρ hs hc hτ he hC hN hS hT hk q
  have ho := hρ.mul hs
  have hσ := Nat.pos_of_mul_pos_left hs.pos
  have hz := Nat.pos_of_mul_pos_right hs.pos
  let _ : NeZero (ρ*(z*σ)) := ⟨ho.pos.ne'⟩
  obtain ⟨P,ha,p⟩ := hh ρ (z*σ) hρ hs hc _ hτ
  let X := xScale ρ σ k C U V
  let Y := dualScale τ e σ C N U
  have hX : 0 < X := xScale_pos hρ.pos hσ k (by positivity) hS.1 hT.1
  obtain ⟨hi,hval⟩ := broad_inversion he hρ.pos hσ hC hN hz hS hT k t τ a b
  have hbound := fun ξ => p.geom ha hτ ho hS.pos hT.pos hk hR hX Y ξ (q ξ)
  rw [hval]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hi.norm (r7_fourier_integrable.const_mul (fee R X 1 n ℓ w M D)) hbound).trans ?_)
  rw [integral_const_mul]
  have := shiftCost_pos ℓ w
  have := shape_nn n hX
  calc
    _ = Q * shape n X * shiftCost ℓ w * (Real.sqrt M * Real.sqrt D) := by
      unfold fee kernelFee shape Q
      ring
    _ ≤ _ := by
      change _ ≤ max 1 Q * shape n X * shiftCost ℓ w * (Real.sqrt M * Real.sqrt D)
      gcongr
      exact le_max_right _ _

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R16SpecRight

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

open R15

def RightInputs (P j n m : ℕ) (V : ℝ) (T : Finset ℕ) (b : ℕ → ℂ) (D : ℝ) : Prop :=
  ∀ ξ : ℂ, ∀ h u : ℕ, u = j ∨ u = j+1 → Dominates P (2^(2*h)) (up T u)
    (upC (twist b V (-Real.pi*ξ.im)) u) (allowance n m h ξ*D)

theorem twist_interior (S : Finset ℕ) (w : ℕ → ℂ) (χ ψ ζ : ℝ → ℂ)
    (ξ J B θ φ : ℝ) (α : ℤ) (j L R : ℕ) :
    upC (twist (rightNoAxes S w χ ψ ζ 0 J B θ φ α 0 L R) J ξ) j =
      rightNoAxes S w χ ψ ζ ξ J B θ φ α j L R := by
  funext n
  simp only [upC,twist,rightNoAxes,mergeFreq,rightCoeffOn,foldCoeff,pow_zero,Nat.div_one,
    sum_mul,show ∀ t, spectralPhase 0 t = 1 from fun t => by simp [spectralPhase]]
  exact sum_congr rfl fun _ _ => by ring

variable {P G L R j l τ T H n m : ℕ} {F X D B W A : ℝ} {S : Finset ℕ}

theorem rightK_le {T H : ℕ} (h : T ≤ H) : rightK T ≤ rightK H := by
  have := leftK_pos
  unfold rightK
  gcongr

theorem rightData_le (hb : RightData P G L R j l τ H F X D S) (h : T ≤ H) :
    RightData P G L R j l τ T F X D S := by
  refine { hb with tau := ?_ }
  intro i hi hh
  have hF := hb.pos
  have hX := hb.size
  have hD := zero_lt_one.trans_le hb.d1
  have hK := rightK_pos T
  have hC : 0 < rightC j F := by unfold rightC; positivity
  have hs := small_pos
  apply hb.tau i hi
  refine hh.trans ?_
  unfold rightRange lowHeight
  dsimp only
  gcongr
  exact rightK_le h

theorem right_error_nn (T j l τ P L R : ℕ) (F D ξ B W U : ℝ) :
    0 ≤ rightError T j l τ P L R F D ξ B W U := by
  have := rightK_pos T
  unfold rightError rightFee rightCharge
  positivity

theorem height_allowance {h n m : ℕ} (hn : 8 ≤ n) (hm : 6 ≤ m) (ξ : ℂ) :
    (((2^(2*h):ℕ):ℝ))^15 * (1+‖ξ‖)^6 ≤ allowance n m h ξ := by
  unfold allowance
  push_cast
  rw [mul_comm,←pow_mul,←pow_mul]
  apply mul_le_mul (pow_le_pow_right₀ (by simp) hm) _ (by positivity) (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith

theorem rightK_growth (h : 1 ≤ T) : rightK T ≤ rightK 1 * T := by
  have hp := leftK_pos
  have hu := lowCenter_ge
  have hT : 1 ≤ (T:ℝ) := by exact_mod_cast h
  unfold rightK
  push_cast
  rw [show 8*(leftK*(lowCenter+2*1))*(T:ℝ) = 8*(leftK*(lowCenter*T+2*T)) by ring]
  gcongr
  exact le_mul_of_one_le_right (by linarith) hT

theorem right_phase_growth (h : 1 ≤ T) (ξ : ℂ) :
    1+4*T+|-Real.pi*ξ.im| ≤ (1+4*(1:ℝ)+|Real.pi|)*T*(1+‖ξ‖) := by
  have hT : 1 ≤ (T:ℝ) := by exact_mod_cast h
  have hp := Real.pi_pos
  rw [abs_mul,abs_neg,abs_of_pos hp]
  have hp' : Real.pi*|ξ.im| ≤ Real.pi*T*‖ξ‖ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
      (le_mul_of_one_le_left (norm_nonneg _) hT)) hp.le
  nlinarith only [hp',hT,mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) T),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) (norm_nonneg ξ)]

set_option maxHeartbeats 400000 in
theorem right_error_growth (h : 1 ≤ T) (hF : 0 < F) (hD : 0 < D)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hA : 0 ≤ A) (j l τ P L R : ℕ) (ξ : ℂ) :
    rightError T j l τ P L R F D (-Real.pi*ξ.im) B W A ≤
      ((T:ℝ)^15 * (1+‖ξ‖)^6) * rightError 1 j l τ P L R F D Real.pi B W A := by
  have hK := rightK_pos T
  have hK₁ := rightK_pos 1
  have hC : 0 < rightC j F := by unfold rightC; positivity
  unfold rightError rightFee
  refine le_trans (b:=rightCharge (rightK 1*T) (rightC j F) D
    (A*B*((1+4*(1:ℝ)+|Real.pi|)*T*(1+‖ξ‖))^3*(1+W)^3) l τ P *
      (2*F)^2 * P.divisors.card * L.gcd R) ?_ ?_
  · unfold rightCharge
    gcongr <;> first | exact right_phase_growth h ξ | exact rightK_growth h
  · apply le_of_eq
    unfold rightCharge
    push_cast
    generalize 1+4*(1:ℝ)+|Real.pi| = a
    generalize 1+‖ξ‖ = b
    generalize 1+W = c
    generalize rightC j F+D = d
    ring

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R16GramUniform

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open R15Spec (small small_pos lowCenter_ge)
noncomputable section

variable {d J : ℝ} {e k l T τ : ℕ}

theorem left_tau (hd : small ≤ d) (hu : d ≤ lowCenter+2*T) (he : 0 < e)
    (hJ : (e:ℝ) ≤ J) (hl : J/e ≤ 2^l)
    (hτ : ∀ n : ℕ, 0<n → (n:ℝ) ≤ leftDivConst*(1+T)^2*((2^k*e:ℕ):ℝ)^2*((2:ℝ)^l)^2 →
      n.divisors.card≤τ) :
    uniformTau (2^k*e) (2^k*e) l (lowHeight d (2^k*J)) (leftK*d) ((2^k*e:ℕ):ℝ) (J/e) τ := by
  have hp := small_pos.trans_le hd
  have hJ' := (Nat.cast_pos.mpr he).trans_le hJ
  have ha : 0 < lowHeight d (2^k*J) := by unfold lowHeight;positivity
  have hK := leftDensity_pos
  have hA : 1 ≤ ((2^k*e:ℕ):ℝ) := by exact_mod_cast (show 0 < 2^k*e by positivity)
  have hD : 1 ≤ J/e := (one_le_div (Nat.cast_pos.mpr he)).mpr hJ
  have heq : 1 / lowHeight d (2^k*J) = J/e * ((2^k*e:ℕ):ℝ) / (d*leftDensity) := by
    rw [div_eq_div_iff ha.ne' (mul_pos hp hK).ne',one_mul,←left_density d hJ' he k]
    ring
  refine uniformTau_of_range ha (Nat.cast_nonneg _) (by positivity)
    (fun n hn h => hτ n hn (h.trans ?_))
  push_cast
  have h := left_divisor_arith (one_le_pow₀ (n:=l) (by norm_num : (1:ℝ)≤2)) hd hu hA hD hl
    heq.le (by positivity)
  push_cast at h
  exact h

def leftCount : ℝ := 8*leftK^2*(lowCenter+2)+3/small

theorem leftCount_pos : 0 < leftCount := by
  have hs := small_pos
  have hh : 0 < lowCenter := by linarith [lowCenter_ge]
  unfold leftCount
  positivity

theorem left_count {A D : ℝ} (hd : small ≤ d) (hu : d ≤ lowCenter+2*T)
    (hA : 0 ≤ A) (hD : 0 < D) :
    (8*(leftK*d)^2*A/D+3)/d ≤ leftCount * (1+(1+T)*A/D) := by
  have hp := small_pos.trans_le hd
  have hs := small_pos
  have hh : 0 < lowCenter := by linarith [lowCenter_ge]
  have h₁ : 3/d ≤ leftCount := (div_le_div_of_nonneg_left (by norm_num) hs hd).trans
    (le_add_of_nonneg_left (by positivity))
  have h₂ : 8*leftK^2*(lowCenter+2) ≤ leftCount := le_add_of_nonneg_right (by positivity)
  calc
    _ = 3/d + 8*leftK^2*d*A/D := by field_simp;ring
    _ ≤ leftCount + 8*leftK^2*((lowCenter+2)*(1+T))*A/D := by
      have := left_center hu
      gcongr
    _ = leftCount + 8*leftK^2*(lowCenter+2)*((1+T)*A/D) := by ring
    _ ≤ leftCount + leftCount*((1+T)*A/D) := by gcongr
    _ = _ := by rw [mul_add,mul_one]

theorem left_grids_card (l : ℕ) : ((grids l).card:ℝ) = ((l:ℝ)+1)^2 := by
  rw [grids,Finset.card_product,Finset.card_range]
  push_cast
  ring

theorem left_slope (T k : ℕ) (he : 0 < e) (hJ : 0 < J) :
    J * (1+(1+T)*((2^k*e:ℕ):ℝ)/(J/e)) = J + (1+T)*2^k*(e:ℝ)^2 := by
  push_cast
  field_simp

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16GramError

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open R15Spec (small small_pos)
noncomputable section

def leftError (P T e k l τ : ℕ) (J ξ : ℝ) : ℝ :=
  (1+4*T+|ξ|)^6 * ((l:ℝ)+1)^2 * τ * (2^k*e).divisors.card * (2^k*e).gcd P *
    ((J+(1+T)*2^k*(e:ℝ)^2)/P)

def leftFactor (C : ℝ) := 64*leftRatio^2/leftDensity*C^2*leftCount

theorem leftError_nonneg (P T e k l τ : ℕ) {J : ℝ} (hJ : 0 ≤ J) (ξ : ℝ) :
    0 ≤ leftError P T e k l τ J ξ := by
  unfold leftError
  positivity

theorem leftFactor_nonneg (C : ℝ) : 0 ≤ leftFactor C := by
  have := leftCount_pos
  have := leftDensity_pos
  unfold leftFactor
  positivity

theorem left_normalize {a b D d : ℝ} {A : ℕ}
    (ha : 0<a) (hb : b = leftRatio*a) (hD : 0<D) (hA : 0<A)
    (heq : a*D*A = d*leftDensity) (Z : ℝ) (P l τ : ℕ) :
    pay a b (leftK*d) A D (Real.sqrt b * Z) (Real.sqrt b * Z) A 1 l τ * factors a P A =
    64*leftRatio^2/leftDensity * Z^2 * ((l:ℝ)+1)^2 * τ * A.divisors.card * A.gcd P *
      ((8*(leftK*d)^2*A/D+3)/d) / P := by
  rw [left_price_exact ha hb hD hA,heq,left_grids_card,countCost]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem normalize_arith (B C J X L Y S P : ℝ) :
    B * (C*J*X^3)^2 * L * (Y*S) / P = (B*C^2*Y)*J*(X^6*L*(J*S/P)) := by
  ring

variable {d J U : ℝ} {e k l T τ P : ℕ}

theorem left_error (hd : small ≤ d) (hu : d ≤ lowCenter+2*T)
    (he : 0<e) (hJ : 0<J) (hU : |U| ≤ 4*T) (ξ C : ℝ) (k P l τ : ℕ) :
    let A := 2^k*e
    let D := J/e
    let a := lowHeight d (2^k*J)
    let b := 2*highHeight d (2^k*J)
    let Z := C * Real.sqrt b * J * (1+|U|+|ξ|)^3
    pay a b (leftK*d) A D Z Z A 1 l τ * factors a P A ≤ leftFactor C * J * leftError P T e k l τ J ξ := by
  intro A D a b Z
  have hp := small_pos.trans_le hd
  have ha : 0 < a := (broad_heights hp (show 0 < 2^k*J by positivity)).1
  have hA : 0 < A := by unfold A;positivity
  have hD : 0 < D := div_pos hJ (Nat.cast_pos.mpr he)
  have hr : b = leftRatio*a := left_ratio d (2^k*J)
  have heq : a*D*A = d*leftDensity := left_density d hJ he k
  have hZ : Z = Real.sqrt b * (C*J*(1+|U|+|ξ|)^3) := by unfold Z;ring
  rw [hZ,left_normalize ha hr hD hA heq]
  let L := ((l:ℝ)+1)^2 * τ * A.divisors.card * A.gcd P
  have hL : 0 ≤ L := by unfold L;positivity
  have hB := leftDensity_pos
  have hc := left_count hd hu (Nat.cast_nonneg A) hD
  have hcc := leftCount_pos
  have hc' : 0 ≤ (8*(leftK*d)^2*A/D+3)/d := by positivity
  calc
    _ = 64*leftRatio^2/leftDensity * (C*J*(1+|U|+|ξ|)^3)^2 * L *
      ((8*(leftK*d)^2*A/D+3)/d) / P := by simp only [L,mul_assoc]
    _ ≤ 64*leftRatio^2/leftDensity * (C*J*(1+|U|+|ξ|)^3)^2 * L *
      (leftCount*(1+(1+T)*A/D)) / P := by gcongr
    _ = leftFactor C * J * ((1+|U|+|ξ|)^6 * L * ((J + (1+T)*2^k*(e:ℝ)^2)/P)) := by
      rw [normalize_arith]
      unfold A D
      rw [left_slope T k he hJ]
      rfl
    _ ≤ leftFactor C * J * ((1+4*T+|ξ|)^6 * L * ((J + (1+T)*2^k*(e:ℝ)^2)/P)) := by
      have := leftFactor_nonneg C
      gcongr
    _ = _ := by simp only [leftError,L,A,mul_assoc]

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16GramDominates

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open R15Spec (small small_pos)
open scoped ContDiff
noncomputable section

variable {χ : ℝ → ℂ}

theorem left_cutoff_bound (hc : Continuous χ)
    (hs : ∀ x ∉ Set.Icc (1/2:ℝ) 2, χ x = 0) : ∃ B : ℝ, 1 ≤ B ∧ ∀ x, ‖χ x‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(1/2:ℝ)) (b:=2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro x
  by_cases h : x ∈ Set.Icc (1/2:ℝ) 2
  · exact (hB x h).trans (le_max_right _ _)
  · rw [hs _ h,norm_zero]
    exact zero_le_one.trans (le_max_left _ _)

def LeftTau (T e k l τ : ℕ) : Prop :=
  ∀ n : ℕ, 0<n → (n:ℝ) ≤ leftDivConst*(1+T)^2*((2^k*e:ℕ):ℝ)^2*((2:ℝ)^l)^2 →
    n.divisors.card≤τ

theorem left_dominates (hc : ContDiff ℝ ∞ χ) (hs : ∀ x ∉ Set.Icc (1/2:ℝ) 2, χ x = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {P : ℕ} [NeZero P], Odd P →
      ∀ (T e k l τ : ℕ) (J ξ : ℝ) (r : ℤ), 0 < e → e < P → (e:ℝ) ≤ J → J/e ≤ 2^l →
      LeftTau T e k l τ →
      R15Spec.Dominates P T (leftFreq k J) (leftCoeff χ ξ J r e k)
        (C*J*(1+leftError P T e k l τ J ξ)) := by
  obtain ⟨B,hB,hχ⟩ := left_cutoff_bound hc.continuous hs
  obtain ⟨M,hM,hpay⟩ := left_pay hc hs
  let C := max (54*B^2) (leftFactor M)
  have hC : 1 ≤ C := (show 1 ≤ 54*B^2 by nlinarith).trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro P hN ho T e k l τ J ξ r he hep hJ hl hτ ε hε U d hU hd hu
  have hJ₁ : 1 ≤ J := (show 1 ≤ (e:ℝ) by exact_mod_cast he).trans hJ
  have hJ' := zero_lt_one.trans_le hJ₁
  obtain ⟨hcm,hbr⟩ := left_scale hd he hJ hl k
  have h := hpay ho hε U d ξ J r e k l τ (leftK*d) ((2^k*e:ℕ):ℝ)
    (small_pos.trans_le hd) he hep hJ hcm hbr (left_tau hd hu he hJ hl hτ)
  refine h.trans ?_
  rw [mul_add,mul_one]
  apply add_le_add
  · calc
      _ ≤ 18 * (3*J*B^2) := mul_le_mul_of_nonneg_left (left_mass_le hJ₁ hχ ξ r e k) (by norm_num)
      _ = 54*B^2*J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hJ'.le
  · exact (left_error hd hu he hJ' hU ξ M k P l τ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hJ'.le)
        (leftError_nonneg _ _ _ _ _ _ hJ'.le _))

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16GramShift

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open R15Spec (up down upC downC)
noncomputable section

theorem down_leftBand {J : ℝ} (hJ : 0<J) (d : ℕ) :
    down (leftBand J) d = leftBand (J/2^d) := by
  ext n
  rw [R15Spec.mem_down,mem_leftBand hJ,mem_leftBand (show 0 < J/2^d by positivity)]
  push_cast
  have hp : 0 < (2:ℝ)^d := by positivity
  rw [div_right_comm J,←mul_div_assoc,div_le_iff₀ hp,le_div_iff₀ hp,mul_comm (n:ℝ)]

theorem shifted_leftFreq {J : ℝ} (hJ : 0<J) (d u : ℕ) :
    up (down (leftBand J) d) u = leftFreq u (J/2^d) := by
  rw [down_leftBand hJ];rfl

theorem shifted_leftCoeff (χ : ℝ → ℂ) (ξ J : ℝ) (r : ℤ) (e d u : ℕ) :
    upC (downC (leftCoeff χ ξ J r e 0) d) u = leftCoeff χ ξ (J/2^d) (2^d*r) e u := by
  funext n
  let m := n / 2^u
  change leftCoeff χ ξ J r e 0 (2^d*m) = _
  have h : ((2^d*m : ℕ):ℝ) / J = m / (J / 2^d) := by
    rw [div_div_eq_mul_div]
    push_cast
    ring
  have he : cuspPhase ((2^d*m : ℕ):ℤ) ((r:ℝ)/e) =
      cuspPhase m (((2^d*r:ℤ):ℝ)/e) := by
    unfold cuspPhase
    push_cast
    congr 1
    ring
  simp only [leftCoeff,pow_zero,Nat.div_one,h,he]
  rfl

theorem leftBand_pos {J : ℝ} (hJ : 0<J) : ∀ n ∈ leftBand J, 0 < n := by
  intro n hn
  exact Nat.cast_pos (α:=ℝ) |>.mp ((half_pos hJ).trans_le ((mem_leftBand hJ).mp hn).1)

theorem leftBand_card {J : ℝ} (hJ : 0<J) : ((leftBand J).card:ℝ) ≤ 2*J := by
  have h₁ : 0 < ⌈J/2⌉₊ := Nat.ceil_pos.mpr (half_pos hJ)
  have h₂ : (leftBand J).card ≤ ⌊2*J⌋₊ := by rw [leftBand,Nat.card_Icc];omega
  exact (Nat.cast_le.mpr h₂).trans (Nat.floor_le (by positivity))

theorem leftBand_mass {χ : ℝ → ℂ} {J B : ℝ} (hJ : 0<J) (hχ : ∀ x, ‖χ x‖ ≤ B)
    (ξ : ℝ) (r : ℤ) (e k : ℕ) :
    coeffSq (leftFreq k J) (leftCoeff χ ξ J r e k) ≤ 2*J*B^2 := by
  rw [left_mass]
  refine (Finset.sum_le_card_nsmul _ _ (B^2) (fun _ _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hχ _) 2)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (leftBand_card hJ) (sq_nonneg _)

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16GramShort

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open R15Spec (up down upC downC small small_pos)
open scoped ContDiff
noncomputable section

variable {d J : ℝ} {e k l T τ P : ℕ} {χ : ℝ → ℂ}

theorem LeftTau.one_le (h : LeftTau T e k l τ) (he : 0 < e) : 1 ≤ τ := by
  have h₁ : (1:ℝ) ≤ ((2^k*e:ℕ):ℝ) := by exact_mod_cast (show 0 < 2^k*e by positivity)
  have h₂ : (1:ℝ) ≤ 1+T := by simp
  have h₃ : (1:ℝ) ≤ 2^l := one_le_pow₀ (by norm_num)
  have h₄ := h 1 one_pos (by
    rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le leftDivConst_ge
        (one_le_pow₀ h₂)) (one_le_pow₀ h₁)) (one_le_pow₀ h₃))
  simpa using h₄

theorem left_error_short (hτ : LeftTau T e k l τ) (he : 0 < e) (hJ : 0 < J) (hj : J ≤ e)
    (P : ℕ) (ξ : ℝ) : (2:ℝ)^k*J/P ≤ leftError P T e k l τ J ξ := by
  have hA : 0 < 2^k*e := by positivity
  have h₁ : (1:ℝ) ≤ ((2^k*e).divisors.card:ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hA.ne'⟩ : 0 < (2^k*e).divisors.card)
  have h₂ : (1:ℝ) ≤ ((2^k*e).gcd P:ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left P hA
  have h₃ : (1:ℝ) ≤ τ := by exact_mod_cast hτ.one_le he
  have h₄ : (1:ℝ) ≤ 1+4*T+|ξ| := by linarith [abs_nonneg ξ,Nat.cast_nonneg (α:=ℝ) T]
  have h₅ : (1:ℝ) ≤ (l:ℝ)+1 := by simp
  have h₆ : (1:ℝ) ≤ e := by exact_mod_cast he
  unfold leftError
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₄) (one_le_pow₀ h₅)) h₃) h₁) h₂))
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (le_add_of_nonneg_left hJ.le)
  exact mul_le_mul (le_mul_of_one_le_left (by positivity) (by simp))
    (hj.trans (le_self_pow₀ h₆ (by norm_num))) hJ.le (by positivity)

def overlapConstant := 2 + 4/(small*leftDensity)

theorem overlapConstant_ge : 2 ≤ overlapConstant := by
  have := small_pos
  have := leftDensity_pos
  exact le_add_of_nonneg_right (by positivity)

theorem overlap_cost [NeZero P] (hd : small ≤ d) (hJ : 0 < J) :
    2 + 4/((P:ℝ)*lowHeight d J) ≤ overlapConstant * (1+J/P) := by
  have hp := small_pos.trans_le hd
  have hs := small_pos
  have hρ := leftDensity_pos
  have hm : (P:ℝ) > 0 := Nat.cast_pos.mpr (NeZero.pos _)
  rw [mul_add,mul_one]
  apply add_le_add overlapConstant_ge
  calc
    _ = 4/(d*leftDensity) * (J/P) := by unfold lowHeight leftDensity;field_simp
    _ ≤ 4/(small*leftDensity) * (J/P) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)

theorem left_short_price [NeZero P] {B : ℝ} (hχ : ∀ x, ‖χ x‖ ≤ B)
    (hJ : 0<J) (T e k : ℕ) (ξ : ℝ) (r : ℤ) :
    R15Spec.Dominates P T (leftFreq k J) (leftCoeff χ ξ J r e k)
      (36 * overlapConstant * B^2 * J * (1+2^k*J/P)) := by
  intro ε hε U d _ hd _
  have hε₀ : ε ≠ 0 := by intro h;simp [h] at hε
  refine (positive_coarse P hε₀ U (small_pos.trans_le hd) (show 0 < 2^k*J by positivity)
    (S:=leftFreq k J) (fun _ hn => leftFreq_range hJ hn) _).trans ?_
  refine (mul_le_mul (overlap_cost hd (show 0 < 2^k*J by positivity))
    (mul_le_mul_of_nonneg_left (leftBand_mass hJ hχ ξ r e k) (by norm_num : (0:ℝ)≤18))
    (mul_nonneg (by norm_num) (coeffSq_nonneg _ _)) ?_).trans_eq ?_
  · have : 0 < overlapConstant := by linarith [overlapConstant_ge]
    positivity
  · ring

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16SeedSub

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open Filter Set MeasureTheory BilateralLocal BilateralLocal.Petersson R15Gram
open scoped UpperHalfPlane MatrixGroups Pointwise Classical
noncomputable section

theorem orbit_sub_sq (P : ℕ) [NeZero P] {a b : ℝ} (ha : 0 < a)
    {s t u : ℍ → ℂ} (hs : Supported s a b) (ht : Supported t a b) (hu : Supported u a b)
    (he : ∀ z, u z = s z - t z) (z : ℍ) :
    orbit P u z ^2 ≤ 2 * (orbit P s z ^2 + orbit P t z ^2) := by
  have h₁ := (periodize_summable P ha hs.strip z).norm
  have h₂ := (periodize_summable P ha ht.strip z).norm
  have h₃ := (periodize_summable P ha hu.strip z).norm
  have hpoint (g : Gamma0Perm P) :
      ‖R13Mass.cuspStrip.indicator u (g • z)‖ ≤
        ‖R13Mass.cuspStrip.indicator s (g • z)‖ + ‖R13Mass.cuspStrip.indicator t (g • z)‖ := by
    by_cases hg : g • z ∈ R13Mass.cuspStrip
    · simp only [indicator_of_mem hg,he]
      exact norm_sub_le _ _
    simp [hg]
  have h : orbit P u z ≤ orbit P s z + orbit P t z :=
    (h₃.tsum_le_tsum hpoint (h₁.add h₂)).trans_eq (h₁.tsum_add h₂)
  have hn : 0 ≤ orbit P u z := tsum_nonneg fun _ => norm_nonneg _
  nlinarith [sq_nonneg (orbit P s z - orbit P t z)]

theorem positive_sub (P : ℕ) [NeZero P] {a b : ℝ} (ha : 0 < a)
    (ε : ℤ) {F : ℝ → ℂ} (hF : Continuous F) {S : Finset ℕ}
    (hb : ScaledSupport F S a b) (c c' : ℕ → ℂ) :
    R15Spec.positiveCost P ε F S (c-c') ≤
      2*(R15Spec.positiveCost P ε F S c + R15Spec.positiveCost P ε F S c') := by
  have he (z : ℍ) : packet ε F S (c-c') z = packet ε F S c z - packet ε F S c' z := by
    simp only [R15Gram.packet,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  have hi (v : ℕ → ℂ) := orbit_integrable P ha
    (packet_continuous ε hF S v) (packet_supported ε hb v)
  unfold R15Spec.positiveCost
  rw [←integral_add (hi c) (hi c'),←integral_const_mul]
  exact integral_mono (hi _) (((hi c).add (hi c')).const_mul 2)
    (fun z => orbit_sub_sq P ha (packet_supported ε hb c) (packet_supported ε hb c')
      (packet_supported ε hb _) he z)

theorem dominates_sub {P T j : ℕ} [NeZero P] {J U V : ℝ} (hJ : 0 < J)
    {c c' : ℕ → ℂ} (hc : R15Spec.Dominates P T (leftFreq j J) c U)
    (hc' : R15Spec.Dominates P T (leftFreq j J) c' V) :
    R15Spec.Dominates P T (leftFreq j J) (c-c') (2*(U+V)) := by
  intro ε he t d ht hd hδ
  have hd' := R15Spec.small_pos.trans_le hd
  have ha := (broad_heights hd' (by positivity : 0 < 2^j*J)).1
  exact (positive_sub P ha ε (R15Spec.profile_smooth t hd').continuous (left_scaled t hd' hJ j)
    c c').trans (mul_le_mul_of_nonneg_left (add_le_add
      (hc ε he t d ht hd hδ) (hc' ε he t d ht hd hδ)) (by norm_num))

theorem dominates_coarse {P : ℕ} [NeZero P] (T : ℕ) {j : ℕ} {J U : ℝ}
    (hJ : 0 < J) {c : ℕ → ℂ} (hc : coeffSq (leftFreq j J) c ≤ U) :
    R15Spec.Dominates P T (leftFreq j J) c
      (overlapConstant*(1+2^j*J/P)*(18*U)) := by
  intro ε he t d _ hd _
  have he' : ε ≠ 0 := by intro h;simp [h] at he
  refine (positive_coarse P he' t (R15Spec.small_pos.trans_le hd) (by positivity : 0 < 2^j*J)
    (S:=leftFreq j J) (fun _ hn => leftFreq_range hJ hn) c).trans ?_
  have : 0 < overlapConstant := by linarith [overlapConstant_ge]
  exact mul_le_mul (overlap_cost hd (by positivity : 0 < 2^j*J))
    (mul_le_mul_of_nonneg_left hc (by norm_num))
    (mul_nonneg (by norm_num) (coeffSq_nonneg _ _)) (by positivity)

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16SeedPrices

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
open R15Spec (small small_pos)
noncomputable section

def rightLongPrice (T j l τ P L R : ℕ) (F X D B A E E' ξ W C : ℝ) :=
  2*(18*(30*(A*E*E')^2*F*B*D*(1+4*B*(L.gcd R)/X)*τ) +
    rightError T j l τ P L R F D ξ B W (C*E*E') +
    overlapConstant*(1+2^j*(F*(X*D))/P)*(18*(40*(A*E*E')^2*F*B*τ)))

def rightShortPrice (j τ P L R : ℕ) (F X D B A E E' : ℝ) :=
  overlapConstant*(1+2^j*(F*(X*D))/P)*(18*(30*(A*E*E')^2*F*B*(1+4*B*(L.gcd R)/X)*τ))

variable {P G L R i u l τ T : ℕ} {F X D B : ℝ} {S : Finset ℕ}

theorem rightRange_mono (hF : 0 < F) (hX : 0 < X) (hD : 0 < D)
    (hu : u ≤ i) (T l : ℕ) : rightRange T u l F X D ≤ rightRange T i l F X D := by
  have hs := small_pos
  have hk := rightK_pos T
  have hp : (2:ℝ)^u ≤ 2^i := pow_le_pow_right₀ (by norm_num) hu
  unfold rightRange rightC lowHeight
  dsimp only
  gcongr

theorem RightData.mono (h : RightData P G L R i l τ T F X D S) (hu : u ≤ i) :
    RightData P G L R u l τ T F X D S := by
  have hm := rightRange_mono h.pos h.size (zero_lt_one.trans_le h.d1) hu T l
  exact ⟨h.lev,h.odd,h.pos,h.size,h.d1,h.d2,h.ran,h.left,h.right,h.ltL,h.ltR,
    fun n hn hr => h.tau _ hn (hr.trans hm)⟩

theorem rightError_mono (hF : 0 < F) (hD : 0 < D)
    (hu : u ≤ i) (T l τ P L R : ℕ) (ξ B W C : ℝ) :
    rightError T u l τ P L R F D ξ B W C ≤ rightError T i l τ P L R F D ξ B W C := by
  have hk := rightK_pos T
  have hp : (2:ℝ)^u ≤ 2^i := pow_le_pow_right₀ (by norm_num) hu
  unfold rightError rightFee rightCharge rightC
  gcongr

theorem rightLongPrice_mono (hF : 0 < F) (hX : 0 < X) (hD : 0 < D) (hB : 0 < B)
    (hu : u ≤ i) (T l τ P L R : ℕ) (A E E' ξ W C : ℝ) :
    rightLongPrice T u l τ P L R F X D B A E E' ξ W C ≤
      rightLongPrice T i l τ P L R F X D B A E E' ξ W C := by
  have ho : 0 < overlapConstant := by linarith [overlapConstant_ge]
  have hp : (2:ℝ)^u ≤ 2^i := pow_le_pow_right₀ (by norm_num) hu
  have he := rightError_mono hF hD hu T l τ P L R ξ B W (C*E*E')
  unfold rightLongPrice
  gcongr

theorem rightShortPrice_mono (hF : 0 < F) (hX : 0 < X) (hD : 0 < D) (hB : 0 < B)
    (hu : u ≤ i) (τ P L R : ℕ) (A E E' : ℝ) :
    rightShortPrice u τ P L R F X D B A E E' ≤
      rightShortPrice i τ P L R F X D B A E E' := by
  have ho : 0 < overlapConstant := by linarith [overlapConstant_ge]
  have hp : (2:ℝ)^u ≤ 2^i := pow_le_pow_right₀ (by norm_num) hu
  unfold rightShortPrice
  gcongr

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16SeedRows

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal
open R15Spec (up upC Dominates)
open scoped ContDiff
noncomputable section

variable {P G L R i l τ T : ℕ} {F X D B : ℝ} {S : Finset ℕ}
    {α : ℤ} {w : ℕ → ℂ} {χ ψ ζ : ℝ → ℂ} {A E E' : ℝ}

theorem right_short_rows [NeZero P] (hD : 0 < D) (hD' : D ≤ 1) (hB : 1 ≤ B)
    (hX : 0 < X) (hL : X ≤ (L:ℝ)) (hF : 0 < F)
    (hS : ∀ f ∈ S, F ≤ (f:ℝ) ∧ (f:ℝ) ≤ 2*F)
    (hw : ∀ f ∈ S, ‖w f‖ ≤ 1) (ha : |α|=1)
    (ht : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ 2*(F*(X*D)) → n.divisors.card ≤ τ)
    (hχ : ∀ x, ‖χ x‖ ≤ A) (hψ : ∀ x, ‖ψ x‖ ≤ E) (hζ : ∀ x, ‖ζ x‖ ≤ E')
    (ξ θ φ : ℝ) (T R i u : ℕ) (hu : u ≤ i) :
    let J := F*(X*D)
    Dominates P T (up (leftBand J) u) (upC (rightNoAxes S w χ ψ ζ ξ J B θ φ α 0 L R) u)
      (rightShortPrice i τ P L R F X D B A E E') := by
  intro J
  rw [up_leftBand,upC_rightNoAxes]
  have he := right_energy_short hD hD' hB hX hL hF hS hw ha ht hχ hψ hζ ξ θ φ u R
  have hJ : 0 < J := by unfold J;positivity
  exact (dominates_coarse T hJ he).mono
    (rightShortPrice_mono hF hX hD (zero_lt_one.trans_le hB) hu τ P L R A E E')

set_option maxHeartbeats 900000 in
theorem right_long_rows (hc : ContDiff ℝ ∞ χ) (hs : ∀ x ∉ Set.Icc (1/2:ℝ) 2, χ x = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {P G L R i l τ T : ℕ} [NeZero P] {F X D : ℝ} {S : Finset ℕ},
      RightData P G L R i l τ T F X D S →
      ∀ {ψ ζ : ℝ → ℂ} {A E E' : ℝ}, (∀ x, ‖χ x‖ ≤ A) → SeedBump 2 ψ E → SeedBump 2 ζ E' →
      ∀ {α : ℤ}, |α| = 1 → ∀ (ξ : ℝ) {B θ φ W : ℝ}, D ≤ B → B*|θ| ≤ W → B*|φ| ≤ W →
      ∀ {w : ℕ → ℂ}, (∀ f ∈ S, ‖w f‖ ≤ 1) → ∀ u ≤ i,
      let J := F*(X*D)
      Dominates P T (up (leftBand J) u) (upC (rightNoAxes S w χ ψ ζ ξ J B θ φ α 0 L R) u)
        (rightLongPrice T i l τ P L R F X D B A E E' ξ W C) := by
  obtain ⟨C,hC,h⟩ := right_dominates hc hs
  refine ⟨C,hC,?_⟩
  intro P G L R i l τ T _ F X D S hd ψ ζ A E E' hχ hψ hζ α ha ξ B θ φ W hb ht hp w hw u hu J
  have hF := hd.pos
  have hX := hd.size
  have hD := zero_lt_one.trans_le hd.d1
  have hJ : 0 < J := by unfold J;positivity
  have hL : 0 < L := Nat.cast_pos.mp (hX.trans_le hd.left.1)
  have hR : 0 < R := Nat.cast_pos.mp (hX.trans_le hd.right.1)
  have hτ := hd.dvs.2.2
  have he := right_energy hd.d1 hb hX hd.left.1 hF hd.ran hw ha hτ hχ hψ.value hζ.value ξ θ φ u R
  have ha' := right_energy_axes hD (hd.d1.trans hb) hX hL hR hF hd.ran hw ha hτ hχ
    hψ.value hζ.value ξ θ φ u
  have hfull := (h (hd.mono hu) hψ hζ ha ξ hb ht hp hw).mono
    (add_le_add_left (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 18)) _)
  have haxes := dominates_coarse (P:=P) T hJ ha'
  rw [up_leftBand,upC_rightNoAxes,rightNoAxes_eq]
  exact (dominates_sub hJ hfull haxes).mono
    (rightLongPrice_mono hF hX hD (hD.trans_le hb) hu T l τ P L R A E E' ξ W C)

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16GramRows

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open R15Spec (leftRow leftWeight)
open scoped ContDiff
noncomputable section

variable {J : ℝ} {e k l T τ P u : ℕ} {χ : ℝ → ℂ}

theorem left_all (hc : ContDiff ℝ ∞ χ) (hs : ∀ x ∉ Set.Icc (1/2:ℝ) 2, χ x = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {P : ℕ} [NeZero P], Odd P →
      ∀ (T e k l τ : ℕ) (J ξ : ℝ) (r : ℤ), 0 < e → e < P → 0 < J → J/e ≤ 2^l →
      LeftTau T e k l τ →
      R15Spec.Dominates P T (leftFreq k J) (leftCoeff χ ξ J r e k)
        (C*J*(1+leftError P T e k l τ J ξ)) := by
  obtain ⟨C,hC,h⟩ := left_dominates hc hs
  obtain ⟨B,hB,hχ⟩ := left_cutoff_bound hc.continuous hs
  let V := 36*overlapConstant*B^2
  have hv : 0 ≤ V := by
    have : 0 < overlapConstant := by linarith [overlapConstant_ge]
    unfold V
    positivity
  refine ⟨max C V,hC.trans (le_max_left _ _),?_⟩
  intro P hP ho T e k l τ J ξ r he hep hJ hl hτ
  have herr := leftError_nonneg P T e k l τ hJ.le ξ
  rcases le_total (e:ℝ) J with hj|hj
  · exact (h ho T e k l τ J ξ r he hep hj hl hτ).mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C V) hJ.le)
        (by positivity))
  · refine (left_short_price hχ hJ T e k ξ r).mono ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right C V) hJ.le)
      (add_le_add_right (left_error_short hτ he hJ hj P ξ) 1) (by positivity)
      (mul_nonneg (hv.trans (le_max_right C V)) hJ.le)

theorem LeftTau.mono (h : LeftTau T e k l τ) (hu : u ≤ k) : LeftTau T e u l τ := by
  intro n hn hr
  have hm : 2^u*e ≤ 2^k*e := by gcongr
  have hc : 0 ≤ leftDivConst := zero_le_one.trans leftDivConst_ge
  apply h n hn
  refine hr.trans ?_
  gcongr

theorem leftError_mono (he : 0 < e) (hu : u ≤ k) {Y : ℝ} (hy : 0 ≤ Y) (hY : Y ≤ J)
    (P T l τ : ℕ) (ξ : ℝ) :
    leftError P T e u l τ Y ξ ≤ leftError P T e k l τ J ξ := by
  have hp : 0 < 2^k*e := by positivity
  have hm : 2^u*e ∣ 2^k*e := mul_dvd_mul (pow_dvd_pow 2 hu) (dvd_refl e)
  have hd := Finset.card_le_card (Nat.divisors_subset_of_dvd hp.ne' hm)
  have hg : (2^u*e).gcd P ≤ (2^k*e).gcd P :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hp)
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hm) (Nat.gcd_dvd_right _ _))
  unfold leftError
  gcongr <;> norm_num

theorem left_rows (hc : ContDiff ℝ ∞ χ) (hs : ∀ x ∉ Set.Icc (1/2:ℝ) 2, χ x = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {P : ℕ} [NeZero P], Odd P →
      ∀ (T e k l τ : ℕ) (J ξ : ℝ) (r : ℤ), 0 < e → e < P → 0 < J → J/e ≤ 2^l →
      LeftTau T e k l τ → ∀ u ≤ k, ∀ d : ℕ,
      R15Spec.Dominates P T (leftRow (leftBand J) u d)
        (leftWeight (leftCoeff χ ξ J r e 0) u d)
        (C*J*(1+leftError P T e k l τ J ξ)) := by
  obtain ⟨C,hC,h⟩ := left_all hc hs
  refine ⟨C,hC,?_⟩
  intro P hP ho T e k l τ J ξ r he hep hJ hl hτ u hu d
  rw [leftRow,leftWeight,shifted_leftFreq hJ,shifted_leftCoeff]
  have hy : 0 < J/2^d := by positivity
  have hY : J/2^d ≤ J := div_le_self hJ.le (one_le_pow₀ (by norm_num))
  have hv := (Nat.sub_le u d).trans hu
  have hw := (div_le_div_of_nonneg_right hY (Nat.cast_nonneg e)).trans hl
  have h₁ := leftError_mono he hv hy.le hY P T l τ ξ
  have h₂ := leftError_nonneg P T e (u-d) l τ hy.le ξ
  have h₃ := zero_lt_one.trans_le hC
  refine (h ho T e (u-d) l τ _ ξ (2^d*r) he hep hy hw (hτ.mono hv)).mono ?_
  gcongr

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16SmoothBand

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Finset R15
noncomputable section

def r16Steps (Y : ℝ) :=
  if 1 ≤ Y then range (Nat.clog 2 ⌊Y⌋₊ + 1) else ∅

theorem r16_step_le {Y : ℝ} {j : ℕ} (hj : j ∈ r16Steps Y) : (2:ℝ)^j ≤ 2*Y := by
  unfold r16Steps at hj
  split at hj
  next hy =>
    have hl : j ≤ Nat.clog 2 ⌊Y⌋₊ := Nat.le_of_lt_succ (mem_range.mp hj)
    cases j with
    | zero => rw [pow_zero];linarith
    | succ j =>
      have h : 2^j < ⌊Y⌋₊ := Nat.pow_lt_of_lt_clog hl
      have h' : (2:ℝ)^j ≤ Y :=
        (show (2:ℝ)^j ≤ ⌊Y⌋₊ by exact_mod_cast h.le).trans (Nat.floor_le (by linarith))
      rw [pow_succ']
      gcongr
  next => simp at hj

theorem r16_steps_subset {Y : ℝ} {k : ℕ} (hy : Y ≤ (2:ℝ)^k) :
    r16Steps Y ⊆ range (k+1) := by
  unfold r16Steps
  split
  next hh =>
    have hl : ⌊Y⌋₊ ≤ 2^k := by
      exact_mod_cast ((Nat.floor_le (show 0 ≤ Y by linarith)).trans hy)
    exact range_mono (Nat.succ_le_succ (Nat.clog_le_of_le_pow hl))
  next => exact empty_subset _

def r16Amplitude (Y : ℝ) (m : ℤ) :=
  ∑ j∈r16Steps Y, r16Band (|(m:ℝ)| / 2^j)

theorem r16_amplitude_zero (Y : ℝ) : r16Amplitude Y 0 = 0 := by
  simp [r16Amplitude,r16Band]

theorem r16_amplitude_eq {Y : ℝ} (hy : 1 ≤ Y) {m : ℤ} (hm : m ≠ 0) :
    r16Amplitude Y m = r16Ramp (|(m:ℝ)| / 2^Nat.clog 2 ⌊Y⌋₊) := by
  have hi : 1 ≤ |(m:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |m| by have := abs_pos.mpr hm;omega)
  have h (k : ℕ) : ∑ j∈range (k+1),r16Band (|(m:ℝ)| / 2^j) =
      r16Ramp (|(m:ℝ)| / 2^k) := by
    induction k with
    | zero => simp [r16Band,r16_ramp_high (show 2 ≤ 2*|(m:ℝ)| by linarith)]
    | succ k ih =>
      rw [sum_range_succ,ih,r16Band,show 2*(|(m:ℝ)|/2^(k+1)) = |(m:ℝ)|/2^k by
        rw [pow_succ];field_simp]
      abel
  rw [r16Amplitude,r16Steps,ite_eq_left hy,h]

theorem r16_amplitude_low {Y : ℝ} {m : ℤ} (hm : m ≠ 0) (h : |(m:ℝ)| ≤ Y) :
    r16Amplitude Y m = 1 := by
  have hi : 1 ≤ |(m:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |m| by have := abs_pos.mpr hm;omega)
  have h' : (m.natAbs:ℝ) ≤ Y := by simpa [Nat.cast_natAbs] using h
  have h₁ := (Nat.le_floor h').trans (Nat.le_pow_clog (by norm_num : 1 < 2) _)
  have h₂ : |(m:ℝ)| ≤ 2^Nat.clog 2 ⌊Y⌋₊ := by
    rw [← Int.cast_abs,← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast h₁
  rw [r16_amplitude_eq (hi.trans h) hm,r16_ramp_low ((div_le_one (by positivity)).mpr h₂)]

theorem r16_amplitude_bound (Y : ℝ) (m : ℤ) : ‖1-r16Amplitude Y m‖ ≤ 1 := by
  by_cases hm : m = 0
  · simp [hm,r16_amplitude_zero]
  by_cases hy : 1 ≤ Y
  · rw [r16_amplitude_eq hy hm]
    let x := |(m:ℝ)| / 2^Nat.clog 2 ⌊Y⌋₊
    have h : 0 ≤ x := by unfold x;positivity
    simpa only [r16Cut,r16_ramp_low (show -x ≤ 1 by linarith),mul_one,x] using
      (r16_cut_bounds x).2
  · simp [r16Amplitude,r16Steps,hy]

def r16Side (t : ℤ) (j : ℕ) (f : ℤ → ℂ) :=
  ∑ m ∈ leftBand (2^j), r16Band (m / 2^j) * f (t*m)

def r16Smooth (Y : ℝ) (f : ℤ → ℂ) :=
  ∑ j ∈ r16Steps Y, (r16Side 1 j f + r16Side (-1) j f)

theorem r16_side_pair (j : ℕ) (f : ℤ → ℂ) :
    let g := fun m : ℤ => r16Band (|(m:ℝ)| / 2^j) * f m
    Summable g ∧ (∑' m, g m) = r16Side 1 j f + r16Side (-1) j f := by
  intro g
  let X := 2*(2:ℝ)^j
  have hx : 0 ≤ X := by unfold X;positivity
  have h (m : ℤ) (hm : m ∉ Icc (-⌊X⌋) ⌊X⌋) : g m = 0 := by
    have hn : |(m:ℝ)|/2^j ∉ Set.Icc (1/2:ℝ) 2 := by
      intro hp
      have hv := abs_le.mp ((div_le_iff₀ (by positivity : (0:ℝ)<2^j)).mp hp.2)
      have hu : -m ≤ ⌊X⌋ := Int.le_floor.mpr (by rw [Int.cast_neg];exact neg_le.mp hv.1)
      exact hm (mem_Icc.mpr ⟨by omega,Int.le_floor.mpr hv.2⟩)
    exact (congrArg (· * f m) (r16_band_support _ hn)).trans (zero_mul _)
  have he {t : ℤ} (ht : |t| = 1) :
      r3Band t (Icc 1 ⌊X⌋₊) g = r16Side t j f := by
    unfold r3Band r16Side
    have he' (m : ℕ) : g (t*m) = r16Band (m / 2^j) * f (t*m) := by
      have h' : |(t:ℝ)| = 1 := by exact_mod_cast ht
      simp only [g,Int.cast_mul,Int.cast_natCast,abs_mul,h',one_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)]
    simp_rw [he']
    symm
    refine sum_subset (fun n hn => mem_Icc.mpr ⟨leftBand_pos (by positivity) n hn,
      (Nat.le_floor ((mem_leftBand (by positivity)).mp hn).2)⟩) ?_
    intro m _ hm
    have hv : (m:ℝ)/2^j ∉ Set.Icc (1/2:ℝ) 2 := by
      intro hp
      have h₁ := (le_div_iff₀ (by positivity : (0:ℝ)<2^j)).mp hp.1
      exact hm ((mem_leftBand (by positivity)).mpr ⟨by linarith,
        (div_le_iff₀ (by positivity : (0:ℝ)<2^j)).mp hp.2⟩)
    rw [r16_band_support _ hv,zero_mul]
  refine ⟨summable_of_ne_finset_zero h,?_⟩
  rw [tsum_eq_sum h,r3_pair_bands _ hx,he (t:=1) (by norm_num),he (t:=-1) (by norm_num)]
  simp [g,r16Band]

theorem r16_smooth_tsum (Y : ℝ) (f : ℤ → ℂ) :
    Summable (fun m => r16Amplitude Y m * f m) ∧
      (∑' m, r16Amplitude Y m * f m) = r16Smooth Y f := by
  simp_rw [r16Amplitude,sum_mul]
  have h := fun j (_ : j ∈ r16Steps Y) => (r16_side_pair j f).1
  exact ⟨summable_sum h,(Summable.tsum_finsetSum h).trans
    (sum_congr rfl (fun j _ => (r16_side_pair j f).2))⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R16SmoothPhase

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15
noncomputable section

def r16Residue (e : ℕ) [NeZero e] (σ : ℕ) (t : ℤ) : ℤ :=
  ((t:ZMod e)*(σ:ZMod e)⁻¹).val

def r16Left (e : ℕ) [NeZero e] (σ : ℕ) (t : ℤ) (j : ℕ) (ξ : ℝ) :=
  leftCoeff r16Band ξ (2^j) (r16Residue e σ t) e 0

theorem r16_residue_cast (e : ℕ) [NeZero e] (σ : ℕ) (t : ℤ) :
    (r16Residue e σ t : ZMod e) = (t:ZMod e)*(σ:ZMod e)⁻¹ := by
  rw [r16Residue,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem r16_residue_phase (e : ℕ) [NeZero e] (σ : ℕ) (t : ℤ) (m : ℕ) :
    cuspPhase m ((r16Residue e σ t:ℝ)/e) = r3DispLeft e σ t m := by
  have h : (((m:ℤ):ZMod e) * (r16Residue e σ t:ZMod e)) =
      (((t*m:ℤ):ZMod e) * (σ:ZMod e)⁻¹) := by
    rw [r16_residue_cast,Int.cast_mul]
    ring
  rw [r3DispLeft,←h,←Int.cast_mul,ZMod.stdAddChar_coe]
  unfold cuspPhase
  congr 1
  push_cast
  ring

theorem r16_left_twist (e : ℕ) [NeZero e] (σ : ℕ) (t : ℤ) (j : ℕ) (ξ : ℝ) (m : ℕ) :
    r16Left e σ t j ξ m = r16Band (m/2^j) * r3DispLeft e σ t m *
      spectralPhase ξ (Real.log (m/2^j)) := by
  simp only [r16Left,leftCoeff,pow_zero,Nat.div_one,r16_residue_phase]
  ring

theorem r16_left_zero (e : ℕ) [NeZero e] (σ : ℕ) (t : ℤ) (j : ℕ) (m : ℕ) :
    r16Left e σ t j 0 m = r16Band (m/2^j) * r3DispLeft e σ t m := by
  simp [r16_left_twist,spectralPhase]

theorem r16_left_modulate (e : ℕ) [NeZero e] (σ : ℕ) (t : ℤ) (j : ℕ) (ξ : ℝ) :
    (fun m : ℕ => r16Left e σ t j 0 m * spectralPhase ξ (Real.log (m/2^j))) =
    r16Left e σ t j ξ := by
  funext m
  rw [r16_left_zero,r16_left_twist]

theorem r16_left_rows :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {P : ℕ} [NeZero P], Odd P →
      ∀ (T e k l τ : ℕ) [NeZero e] (j σ : ℕ) (t : ℤ) (ξ : ℝ), e < P → (2:ℝ)^j/e ≤ 2^l →
      LeftTau T e k l τ → ∀ u ≤ k, ∀ d : ℕ,
      R15Spec.Dominates P T (R15Spec.leftRow (leftBand (2^j)) u d)
        (R15Spec.leftWeight (r16Left e σ t j ξ) u d)
        (C*2^j*(1+leftError P T e k l τ (2^j) ξ)) := by
  obtain ⟨C,hC,h⟩ := left_rows r16_band r16_band_support
  refine ⟨C,hC,?_⟩
  intro P hP ho T e k l τ he j σ t ξ hep hl hτ
  exact h ho T e k l τ (2^j) ξ (r16Residue e σ t) (NeZero.pos _) hep (by positivity) hl hτ

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R16SmoothInput

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open R15
noncomputable section

def LeftInputs (P ℓ n m : ℕ) (U : ℝ) (S : Finset ℕ) (a : ℕ → ℂ) (M : ℝ) : Prop :=
  ∀ (ξ : ℂ) (h u : ℕ), u = ℓ ∨ u = ℓ-1 → ∀ d ≤ u,
    Dominates P (2^(2*h)) (up (down S d) (u-d))
      (upC (downC (twist a U (Real.pi*ξ.re)) d) (u-d)) (allowance n m h ξ * M)

theorem broad_left {J : ℝ} (hJ : 0 < J) : Broad (leftBand J) J :=
  ⟨hJ,fun _ hn => (mem_leftBand hJ).mp hn⟩

theorem twist_left (e : ℕ) [NeZero e] (σ : ℕ) (t : ℤ) (j : ℕ) (ξ : ℝ) :
    twist (r16Left e σ t j 0) (2^j) ξ = r16Left e σ t j ξ :=
  r16_left_modulate e σ t j ξ

theorem LeftInputs.mono {P ℓ n m : ℕ} {U : ℝ} {S : Finset ℕ} {a : ℕ → ℂ} {M D : ℝ}
    (h : LeftInputs P ℓ n m U S a M) (hD : M ≤ D) : LeftInputs P ℓ n m U S a D := by
  intro ξ i u hu d hd
  exact (h ξ i u hu d hd).mono (mul_le_mul_of_nonneg_left hD
    (zero_le_one.trans (allowance_ge n m i ξ)))

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R16SpecCharge

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

open R15
variable {P G L R j l τ T H n m h : ℕ} {F X D B W A E E' C : ℝ} {S : Finset ℕ}

theorem RightInputs.mono {U : ℝ} {b : ℕ → ℂ} {M D : ℝ}
    (h : RightInputs P j n m U S b M) (hD : M ≤ D) : RightInputs P j n m U S b D := by
  intro ξ i u hu
  exact (h ξ i u hu).mono (mul_le_mul_of_nonneg_left hD
    (zero_le_one.trans (allowance_ge n m i ξ)))

theorem join {ℓ : ℕ} {U V M : ℝ} {T : Finset ℕ} {a b : ℕ → ℂ}
    (hL : LeftInputs P ℓ n m U S a M) (hR : RightInputs P j n m V T b D) :
    Inputs P ℓ j n m U V S T a b M D := fun ξ i => ⟨hL ξ i, hR ξ i⟩

theorem rightLongPrice_nn (hF : 0 < F) (hX : 0 < X) (hD : 0 < D) (hB : 0 < B)
    (T j l τ P L R : ℕ) (A E E' ξ W C : ℝ) :
    0 ≤ rightLongPrice T j l τ P L R F X D B A E E' ξ W C := by
  have ho : 0 < overlapConstant := by linarith [overlapConstant_ge]
  have := right_error_nn T j l τ P L R F D ξ B W (C*E*E')
  unfold rightLongPrice
  positivity

def rightBudget (j l τ P L R : ℕ) (F X D B A E E' W C : ℝ) :=
  overlapConstant * rightLongPrice 1 (j+1) l τ P L R F X D B A E E' Real.pi W C

theorem right_budget_small (hn : 8 ≤ n) (hm : 6 ≤ m)
    (hF : 0 < F) (hX : 0 < X) (hD : 0 < D) (hB : 0 < B)
    (hW : 0 ≤ W) (hE : 0 ≤ E) (hE' : 0 ≤ E') (hC : 0 ≤ C)
    (j l τ P L R : ℕ) (A : ℝ) (h : ℕ) (ξ : ℂ) :
    rightLongPrice (2^(2*h)) (j+1) l τ P L R F X D B A E E' (-Real.pi*ξ.im) W C ≤
    allowance n m h ξ * rightBudget j l τ P L R F X D B A E E' W C := by
  have hp := allowance_ge n m h ξ
  have ha := zero_le_one.trans hp
  have ho : 0 < overlapConstant := by linarith [overlapConstant_ge]
  have he := (right_error_growth (show 1 ≤ (2:ℕ)^(2*h) from one_le_pow₀ (by norm_num))
    hF hD hB.le hW (show 0 ≤ C*E*E' by positivity) (j+1) l τ P L R ξ).trans
    (mul_le_mul_of_nonneg_right (height_allowance hn hm ξ)
      (right_error_nn 1 (j+1) l τ P L R F D Real.pi B W (C*E*E')))
  unfold rightBudget
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
    (rightLongPrice_nn hF hX hD hB _ _ _ _ _ _ _ _ _ _ _ _ _) (by linarith [overlapConstant_ge])) ha)
  unfold rightLongPrice
  rw [mul_left_comm (allowance n m h ξ) 2,mul_add (allowance n m h ξ),
    mul_add (allowance n m h ξ)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (le_mul_of_one_le_left (by positivity) hp) he)
    (le_mul_of_one_le_left (by positivity) hp)) (by norm_num)

def mainSq (L R τ : ℕ) (A E E' F B X D : ℝ) : ℝ :=
  30*(A*E*E')^2*F*B*D*(1+4*B*(L.gcd R)/X)*τ

theorem right_budget_high (hF : 0 < F) (hX : 0 < X) (hD : 0 < D) (hB : 0 < B)
    {u : ℕ} (hu : u ≤ j+1) (hH : H ≤ 2^(2*h))
    (hQ : 2^(j+1)*(F*(X*D))/P ≤ (H:ℝ)^(2*n))
    (ξ : ℂ) (A E E' W C : ℝ) (l τ L R m : ℕ) :
    overlapConstant*(1+2^u*(F*(X*D))/P)*(18*mainSq L R τ A E E' F B X D) ≤
    allowance n m h ξ * rightBudget j l τ P L R F X D B A E E' W C := by
  have hp := allowance_ge n m h ξ
  have ha := zero_le_one.trans hp
  have ho : 0 < overlapConstant := by linarith [overlapConstant_ge]
  have hb : 2^u*(F*(X*D))/P ≤ allowance n m h ξ := by
    refine le_trans (b:=2^(j+1)*(F*(X*D))/P) (by gcongr;norm_num) (hQ.trans ?_)
    have hH' : (H:ℝ) ≤ (2:ℝ)^(2*h) := by exact_mod_cast hH
    refine (pow_le_pow_left₀ (by positivity) hH' (2*n)).trans ?_
    unfold allowance
    rw [←pow_mul,←pow_mul]
    rw [show 2*h*(2*n) = h*(4*n) by ring]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp))
  have ht : 1+2^u*(F*(X*D))/P ≤ allowance n m h ξ*2 := by linarith
  have hm : 0 ≤ mainSq L R τ A E E' F B X D := by unfold mainSq;positivity
  have he := right_error_nn 1 (j+1) l τ P L R F D Real.pi B W (C*E*E')
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht ho.le)
    (by positivity : 0 ≤ 18*mainSq L R τ A E E' F B X D)).trans ?_
  rw [show ∀ x y z a : ℝ, x*(y*2)*(z*a) = y*(x*(2*(z*a))) from fun _ _ _ _ => by ring]
  unfold rightBudget rightLongPrice mainSq
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right he).trans
      (le_add_of_nonneg_right (by positivity))) (by norm_num)) ho.le) ha

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R16SpecRows

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

open R15
open scoped ContDiff

variable {P G L R j l τ T H n m h : ℕ} {F X D B W A E E' C : ℝ} {S : Finset ℕ}
    {α : ℤ} {w : ℕ → ℂ} {χ ψ ζ : ℝ → ℂ}

theorem right_short [NeZero P] (hD : 0 < D) (hD' : D ≤ 1) (hB : 1 ≤ B)
    (hX : 0 < X) (hL : X ≤ (L:ℝ)) (hF : 0 < F)
    (hS : ∀ f ∈ S, F ≤ (f:ℝ) ∧ (f:ℝ) ≤ 2*F)
    (hw : ∀ f ∈ S, ‖w f‖ ≤ 1) (ha : |α|=1)
    (ht : ∀ i : ℕ, 0 < i → (i:ℝ) ≤ 2*(F*(X*D)) → i.divisors.card ≤ τ)
    (hχ : ∀ x, ‖χ x‖ ≤ A) (hψ : ∀ x, ‖ψ x‖ ≤ E) (hζ : ∀ x, ‖ζ x‖ ≤ E')
    (θ φ : ℝ) (R j n m : ℕ) :
    let J := F*(X*D)
    RightInputs P j n m J (leftBand J) (rightNoAxes S w χ ψ ζ 0 J B θ φ α 0 L R)
      (rightShortPrice (j+1) τ P L R F X D B A E E') := by
  intro J ξ h u hu
  have hh := right_short_rows (P:=P) hD hD' hB hX hL hF hS hw ha ht hχ hψ hζ
    (-Real.pi*ξ.im) θ φ (2^(2*h)) R (j+1) u (by omega)
  rw [twist_interior,← upC_rightNoAxes]
  exact hh.mono (le_mul_of_one_le_left hh.nn (allowance_ge n m h ξ))

set_option maxHeartbeats 650000 in
theorem right_long (hc : ContDiff ℝ ∞ χ) (hs : ∀ x ∉ Set.Icc (1/2:ℝ) 2, χ x = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {P G L R j l τ H n m : ℕ} [NeZero P] {F X D : ℝ} {S : Finset ℕ},
      8 ≤ n → 6 ≤ m → RightData P G L R (j+1) l τ H F X D S →
      2^(j+1)*(F*(X*D))/P ≤ (H:ℝ)^(2*n) →
      ∀ {ψ ζ : ℝ → ℂ} {A E E' : ℝ}, (∀ x, ‖χ x‖ ≤ A) → SeedBump 2 ψ E → SeedBump 2 ζ E' →
      ∀ {α : ℤ}, |α| = 1 → ∀ {B θ φ W : ℝ}, D ≤ B → B*|θ| ≤ W → B*|φ| ≤ W →
      ∀ {w : ℕ → ℂ}, (∀ f ∈ S, ‖w f‖ ≤ 1) →
      let J := F*(X*D)
      RightInputs P j n m J (leftBand J) (rightNoAxes S w χ ψ ζ 0 J B θ φ α 0 L R)
        (rightBudget j l τ P L R F X D B A E E' W C) := by
  obtain ⟨C,hC,hh⟩ := right_long_rows hc hs
  refine ⟨C,hC,?_⟩
  intro P G L R j l τ H n m _ F X D S hn hm hd hQ ψ ζ A E E' hχ hψ hζ α ha B θ φ W hb ht hp w hw J
  have hF := hd.pos
  have hX := hd.size
  have hD := zero_lt_one.trans_le hd.d1
  have hJ : 0 < J := by unfold J;positivity
  have hB := hD.trans_le hb
  have hW := (mul_nonneg hB.le (abs_nonneg θ)).trans ht
  intro ξ h u hu
  have hu' : u ≤ j+1 := by omega
  rw [twist_interior]
  rcases le_total (2^(2*h)) H with he|he
  · rw [← upC_rightNoAxes]
    exact (hh (rightData_le hd he) hχ hψ hζ ha (-Real.pi*ξ.im) hb ht hp hw u hu').mono
      (right_budget_small hn hm hF hX hD hB hW hψ.nonneg hζ.nonneg (zero_le_one.trans hC)
        j l τ P L R A h ξ)
  · have hmass := right_energy_noaxes hd.d1 hb hX hd.left.1 hF hd.ran hw ha hd.dvs.2.2
      hχ hψ.value hζ.value (-Real.pi*ξ.im) θ φ u R
    exact (dominates_coarse (P:=P) (2^(2*h)) hJ hmass).mono
      (right_budget_high hF hX hD hB hu' he hQ ξ A E E' W C l τ L R m)

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

