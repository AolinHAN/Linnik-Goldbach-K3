import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part054


/- Source module R17SpecSize

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

open R15
variable {P G L R j l τ : ℕ} {F X D B W A E E' C c : ℝ}

def rowCore (G L R : ℕ) (F B D : ℝ) :=
  F * B * max 1 D * G * L.gcd R

def rowSize (l τ G L R : ℕ) (F B D W : ℝ) :=
  rowCore G L R F B D * (τ:ℝ)^4 * ((l:ℝ)+1)^4 * (1+W)^6

theorem rowCore_nn (hF : 0 < F) (hB : 0 < B) (G L R : ℕ) (D : ℝ) :
    0 ≤ rowCore G L R F B D := by
  unfold rowCore
  positivity

theorem rowSize_nn (hF : 0 < F) (hB : 0 < B) (l τ G L R : ℕ) (D W : ℝ) :
    0 ≤ rowSize l τ G L R F B D W := by
  have := rowCore_nn hF hB G L R D
  unfold rowSize
  positivity

theorem rowSize_core (hF : 0 < F) (hB : 0 < B) (hW : 0 ≤ W)
    (l τ G L R : ℕ) (D : ℝ) :
    rowCore G L R F B D * τ ≤ rowSize l τ G L R F B D W := by
  have hτ : (τ:ℝ) ≤ (τ:ℝ)^4 := by exact_mod_cast (Nat.le_self_pow (by decide : 4 ≠ 0) τ)
  have := rowCore_nn hF hB G L R D
  unfold rowSize
  exact (mul_le_mul_of_nonneg_left hτ (by positivity)).trans
    ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))))

def rowDiag (A E E' : ℝ) := 18 * 30 * (A*E*E')^2 * 64 * 257

theorem row_diag (hF : 0 < F) (hX : 0 < X) (hB : 0 < B) (hW : 0 ≤ W)
    (hG : 0 < G) (hL : 0 < L) (hBX : B ≤ G*X)
    (l τ R : ℕ) (D A E E' : ℝ) :
    18*(30*(A*E*E')^2*F*(64*B)*max 1 D*(1+4*(64*B)*(L.gcd R)/X)*τ) ≤
      rowDiag A E E' * rowSize l τ G L R F B D W := by
  have hz := Nat.gcd_pos_of_pos_left R hL
  have h₁ : (1:ℝ) ≤ G*(L.gcd R:ℝ) := by exact_mod_cast (Nat.mul_pos hG hz)
  have h₂ : 4*(64*B)*(L.gcd R)/X ≤ 256*(G*(L.gcd R:ℝ)) := by
    rw [div_le_iff₀ hX]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hBX (by norm_num : (0:ℝ) ≤ 64)) (by norm_num : (0:ℝ) ≤ 4))
      (Nat.cast_nonneg _)).trans_eq (by ring)
  have h₃ : 1+4*(64*B)*(L.gcd R)/X ≤ 257*(G*(L.gcd R:ℝ)) := by linarith
  have hh : 0 ≤ rowDiag A E E' := by unfold rowDiag; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rowSize_core hF hB hW l τ G L R D) hh)
  refine le_trans (b:=18*(30*(A*E*E')^2*F*(64*B)*max 1 D*(257*(G*(L.gcd R:ℝ)))*τ))
    (by gcongr) ?_
  exact le_of_eq (by unfold rowCore rowDiag;ring)

theorem row_overlap (hc : 1 ≤ c) (j : ℕ) (P : ℕ) (F X D : ℝ)
    (hQ : (2:ℝ)^(j+1)*(F*(X*D))/P ≤ c*max 1 D) :
    1+2^(j+1)*(F*(X*D))/P ≤ 2*c*max 1 D := by
  linarith [one_le_mul_of_one_le_of_one_le hc (le_max_left 1 D)]

theorem row_short (hF : 0 < F) (hX : 0 < X) (hB : 0 < B) (hW : 0 ≤ W)
    (hG : 0 < G) (hL : 0 < L) (hBX : B ≤ G*X) (hc : 1 ≤ c) (hD : D ≤ 1)
    (hQ : (2:ℝ)^(j+1)*(F*(X*D))/P ≤ c*max 1 D)
    (l τ R : ℕ) (A E E' : ℝ) :
    rightShortPrice (j+1) τ P L R F X D (64*B) A E E' ≤
      (2*overlapConstant*rowDiag A E E') * (c*rowSize l τ G L R F B D W) := by
  have hi := row_diag hF hX hB hW hG hL hBX l τ R D A E E'
  have he := row_overlap hc j P F X D hQ
  rw [max_eq_left hD,mul_one] at hi he
  have ho : 0 < overlapConstant := by linarith [overlapConstant_ge]
  have hc' := zero_lt_one.trans_le hc
  exact (mul_le_mul (mul_le_mul_of_nonneg_left he ho.le) hi (by positivity)
    (by positivity)).trans_eq (by ring)

def axisDiag (A E E' : ℝ) := overlapConstant * 2 * 18 * 40 * (A*E*E')^2 * 64

theorem row_axes (hF : 0 < F) (hX : 0 < X) (hB : 0 < B) (hW : 0 ≤ W)
    (hG : 0 < G) (hL : 0 < L) (hc : 1 ≤ c)
    (hQ : (2:ℝ)^(j+1)*(F*(X*D))/P ≤ c*max 1 D)
    (l τ R : ℕ) (A E E' : ℝ) :
    overlapConstant*(1+2^(j+1)*(F*(X*D))/P)*(18*(40*(A*E*E')^2*F*(64*B)*τ)) ≤
      axisDiag A E E' * (c*rowSize l τ G L R F B D W) := by
  have h₁ : (1:ℝ) ≤ G*(L.gcd R:ℝ) := by exact_mod_cast (Nat.mul_pos hG (Nat.gcd_pos_of_pos_left R hL))
  have hp : F*B*max 1 D*τ ≤ rowCore G L R F B D*τ := by
    unfold rowCore
    rw [mul_assoc _ (G:ℝ)]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h₁) (by positivity)
  have hi := hp.trans (rowSize_core hF hB hW l τ G L R D)
  have he := row_overlap hc j P F X D hQ
  have ho : 0 < overlapConstant := by linarith [overlapConstant_ge]
  have hc' := zero_lt_one.trans_le hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hc'.le)
    (by unfold axisDiag; positivity))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he ho.le)
    (by positivity : 0 ≤ 18*(40*(A*E*E')^2*F*(64*B)*τ))).trans_eq (by unfold axisDiag;ring)

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R17SpecRange

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

open R15

structure RightRange (P G L R j l τ H : ℕ) (F X D B c : ℝ) (S : Finset ℕ) : Prop where
  g : 0 < G
  pos : 0 < F
  size : 0 < X
  left : X ≤ (L:ℝ)
  d : 0 < D
  b : 1 ≤ B
  bx : B ≤ G*X
  c1 : 1 ≤ c
  overlap : (2:ℝ)^(j+1)*(F*(X*D))/P ≤ c*max 1 D
  short : D ≤ 1 → (∀ f ∈ S, F ≤ (f:ℝ) ∧ (f:ℝ) ≤ 2*F) ∧
    ∀ i : ℕ, 0 < i → (i:ℝ) ≤ 2*(F*(X*D)) → i.divisors.card ≤ τ
  long : 1 < D → RightData P G L R (j+1) l τ H F X D S ∧
    D ≤ 64*B ∧ (2:ℝ)^(j+1)*(F*(X*D))/P ≤ (H:ℝ)^16 ∧ P.divisors.card ≤ τ ∧
    (rightC (j+1) F+D)^2*F*(64*B) ≤ c*P*D*G

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R17RowSumReady

-/
section
open Finset Filter
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace Goldbach.Dyadic2k.HighModulus
open R15
open R15Spec (small small_pos rightK_growth)
noncomputable section

structure R17RowReady (H : ℕ) : Prop where
  aux : 2 ≤ r4E H
  kernel : R6Up H (rightK H) 2
  density : R6Up H (1/(small*leftDensity)) r6ι
  tau : R6Up H ((r3Tau (H^128):ℝ)^4) r6ι

theorem r17_row_tau : ∀ᶠ H : ℕ in atTop, R6Up H ((r3Tau (H^128):ℝ)^4) r6ι := by
  obtain ⟨C,hC,hc⟩ := divisors_completion_loss (show 0 < r6ι/1024 by
    exact div_pos r6_ιpos (by norm_num))
  filter_upwards [r6_large,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((tendsto_rpow_atTop (div_pos r6_ιpos (by norm_num : (0:ℝ)<8))).eventually_ge_atTop C)]
    with H hh hH
  letI : R6Large H := hh
  have h₀ : R6Up H H 1 := ⟨by positivity,by rw [Real.rpow_one]⟩
  have h₁ := h₀.power 128
  have h₂ : R6Up H (H^128:ℕ) 128 := by simpa using h₁
  have hH₀ : 0 < H := Nat.cast_pos (α:=ℝ) |>.mp r6_pos
  have h : (Icc 1 (H^128)).Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,by
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)⟩⟩
  obtain ⟨n,hn,he⟩ := exists_mem_eq_sup (Icc 1 (H^128)) h (fun v : ℕ => v.divisors.card)
  rw [r3Tau,he]
  have hn' := (mem_Icc.mp hn).1
  have hL := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn')
  have h' : R6Up H C (r6ι/8) := ⟨hC.le,hH⟩
  have hk := h₂.of_le (Nat.cast_nonneg n) (Nat.cast_le.mpr (mem_Icc.mp hn).2)
  have h'' := h'.times (hk.realPower (show 0 ≤ r6ι/1024 by unfold r6ι;norm_num))
  have hd : (n.divisors.card:ℝ) ≤ C*(n:ℝ)^(r6ι/1024) :=
    (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 3+2*Real.log n)).trans (hc n hn')
  exact ((h''.of_le (Nat.cast_nonneg _) hd).power 4).raise (by push_cast;linarith)

theorem r17_row_ready : ∀ᶠ H : ℕ in atTop, R17RowReady H := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [r6_large,r17_row_tau,ht.eventually_ge_atTop (rightK 1),ht.eventually
    ((tendsto_rpow_atTop r6_ιpos).eventually_ge_atTop (1/(small*leftDensity)))]
    with H hh hτ hk hd
  letI : R6Large H := hh
  have hH : 1 ≤ H := by exact_mod_cast hh.large.le
  refine ⟨?_,⟨(rightK_pos _).le,?_⟩,⟨div_nonneg zero_le_one
    (mul_nonneg small_pos.le leftDensity_pos.le),hd⟩,hτ⟩
  · have h := (hh.small.trans (r6_mono (H:=H)
      (show r6ι ≤ 4/1000000 by unfold r6ι;norm_num))).trans (Nat.le_ceil _)
    exact_mod_cast (show (2:ℝ) ≤ (r4E H:ℝ) by exact (by norm_num : (2:ℝ) ≤ 64).trans h)
  rw [Real.rpow_two,sq]
  exact (rightK_growth hH).trans (mul_le_mul_of_nonneg_right hk (by positivity))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17RowSumTau

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
open R15 BilateralLocal.Petersson
open R15Spec (small small_pos)
noncomputable section
variable {H k i P : ℕ} [hh : R6Large H] {F X D : ℝ}

omit hh in
theorem r17_row_divisors {n : ℕ} (hn : 0 < n) (h : (n:ℝ) ≤ (H:ℝ)^(128:ℝ)) :
    n.divisors.card ≤ r3Tau (H^128) := by
  have he : (H:ℝ)^(128:ℝ) = ((H^128:ℕ):ℝ) := by
    rw [show (128:ℝ) = ((128:ℕ):ℝ) by norm_num,Real.rpow_natCast,Nat.cast_pow]
  exact r3Tau_bound hn (Nat.cast_le.mp (h.trans_eq he))

theorem r17_row_cutoff (hF : R6Up H F 1) (hX : R6Up H X 1) (hD : R6Up H D 1)
    (hi : (2:ℝ)^i ≤ H) :
    R6Up H (2^i*(F*(X*D))) 4 ∧ R6Up H (2*(F*(X*D))) 4 := by
  have h₀ : R6Up H (2^i) 1 := ⟨by positivity,by rw [Real.rpow_one];exact hi⟩
  have h₂ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hJ := hF.times (hX.times hD)
  exact ⟨(h₀.times hJ).raise (by norm_num),(h₂.times hJ).raise (by unfold r6ι;norm_num)⟩

theorem r17_row_overlap (hF : R6Up H F 1) (hX : R6Up H X 1) (hD : R6Up H D 1)
    (hi : (2:ℝ)^i ≤ H) (hp : 0 < P) : (2:ℝ)^i*(F*(X*D))/P ≤ (H:ℝ)^16 := by
  have h := (r17_row_cutoff hF hX hD hi).1
  refine (div_le_self h.nn (show 1 ≤ (P:ℝ) by exact_mod_cast hp)).trans ?_
  rw [←Real.rpow_natCast (H:ℝ) 16]
  exact (h.raise (b:=((16:ℕ):ℝ)) (by norm_num)).le

set_option maxHeartbeats 800000 in
theorem r17_row_range (hr : R17RowReady H) (hH : H = 2^k)
    (hf : 0 < F) (hx : 0 < X) (hd : 1 ≤ D)
    (hF : R6Up H F 1) (hX : R6Up H X 1) (hD : R6Up H D 1) (hi : (2:ℝ)^i ≤ H) :
    R6Up H (rightRange H i k F X D) 128 := by
  have h₀ : R6Up H (2^i) 1 := ⟨by positivity,by rw [Real.rpow_one];exact hi⟩
  have h₂ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h₄ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hl : R6Up H (2^k) 1 := ⟨by positivity,by rw [Real.rpow_one,hH];push_cast;rfl⟩
  have hC : R6Up H (rightC i F) 3 :=
    (h₀.times (h₂.times hF)).raise (by unfold r6ι;norm_num)
  obtain ⟨hJ,hV⟩ := r17_row_cutoff hF hX hD hi
  have hd' := zero_lt_one.trans_le hd
  have hA : R6Up H (1/lowHeight small (2^i*(F*(X*D)))) 5 := by
    rw [show 1/lowHeight small (2^i*(F*(X*D))) =
      1/(small*leftDensity)*(2^i*(F*(X*D))) by
      have := small_pos
      unfold lowHeight leftDensity
      field_simp]
    exact (hr.density.times hJ).raise (by unfold r6ι;norm_num)
  have hK := ((h₄.times (hr.kernel.power 2)).times hC).over
    (show (H:ℝ)^(0:ℝ) ≤ D by simpa)
  have hB := ((hK.times hl).times hl).plus (r6_unit H) (c:=10)
    (by unfold r6ι;norm_num) (by norm_num)
  have h₁ := (hC.power 2).plus (hA.times hB) (c:=16)
    (by norm_num) (by unfold r6ι;norm_num)
  have h₃ := h₁.plus ((h₄.times hX).times hC) (c:=17)
    (by unfold r6ι;norm_num) (by unfold r6ι;norm_num)
  exact (h₃.plus hV (c:=18) (by unfold r6ι;norm_num) (by norm_num)).raise (by unfold r6ι;norm_num)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17RowSumLevel

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {H M N Q D R e z : ℕ} [hh : R6Large H]
    {s : Bool} {x : R6Axis} {r r' : ℕ × ℕ}

theorem r17_row_rpos (h : R6Fit H M N Q D R s x) : 0 < R :=
  Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.r)

theorem r17_row_wide (h : R6Fit H M N Q D R s x) :
    (H:ℝ)^x.wide = (R:ℝ)*r5WSize (!s) R := by
  rw [R6Axis.wide,Real.rpow_add r6_pos,h.r,h.t]

theorem r17_row_X (hg : 0 < r17RowG r r') (x : R6Axis) :
    (H:ℝ)^(x.wide-r6Log H (r17RowG r r')) = (H:ℝ)^x.wide/r17RowG r r' := by
  rw [Real.rpow_sub r6_pos,r6_log_eq hg]

theorem r17_row_z_eq (h : R6Fit H M N Q D R s x)
    (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e) :
    (H:ℝ)^(r6Log H (r17RowZ r r')) = ((r17RowL r r').gcd (r17RowR r r'):ℝ) := by
  have hR := r17_row_rpos h
  have hg := r17_row_g_pos hR hr r'
  have hl := (r17_row_widths hR hr hr').1.1
  have ht := r5_wsize_pos (!s) hR
  have hL := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hl)
  exact r6_log_eq (Nat.gcd_pos_of_pos_left _ hL)

theorem r17_row_aux_up (h : R6Fit H M N Q D R s x)
    (he : e ∈ r4Aux H N) (hz : z = 1 ∨ z = e) : R6Up H z (x.a+2*r6ι) := by
  have hz' : z ≤ e := by rcases hz with rfl|rfl;exact r4_aux_pos he;exact le_rfl
  have hu := hz'.trans (r4_zero_aux_mem he).2
  exact (((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times h.e').of_le
    (Nat.cast_nonneg z) (by exact_mod_cast hu)).raise (by linarith)

theorem r17_row_g_up (h : R6Fit H M N Q D R s x)
    (hr : r ∈ r5PhysP s H R e) (r' : ℕ × ℕ) (he : e ∈ r4Aux H N) (hz : z = 1 ∨ z = e) :
    R6Up H (z*r17RowG r r':ℕ) (r6Log H (r17RowG r r')+x.a+2*r6ι) := by
  have hg := r17_row_g_pos (r17_row_rpos h) hr r'
  rw [Nat.cast_mul]
  exact ((r17_row_aux_up h he hz).times (r6_from_eq (r6_log_eq hg))).raise (by linarith)

theorem r17_row_p_bounds (h : R6Fit H M N Q D R s x)
    (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e)
    (he : e ∈ r4Aux H N) (hz : z = 1 ∨ z = e) :
    let γ := r6Log H (r17RowG r r')
    let P := (r.1*r'.1)*(z*r.2.lcm r'.2)
    (H:ℝ)^(2*x.wide-γ) ≤ P ∧ R6Up H P (2*x.wide-γ+x.a+4*r6ι) := by
  intro γ P
  have hR := r17_row_rpos h
  have hg := r17_row_g_pos hR hr r'
  have hx := r17_row_X (H:=H) hg x
  have hz' : 0 < z := by rcases hz with rfl|rfl;exact one_pos;exact r4_aux_pos he
  have h₁ : (H:ℝ)^γ ≤ (↑(z*r17RowG r r':ℕ):ℝ) := by
    rw [show (H:ℝ)^γ = r17RowG r r' from r6_log_eq hg]
    exact_mod_cast Nat.le_mul_of_pos_left _ hz'
  obtain ⟨hl,hr',_⟩ := r17_row_widths hR hr hr'
  rw [r17_row_wide h] at hx
  have hlow := r6_lower_mul (r6_lower_mul h₁ (hx.le.trans hl.1)) (hx.le.trans hr'.1)
  have hX := (r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).times (r6_from_eq hx)
  have hhigh := ((r17_row_g_up h hr r' he hz).times
    (hX.of_le (Nat.cast_nonneg _) hl.2)).times (hX.of_le (Nat.cast_nonneg _) hr'.2)
  unfold P
  rw [r17_row_level hg z,Nat.cast_mul,Nat.cast_mul (z*r17RowG r r')]
  constructor
  · exact (r6_mono (by unfold γ; linarith)).trans hlow
  exact hhigh.raise (by unfold γ;linarith)

omit hh in
theorem r17_row_odd (h : R17RowReady H)
    (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e)
    (he : e ∈ r4Aux H N) (hz : z = 1 ∨ z = e) :
    Odd (r.1*r'.1) ∧ Odd (z*r.2.lcm r'.2) := by
  have ho := r6_P_arith hr
  have ho' := r6_P_arith hr'
  have hd : r.2.lcm r'.2 ∣ r.2*r'.2 := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hz' : Odd z := by rcases hz with rfl|rfl;simp;exact r6_aux_odd h.aux he
  exact ⟨ho.1.mul ho'.1,hz'.mul ((ho.2.1.mul ho'.2.1).of_dvd_nat hd)⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R16SmoothLoss

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open R15Spec (allowance allowance_ge)
noncomputable section

variable {P T T₀ e k l τ h n m : ℕ} {J : ℝ}

theorem LeftTau.mono_T (h : LeftTau T₀ e k l τ) (ht : T ≤ T₀) : LeftTau T e k l τ := by
  intro i hi hr
  have hc := zero_le_one.trans leftDivConst_ge
  apply h i hi
  refine hr.trans ?_
  gcongr

theorem LeftTau.card (h : LeftTau T e k l τ) (he : 0 < e) :
    (2^k*e).divisors.card ≤ τ := by
  have ha : 0 < 2^k*e := by positivity
  have h₁ : 1 ≤ ((2^k*e:ℕ):ℝ) := by exact_mod_cast ha
  have h₂ : (1:ℝ) ≤ 1+T := by simp
  have h₃ : (1:ℝ) ≤ 2^l := one_le_pow₀ (by norm_num)
  apply h _ ha
  exact ((le_self_pow₀ h₁ (by norm_num : (2:ℕ) ≠ 0)).trans (le_mul_of_one_le_left
    (sq_nonneg _) (one_le_mul_of_one_le_of_one_le leftDivConst_ge
    (one_le_pow₀ h₂)))).trans (le_mul_of_one_le_right (by
      have := zero_le_one.trans leftDivConst_ge
      positivity) (one_le_pow₀ h₃))

def leftLoss (P e k l τ : ℕ) (J : ℝ) :=
  ((l:ℝ)+1)^2 * (τ:ℝ)^2 * e.gcd P * ((J+2*2^k*(e:ℝ)^2)/P)

theorem leftLoss_nonneg (hJ : 0 ≤ J) (P e k l τ : ℕ) : 0 ≤ leftLoss P e k l τ J := by
  unfold leftLoss
  positivity

theorem left_factor {t : ℝ} (ht : 1 ≤ t) (hJ : 0 ≤ J) (k e P : ℕ) :
    (J + (1+t)*2^k*(e:ℝ)^2)/P ≤ t*((J+2*2^k*(e:ℝ)^2)/P) := by
  rw [←mul_div_assoc,mul_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply add_le_add (le_mul_of_one_le_left hJ ht)
  rw [←mul_assoc t,←mul_assoc t]
  gcongr
  linarith

theorem left_loss (ho : Odd P) (he : 0 < e) (hJ : 0 ≤ J) (hT : 1 ≤ T)
    (hτ : LeftTau T e k l τ) (ξ : ℝ) :
    leftError P T e k l τ J ξ ≤
      ((1+4*T+|ξ|)^6 * (T:ℝ)) * leftLoss P e k l τ J := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  letI : NeZero P := ⟨ho.pos.ne'⟩
  unfold leftError
  rw [gcd_dyadic ho k e]
  have hu : ((2^k*e).divisors.card:ℝ) ≤ τ := Nat.cast_le.mpr (hτ.card he)
  calc
    _ ≤ (1+4*T+|ξ|)^6 * ((l:ℝ)+1)^2 * τ * τ * e.gcd P *
        ((T:ℝ)*((J+2*2^k*(e:ℝ)^2)/P)) := by
      have := left_factor ht hJ k e P
      gcongr
    _ = _ := by unfold leftLoss;rw [sq (τ:ℝ)];ac_rfl

theorem left_allowance (n m h : ℕ) (ξ : ℂ) :
    allowance n m h ξ = (1+‖ξ‖)^m * (((2^(2*h):ℕ):ℝ)^(2*n)) := by
  unfold allowance
  push_cast
  simp only [←pow_mul]
  ring_nf

theorem left_freq_bound {t : ℝ} (ht : 1 ≤ t) (ξ : ℂ) :
    1+4*t+|Real.pi*ξ.re| ≤ (5+Real.pi)*(1+‖ξ‖)*t := by
  have hπ := Real.pi_pos
  have hz := norm_nonneg ξ
  have hu := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm ξ) hπ.le
  rw [abs_mul,abs_of_pos hπ]
  have hx := mul_le_mul_of_nonneg_left ht hz
  have hv := mul_le_mul_of_nonneg_left hx hπ.le
  linarith [mul_le_mul_of_nonneg_left ht hπ.le]

theorem left_amp (hn : 4 ≤ n) (hm : 6 ≤ m) (h : ℕ) (ξ : ℂ) :
    (1+4*((2^(2*h):ℕ):ℝ)+|Real.pi*ξ.re|)^6 * ((2^(2*h):ℕ):ℝ) ≤
      allowance n m h ξ * (5+Real.pi)^6 := by
  let T : ℝ := ((2^(2*h):ℕ):ℝ)
  have ht : 1 ≤ T := by unfold T;push_cast;exact one_le_pow₀ (by norm_num)
  have ht' := zero_lt_one.trans_le ht
  have hv : 1 ≤ 1+‖ξ‖ := by simp
  rw [left_allowance]
  calc
    _ ≤ ((5+Real.pi)*(1+‖ξ‖)*T)^6 * T :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (left_freq_bound ht ξ) _) ht'.le
    _ = (1+‖ξ‖)^6*T^7*(5+Real.pi)^6 := by rw [mul_pow,mul_pow,pow_succ T 6];ac_rfl
    _ ≤ _ := by
      change _ ≤ (1+‖ξ‖)^m*T^(2*n)*(5+Real.pi)^6
      gcongr
      omega

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16SmoothBudget

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open R15
noncomputable section

variable {P H e k l τ n m h u : ℕ} {J C : ℝ}

theorem left_budget_low (hn : 4 ≤ n) (hm : 6 ≤ m)
    (ho : Odd P) (he : 0 < e) (hJ : 0 < J) (hτ : LeftTau (2^(2*h)) e k l τ)
    (hC : 0 ≤ C) (ξ : ℂ) :
    C*J*(1+leftError P (2^(2*h)) e k l τ J (Real.pi*ξ.re)) ≤
      allowance n m h ξ*((C*(5+Real.pi)^6)*J*(1+leftLoss P e k l τ J)) := by
  have ht := (show 1 ≤ 2^(2*h) from one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))
  have hl := leftLoss_nonneg hJ.le P e k l τ
  have ha := allowance_ge n m h ξ
  have hg := one_le_pow₀ (n:=6) (by linarith [Real.pi_pos] : 1 ≤ 5+Real.pi)
  have hx := left_loss ho he hJ.le ht hτ (Real.pi*ξ.re)
  have he' := hx.trans (mul_le_mul_of_nonneg_right (left_amp hn hm h ξ) hl)
  have hu : 1+leftError P (2^(2*h)) e k l τ J (Real.pi*ξ.re) ≤
      allowance n m h ξ*(5+Real.pi)^6*(1+leftLoss P e k l τ J) := by
    rw [mul_add,mul_one]
    exact add_le_add (one_le_mul_of_one_le_of_one_le ha hg) he'
  exact (mul_le_mul_of_nonneg_left hu (mul_nonneg hC hJ.le)).trans_eq (by ac_rfl)

theorem left_budget_high (hJ : 0 < J) (hu : u ≤ k) (hH : H ≤ 2^(2*h))
    (hQ : 2^k*J/P ≤ (H:ℝ)^(2*n)) (ξ : ℂ) (B : ℝ) (d e l τ m : ℕ) :
    36*overlapConstant*B^2*(J/2^d)*(1+2^(u-d)*(J/2^d)/P) ≤
      allowance n m h ξ*((72*overlapConstant*B^2)*J*(1+leftLoss P e k l τ J)) := by
  have ha := allowance_ge n m h ξ
  have hv : 0 ≤ allowance n m h ξ := zero_le_one.trans ha
  have hb : 0 < overlapConstant := by linarith [overlapConstant_ge]
  have hy : J/2^d ≤ J := div_le_self hJ.le (one_le_pow₀ (by norm_num))
  have hl := leftLoss_nonneg hJ.le P e k l τ
  have hh : 1+2^(u-d)*(J/2^d)/P ≤ 2*allowance n m h ξ := by
    rw [two_mul]
    refine add_le_add ha ?_
    have h₁ := (Nat.sub_le u d).trans hu
    refine le_trans (b:=2^k*J/P) (by gcongr;norm_num) (hQ.trans ?_)
    rw [left_allowance]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hH) (2*n)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp)))
  calc
    _ ≤ 36*overlapConstant*B^2*J*(2*allowance n m h ξ) := by gcongr
    _ = allowance n m h ξ*((72*overlapConstant*B^2)*J) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right hl)) hv

theorem left_inputs :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {P H e k l τ n m j : ℕ} [NeZero P] [NeZero e],
      4 ≤ n → 6 ≤ m → Odd P → e < P → (2:ℝ)^j/e ≤ 2^l →
      LeftTau H e k l τ → (2:ℝ)^k*2^j/P ≤ (H:ℝ)^(2*n) →
      ∀ (σ : ℕ) (t : ℤ),
      LeftInputs P k n m (2^j) (leftBand (2^j)) (r16Left e σ t j 0)
        (C*2^j*(1+leftLoss P e k l τ (2^j))) := by
  obtain ⟨C,hC,h⟩ := r16_left_rows
  obtain ⟨B,hB,hχ⟩ := left_cutoff_bound r16_band.continuous r16_band_support
  let L := C*(5+Real.pi)^6
  let R := 72*overlapConstant*B^2
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith [Real.pi_pos]))
  refine ⟨max L R,hL.trans (le_max_left _ _),?_⟩
  intro P H e k l τ n m j hP he hn hm ho hep hl hτ hQ σ t ξ i u hu d hd
  rw [twist_left]
  have hu' : u ≤ k := by omega
  have hv : 0 ≤ allowance n m i ξ := zero_le_one.trans (allowance_ge _ _ _ _)
  have hJ : 0 < (2:ℝ)^j := by positivity
  have herr := leftLoss_nonneg hJ.le P e k l τ
  have hmono {X : ℝ} (hx : X ≤ max L R) :
      allowance n m i ξ*(X*2^j*(1+leftLoss P e k l τ (2^j))) ≤
      allowance n m i ξ*(max L R*2^j*(1+leftLoss P e k l τ (2^j))) := by gcongr
  rcases le_total (2^(2*i)) H with ht|ht
  · have hτ' := hτ.mono_T ht
    exact (h ho _ e k l τ j σ t (Real.pi*ξ.re) hep hl hτ' u hu' d).mono
      ((left_budget_low hn hm ho (NeZero.pos e) hJ hτ' (zero_le_one.trans hC) ξ).trans
        (hmono (le_max_left L R)))
  · unfold r16Left
    rw [shifted_leftFreq hJ,shifted_leftCoeff]
    exact (left_short_price hχ (show 0 < (2:ℝ)^j/2^d by positivity) (2^(2*i)) e (u-d)
      (Real.pi*ξ.re) (2^d*r16Residue e σ t)).mono
      ((left_budget_high hJ hu' ht hQ ξ B d e l τ m).trans (hmono (le_max_right L R)))

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R17GramPrice

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open R15
noncomputable section

variable {H M N Q D R k J e P ℓ l τ : ℕ} {s : Bool} {x : R6Axis}
    {u γ U : ℝ} [hh : R6Large H]

theorem r17_left_charge (h : R6Fit H M N Q D R s x) (he : e ∈ r4Aux H N)
    (hU : (H:ℝ)^u = U) (hu : u ≤ x.y-γ+10*r6ι)
    (hℓ : (2:ℝ)^ℓ ≤ (H:ℝ)^(2*x.wide-γ)) (hP : (H:ℝ)^(2*x.wide-γ) ≤ P) :
    R6Up H ((U+2*2^ℓ*(e:ℝ)^2)/P) (2*x.a+1/100000) := by
  have h₂ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hk : R6Up H ((2:ℝ)^ℓ) (2*x.wide-γ) := ⟨by positivity,hℓ⟩
  have hE := (r6_fit_e h he).2
  have hv := (h₂.times hk).times (hE.power 2)
  have h₁ : u ≤ 2*x.wide-γ+2*x.a+5*r6η := by
    unfold R6Axis.y at hu
    unfold R6Axis.wide
    unfold r6ι r6η at *
    linarith [x.r0,x.t0,x.a0]
  have h₂' : r6ι+(2*x.wide-γ)+(x.a+2*r6ι)*((2:ℕ):ℝ) ≤
      2*x.wide-γ+2*x.a+5*r6η := by unfold r6ι r6η;norm_num;linarith
  exact (((r6_from_eq hU).plus hv h₁ h₂').over hP).raise (by unfold r6ι r6η;linarith)

theorem r17_left_up (h : R6Fit H M N Q D R s x) (he : e ∈ r4Aux H N)
    (hU : (H:ℝ)^u = U) (hu : u ≤ x.y-γ+10*r6ι)
    (hℓ : (2:ℝ)^ℓ ≤ (H:ℝ)^(2*x.wide-γ)) (hP : (H:ℝ)^(2*x.wide-γ) ≤ P)
    (hl : R6Up H ((l:ℝ)+1) r6ι) (hτ : R6Up H τ r6ι) :
    R6Up H (U * (1 + leftLoss P e ℓ l τ U)) (u+3*x.a+1/1000) := by
  have he' := (r6_fit_e h he).2
  have hg := he'.of_le (Nat.cast_nonneg (e.gcd P))
    (Nat.cast_le.mpr (Nat.gcd_le_left _ (r4_aux_pos he)))
  have hs := r17_left_charge h he hU hu hℓ hP
  have hm := (((hl.power 2).times (hτ.power 2)).times hg).times hs
  have hn := (r6_unit H).plus hm (c:=3*x.a+1/10000) (by linarith [x.a0])
    (by unfold r6ι;norm_num;linarith)
  exact ((r6_from_eq hU).times hn).raise (by unfold r6ι;linarith)

theorem r17_left_up_k (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (he : e ∈ r4Aux H N) (hU : (H:ℝ)^u = U) (hu : u ≤ x.y-γ+10*r6ι)
    (hℓ : (2:ℝ)^ℓ ≤ (H:ℝ)^(2*x.wide-γ)) (hP : (H:ℝ)^(2*x.wide-γ) ≤ P)
    (hτ : R6Up H τ r6ι) :
    R6Up H (U * (1 + leftLoss P e ℓ k τ U)) (u+3*x.a+1/1000) :=
  r17_left_up h he hU hu hℓ hP (hl.index.of_le (by positivity)
    (by linarith [Nat.cast_nonneg (α:=ℝ) k])) hτ

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17GramRatio

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

variable {H M N Q D R C ρ σ : ℕ} {s : Bool} {x : R6Axis}
    {u γ U V f₁ δ : ℝ} [hh : R6Large H]

def r17Gap (x : R6Axis) (f₁ δ γ u : ℝ) :=
  (x.y-γ-u)+(x.f-f₁)+(x.b-δ)

theorem r17_gap_low (hu : u ≤ x.y-γ+10*r6ι) (hf : f₁ ≤ x.f) (hd : δ ≤ x.b+10*r6ι) :
    -20*r6ι ≤ r17Gap x f₁ δ γ u := by
  unfold r17Gap
  linarith

theorem r17_gap_high (hu₀ : 0 ≤ u) (hv : 0 ≤ f₁+x.wide-γ+δ) (hg : 0 ≤ γ) :
    r17Gap x f₁ δ γ u ≤ 8 := by
  unfold R6Axis.wide at hv
  unfold r17Gap R6Axis.y
  have ht : x.t ≤ x.r := by linarith [x.w0,x.wt]
  unfold r6ι r6η
  have ha := x.a1
  unfold r6η at ha
  linarith [x.f2,x.b2,x.r2]

theorem r17_center_lower (h : R6Fit H M N Q D R s x) (hcn : 20 ≤ N*r5WSize s R)
    (hc : C∈r5Centers (N*r5WSize s R)) : (H:ℝ)^(x.n+x.w-r6ι) ≤ C := by
  obtain ⟨_,hC,_⟩ := r5_centers_range hcn hc
  have hx : N*r5WSize s R ≤ 3*C := by omega
  rw [Real.rpow_sub r6_pos,Real.rpow_add r6_pos,h.n,h.w]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos r6_pos _)).mpr
  calc
    _ ≤ 3*(C:ℝ) := by exact_mod_cast hx
    _ ≤ _ := by rw [mul_comm (C:ℝ)];gcongr;exact (by norm_num : (3:ℝ) ≤ 64).trans hh.small

theorem r17_inverse_ratio (h : R6Fit H M N Q D R s x) (hc : C ≤ 3*(N*r5WSize s R))
    (hρ : ρ ≤ 4*R^2) (hσ : (σ:ℝ) ≤ 4*(H:ℝ)^(2*x.t-γ))
    (hU : (H:ℝ)^u = U) (hV : (H:ℝ)^(f₁+x.wide-γ+δ) = V) :
    R6Up H ((σ:ℝ)^2*C^2*ρ/((H:ℝ)*U*V)) (r17Gap x f₁ δ γ u) := by
  have h₄ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hσ' := (h₄.times (r6_exact H (2*x.t-γ))).of_le (Nat.cast_nonneg _) hσ
  have hρ' := (h₄.times ((r6_from_eq h.r).power 2)).of_le (Nat.cast_nonneg ρ)
    (by exact_mod_cast hρ)
  have h₁ := ((hσ'.power 2).times ((r6_fit_C h hc).power 2)).times hρ'
  have h₂ : (H:ℝ)^((1:ℝ)+u+(f₁+x.wide-γ+δ)) ≤ (H:ℝ)*U*V := by
    rw [Real.rpow_add r6_pos,Real.rpow_add r6_pos,Real.rpow_one,hU,hV]
  refine (h₁.over h₂).raise ?_
  unfold r17Gap R6Axis.f R6Axis.b R6Axis.y R6Axis.wide
  push_cast
  unfold r6η r6ι
  linarith [x.wt,x.u0]

theorem r17_direct_ratio (h : R6Fit H M N Q D R s x) (hcn : 20 ≤ N*r5WSize s R)
    (hc : C∈r5Centers (N*r5WSize s R)) (hρ : R^2 ≤ ρ) (hσ : (H:ℝ)^(2*x.t-γ) ≤ σ)
    (hU : (H:ℝ)^u = U) (hV : (H:ℝ)^(f₁+x.wide-γ+δ) = V)
    (hu : u ≤ x.y-γ+10*r6ι) (hf : f₁ ≤ x.f) (hd : δ ≤ x.b+10*r6ι) :
    R6Up H ((H:ℝ)*U*V/((σ:ℝ)^2*C^2*ρ)) (14/1000000) := by
  have hC := r17_center_lower h hcn hc
  have hσ' : (H:ℝ)^(2*x.t-γ+(2*x.t-γ)) ≤ (σ:ℝ)^2 := by
    rw [sq];exact r6_lower_mul hσ hσ
  have hC' : (H:ℝ)^(x.n+x.w-r6ι+(x.n+x.w-r6ι)) ≤ (C:ℝ)^2 := by
    rw [sq];exact r6_lower_mul hC hC
  have hρ' : (H:ℝ)^(x.r+x.r) ≤ ρ := by
    rw [Real.rpow_add r6_pos,h.r,←sq]
    exact_mod_cast hρ
  have h₁ := r6_lower_mul (r6_lower_mul hσ' hC') hρ'
  have hH : R6Up H H 1 := ⟨by positivity,by rw [Real.rpow_one]⟩
  refine (((hH.times (r6_from_eq hU)).times (r6_from_eq hV)).over h₁).raise ?_
  have h₂ : x.u ≤ 11*r6η := by
    rcases x.cut with h|h
    · exact h.2.2.2.2.le
    · rw [h.2.2.2.2];unfold r6η;norm_num
  unfold R6Axis.y at hu
  unfold R6Axis.f at hf
  unfold R6Axis.b at hd
  unfold R6Axis.wide
  unfold r6η r6ι at *
  linarith [x.wt]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17GramShape

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

variable {H M N Q D R C ρ σ k J : ℕ} {s : Bool} {x : R6Axis}
    {u γ U V f₁ δ X A : ℝ} [hh : R6Large H]

theorem r17_inverse_scale (k ρ σ C : ℕ) (hU : 0<U) (hV : 0<V)
    (hρ : 0<ρ) (hσ : 0<σ) (hc : 0<C) :
    (4*Real.pi/xScale ρ σ k C U V)^2 =
      (σ:ℝ)^2*C^2*ρ / (((2^k:ℕ):ℝ)*U*V) := by
  rw [div_pow,r6_box_x_sq k ρ σ C hU hV]
  field_simp

theorem r17_log_scale (hl : R6Slow H k J) (hX : 0<X)
    (hm : R6Up H X (1/100000)) (hi : R6Up H ((4*Real.pi/X)^2) 8) :
    R6Up H (1 + |Real.log X|) (3*r6ι) := by
  have hl' : 0 ≤ Real.log H := Real.log_nonneg hh.large.le
  have hv : R6Up H X⁻¹ 4 := by
    have ha := hi.root
    rw [Real.sqrt_sq (by positivity : 0 ≤ 4*Real.pi/X)] at ha
    refine (ha.of_le (by positivity : 0 ≤ X⁻¹) ?_).raise (by norm_num)
    rw [←one_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hX.le
  have hr := Real.log_le_log hX hm.le
  have hs := Real.log_le_log (inv_pos.mpr hX) hv.le
  rw [Real.log_rpow r6_pos] at hr
  rw [Real.log_inv,Real.log_rpow r6_pos] at hs
  have hu : |Real.log X| ≤ 4*Real.log H := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₄ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have h := (h₄.times hl.log).of_le (abs_nonneg _) hu
  exact ((r6_unit H).plus h (by linarith [r6_ιpos]) le_rfl).raise (by linarith)

theorem r17_shape (hl : R6Slow H k J) (hX : 0<X)
    (hm : R6Up H X (1/100000)) (hi : R6Up H ((4*Real.pi/X)^2) A)
    (hA : -20*r6ι ≤ A) (hA' : A ≤ 8) :
    R6Up H (R15Spec.shape 8 X) (A/4 + 1/1000) := by
  have h₁ := r17_log_scale hl hX hm (hi.raise hA')
  have h₂ := ((r6_unit H).plus hm (by norm_num) le_rfl).power (2*8+4)
  have h₃ : R6Up H (max 1 ((4*Real.pi/X)^2)) (A+20*r6ι) :=
    ⟨by positivity,max_le ((r6_unit H).raise (by linarith : 0 ≤ A+20*r6ι)).le
      (hi.raise (by linarith [r6_ιpos])).le⟩
  refine ((h₁.times h₂).times (h₃.realPower (by norm_num : (0:ℝ)≤1/4))).raise ?_
  unfold r6ι
  norm_num
  linarith

set_option maxHeartbeats 600000 in
theorem r17_shape_up (hk : H = 2^k) (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hcn : 20 ≤ N*r5WSize s R) (hc : C ∈ r5Centers (N*r5WSize s R))
    (hρ : R^2 ≤ ρ) (hρ' : ρ ≤ 4*R^2)
    (hσ : (H:ℝ)^(2*x.t-γ) ≤ σ) (hσ' : (σ:ℝ) ≤ 4*(H:ℝ)^(2*x.t-γ))
    (hU : (H:ℝ)^u = U) (hV : (H:ℝ)^(f₁+x.wide-γ+δ) = V)
    (hu₀ : 0 ≤ u) (hv₀ : 1 ≤ V) (hg : 0 ≤ γ) (hu : u ≤ x.y-γ+10*r6ι)
    (hf : f₁ ≤ x.f) (hd : δ ≤ x.b+10*r6ι) :
    R6Up H (R15Spec.shape 8 (xScale ρ σ k C U V))
      (((x.y-γ-u)+(x.f-f₁)+(x.b-δ))/4+1/1000) := by
  have hR : 0 < R := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.r)
  have hp := (pow_pos hR 2).trans_le hρ
  have hs := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_le hσ)
  have hC := r5_centers_range hcn hc
  have hU' := (Real.rpow_pos_of_pos r6_pos _).trans_eq hU
  have hV' := zero_lt_one.trans_le hv₀
  have hv : 0 ≤ f₁+x.wide-γ+δ :=
    r6_exp_le (H:=H) (by rw [Real.rpow_zero,hV];exact hv₀)
  have hX := xScale_pos hp hs k (Nat.cast_pos.mpr hC.1) hU' hV'
  have ha : R6Up H ((4*Real.pi/xScale ρ σ k C U V)^2) (r17Gap x f₁ δ γ u) := by
    rw [r17_inverse_scale k ρ σ C hU' hV' hp hs hC.1,←hk]
    exact r17_inverse_ratio h hC.2.2 hρ' hσ' hU hV
  refine r17_shape hl hX ?_ ha (r17_gap_low hu hf hd) (r17_gap_high hu₀ hv hg)
  have h₁ := r6_cst (H:=H) (by positivity : 0 ≤ 4*Real.pi) (by linarith [Real.pi_lt_four])
  have h₂ := r17_direct_ratio h hcn hc hρ hσ hU hV hu hf hd
  have h₃ : R6Up H ((xScale ρ σ k C U V)^2) (1/50000) := by
    rw [r6_box_x_sq k ρ σ C hU' hV',←hk]
    exact ((h₁.power 2).times h₂).raise (by unfold r6ι;norm_num)
  have h₄ := h₃.root
  rw [Real.sqrt_sq hX.le] at h₄
  exact h₄.raise (by norm_num)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17Inputs

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped ComplexConjugate FourierTransform SchwartzMap
open R15
variable {H k M N Q D R J B F C e z i b v j ℓ w : ℕ} [hh : R6Large H]
  {s : Bool} {x : R6Axis} {r r' : ℕ × ℕ} {γ f₁ δ u β : ℝ}

def r17Exp (H i : ℕ) := r6Log H (2^i)
theorem r17_exp (i : ℕ) : (H:ℝ)^(r17Exp H i) = (2:ℝ)^i := by
  rw [r17Exp,r6_log_eq (by positivity)];push_cast;rfl

theorem r17_exp_nn (i : ℕ) : 0 ≤ r17Exp H i := r6_log_nn (by positivity)

omit hh in
theorem r17_row_rho (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e) :
    R^2 ≤ r.1*r'.1 ∧ r.1*r'.1 ≤ 4*R^2 := by
  have hx {p : ℕ × ℕ} (hp : p ∈ r5PhysP s H R e) : R ≤ p.1 :=
    (mem_Ico.mp (mem_filter.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).1).1).1).1
  exact ⟨(sq R).le.trans (Nat.mul_le_mul (hx hr) (hx hr')),
    (Nat.mul_le_mul (r5_physP_bounds hr).2.1 (r5_physP_bounds hr').2.1).trans_eq (by ring)⟩

omit hh in
theorem r17_row_cop (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e)
    (hc : r.1.Coprime r'.2) (hc' : r'.1.Coprime r.2) (hz : z=1 ∨ z=e) :
    (r.1*r'.1).Coprime (z*r.2.lcm r'.2) := by
  apply Nat.Coprime.mul_right
  · rcases hz with rfl|rfl
    · simp
    exact (r6_P_arith hr).2.2.1.mul_left (r6_P_arith hr').2.2.1
  have hh := ((r5_physP_bounds hr).2.2.2.1.mul_right hc).mul_left
    (hc'.mul_right (r5_physP_bounds hr').2.2.2.1)
  exact hh.of_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))

theorem r17_row_sigma (h : R6Fit H M N Q D R s x)
    (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e) :
    let γ := r6Log H (r17RowG r r')
    (H:ℝ)^(2*x.t-γ) ≤ r.2.lcm r'.2 ∧ (r.2.lcm r'.2:ℝ) ≤ 4*(H:ℝ)^(2*x.t-γ) := by
  intro γ
  have hR := r17_row_rpos h
  have hg := r17_row_g_pos hR hr r'
  rw [Real.rpow_sub r6_pos,mul_comm (2:ℝ) x.t,
    show (H:ℝ)^(x.t*2) = ((H:ℝ)^x.t)^2 by
      simpa only [Nat.cast_ofNat] using Real.rpow_mul_natCast (Nat.cast_nonneg (α:=ℝ) H) x.t 2,
    h.t,show (H:ℝ)^γ = r17RowG r r' from r6_log_eq hg]
  exact (r17_row_widths hR hr hr').2.2

theorem r17_g_limit (h : R6Fit H M N Q D R s x) (hm : x.middle)
    (hr : r ∈ r5PhysP s H R e) (r' : ℕ × ℕ) :
    x.a + 3*r6ι ≤ 2*x.wide-r6Log H (r17RowG r r') := by
  have hg := r17_row_g_pos (r17_row_rpos h) hr r'
  have hz : r17RowG r r' ≤ 2*r5WSize (!s) R :=
    (Nat.gcd_le_left _ (r6_P_arith hr).2.1.pos).trans (r5_physP_bounds hr).2.2.1
  have hu : r6Log H (r17RowG r r') ≤ r6ι + x.t := by
    apply r6_exp_le (H:=H)
    rw [r6_log_eq hg]
    exact le_trans (by exact_mod_cast hz : (r17RowG r r':ℝ) ≤ 2*r5WSize (!s) R)
      (((r6_cst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times (r6_from_eq h.t)).le)
  have hq := x.q1
  have hd := x.d1
  have hs := x.high
  have ht := hm.1
  have h₀ := x.a1
  have hw := x.t0
  unfold R6Axis.wide
  unfold hbSplit at hq
  split at hq <;> rcases ht with ht|ht <;> unfold r6ι r6η at * <;> linarith

theorem r17_e_lt (h : R6Fit H M N Q D R s x) (hm : x.middle)
    (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e) (he : e ∈ r4Aux H N)
    (hz : z=1 ∨ z=e) : e < (r.1*r'.1)*(z*r.2.lcm r'.2) := by
  have h₀ := r17_g_limit h hm hr r'
  have h₁ := (r6_fit_e h he).2.le
  have h₂ := (r17_row_p_bounds h hr hr' he hz).1
  exact Nat.cast_lt (α:=ℝ) |>.mp
    (h₁.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hh.large
      (by linarith only [h₀,r6_ιpos])).trans_le h₂))

theorem r17_u (h : R6Fit H M N Q D R s x) (he : e ∈ r4Aux H N)
    (hcn : 20 ≤ N*r5WSize s R) (hc : C ∈ r5Centers (N*r5WSize s R))
    {σ : ℕ} (hσ : (σ:ℝ) ≤ 4*(H:ℝ)^(2*x.t-γ))
    (hi : i ∈ r16Steps (r6DispY N e C (r6BoxU H) σ)) :
    r17Exp H i ≤ x.y - γ + 10*r6ι := by
  have h₂ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h₄ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have h₁ := (h₄.times (r6_exact H (2*x.t-γ))).of_le (Nat.cast_nonneg _) hσ
  have hC := r6_fit_C h (r5_centers_range hcn hc).2.2
  have h₃ := (r6_fit_e h he).2.times (h₁.times (h₂.times hC))
  have h₅ := h₂.times ((r6_exact H r6η).times (h₃.over h.n.le))
  apply r6_exp_le (H:=H)
  rw [r17_exp]
  refine (r16_step_le hi).trans ?_
  unfold r6DispY
  push_cast
  exact (h₅.raise (by unfold R6Axis.y;linarith only [x.wt,r6_ιpos])).le

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17GramThreshold

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open R15
noncomputable section

variable {H k e ℓ : ℕ} [hh : R6Large H]

theorem r17_left_tau (hk : H=2^k) (hc : leftDivConst ≤ H) (he : e ≤ H^2) (hℓ : ℓ ≤ k) :
    LeftTau H e ℓ k (r3Tau (H^128)) := by
  intro n hn h
  have hH : R6Up H H 1 := ⟨by positivity,by simp⟩
  have hC := hH.of_le (zero_le_one.trans leftDivConst_ge) hc
  have h₁ := (r6_unit H).plus hH zero_le_one le_rfl
  have h₂ : R6Up H ((2^ℓ:ℕ):ℝ) 1 := hH.of_le (by positivity)
    (by rw [hk];exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hℓ))
  have h₃ := (hH.power 2).of_le (Nat.cast_nonneg e) (by exact_mod_cast he)
  have h₄ : R6Up H ((2:ℝ)^k) 1 := by simpa only [hk,Nat.cast_pow,Nat.cast_ofNat] using hH
  have h₅ := ((hC.times (h₁.power 2)).times ((h₂.times h₃).power 2)).times (h₄.power 2)
  rw [Nat.cast_mul] at h
  have hx : (n:ℝ) ≤ (H:ℝ)^((128:ℕ):ℝ) :=
    h.trans (h₅.raise (by unfold r6ι;norm_num : _ ≤ ((128:ℕ):ℝ))).le
  rw [Real.rpow_natCast,←Nat.cast_pow] at hx
  exact r3Tau_bound hn (Nat.cast_le.mp hx)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17Choose

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped ComplexConjugate FourierTransform SchwartzMap
open R15
variable {H k M N Q D R J B F C e z i b v j ℓ w : ℕ} [hh : R6Large H]
  {s : Bool} {x : R6Axis} {r r' : ℕ × ℕ} {γ f₁ δ u β : ℝ}

def r17Delta (H b v : ℕ) (x : R6Axis) (γ : ℝ) :=
  r17Exp H v - (r17Exp H b + x.wide - γ)

theorem r17_delta (H b v : ℕ) [R6Large H] (x : R6Axis) (γ : ℝ) :
    (H:ℝ)^(r17Exp H b+x.wide-γ+r17Delta H b v x γ) = (2:ℝ)^v ∧
      (2:ℝ)^b*((H:ℝ)^(x.wide-γ)*(H:ℝ)^(r17Delta H b v x γ)) = 2^v := by
  have hu : r17Exp H b+x.wide-γ+r17Delta H b v x γ = r17Exp H v := by unfold r17Delta;ring
  refine ⟨by rw [hu,r17_exp],?_⟩
  rw [← r17_exp (H:=H) b,←Real.rpow_add r6_pos,←Real.rpow_add r6_pos,←r17_exp (H:=H) v]
  exact congrArg (fun a : ℝ => (H:ℝ)^a) (by linarith only [hu])

theorem r17_delta_le (h : R6Fit H M N Q D R s x)
    (hr : r ∈ r5PhysP s H R e)
    (hv : v ∈ r17Cells k (r17Span b B (r17X s R r r'))) :
    let γ := r6Log H (r17RowG r r')
    (H:ℝ)^(r17Delta H b v x γ) ≤ 64*B := by
  intro γ
  have hg := r17_row_g_pos (r17_row_rpos h) hr r'
  have he : r17X s R r r' = (H:ℝ)^(x.wide-γ) := by
    rw [r17X,r17_row_X hg x,r17_row_wide h]
  have h₁ := (mem_filter.mp hv).2
  rw [r17Span,he,←(r17_delta H b v x γ).2] at h₁
  have hh₀ : (0:ℝ) < H := r6_pos
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (2:ℝ)^b*(H:ℝ)^(x.wide-γ))
  exact le_trans (by rw [mul_assoc]) (h₁.trans_eq (by ring))

theorem r17_choose (hk : H = 2^k) (h : R6Fit H M N Q D R s x)
    (hm : x.middle) (hr : r ∈ r5PhysP s H R e)
    (hF : R6Up H F x.f) (hB : R6Up H B x.b) (hb : b ∈ r17Slices k F)
    (hv : v ∈ r17Cells k (r17Span b B (r17X s R r r'))) :
    let γ := r6Log H (r17RowG r r')
    let δ := r17Delta H b v x γ
    r17Exp H b ≤ x.f ∧ δ ≤ x.b+10*r6ι ∧ 0 ≤ r17Exp H b+x.wide-γ+δ ∧
      ∃ j ℓ w, R17Shift H k j ℓ w x (x.b+10*r6ι) (r17Exp H b) γ δ := by
  intro γ δ
  have hh₁ : (2:ℝ)^b ≤ F := by exact_mod_cast (mem_filter.mp hb).2
  have hf : r17Exp H b ≤ x.f := r6_exp_le (H:=H) (by rw [r17_exp]; exact hh₁.trans hF.le)
  have hD := r17_delta_le h hr hv
  have h₁ := (r6_cst (by norm_num : (0:ℝ)≤64) le_rfl).times hB
  have hd : δ ≤ x.b+10*r6ι := r6_exp_le (H:=H) (hD.trans
    (h₁.raise (by linarith only [r6_ιpos])).le)
  have h₀ : 0 ≤ r17Exp H b+x.wide-γ+δ := by
    unfold δ r17Delta
    linarith only [r17_exp_nn (H:=H) v]
  have hg : 0 ≤ γ := r6_log_nn (r17_row_g_pos (r17_row_rpos h) hr r')
  exact ⟨hf,hd,h₀,r17_shift_exists hk hm le_rfl (r17_exp_nn b) hf hd hg
    (by unfold γ;linarith only [r17_g_limit h hm hr r',x.a0,r6_ιpos]) h₀⟩

theorem r17_i_le (hk : H = 2^k) (hg : 0 ≤ γ) (hu : r17Exp H i ≤ x.y-γ+10*r6ι) : i ≤ k := by
  have hy : x.y-γ+10*r6ι ≤ 1 := by
    have h₁ := x.a1
    unfold R6Axis.y r6ι r6η
    unfold r6η at h₁
    linarith only [h₁,x.wt,x.r2,x.w0,hg]
  have h₀ := r6_mono (H:=H) (hu.trans hy)
  rw [r17_exp,Real.rpow_one,hk] at h₀
  push_cast at h₀
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp h₀

theorem r17_left_ready (hk : H = 2^k) (h : R6Fit H M N Q D R s x)
    (he : e ∈ r4Aux H N) (hc : leftDivConst ≤ H)
    (hshift : R17Shift H k j ℓ w x β f₁ γ δ)
    {P : ℕ} (hP : (H:ℝ)^(2*x.wide-γ) ≤ P) (hi : i ≤ k) :
    (2:ℝ)^i/e ≤ 2^k ∧ LeftTau H e ℓ k (r3Tau (H^128)) ∧
    (2:ℝ)^ℓ*2^i/P ≤ (H:ℝ)^16 := by
  have hp := (Real.rpow_pos_of_pos r6_pos _).trans_le hP
  have h₀ : (2:ℝ)^i ≤ 2^k := pow_le_pow_right₀ (by norm_num) hi
  have h₁ : (1:ℝ) ≤ e := by exact_mod_cast r4_aux_pos he
  have h₂ : e ≤ H^2 := by
    have hu := (r6_fit_e h he).2.raise (b:=2) (by
      have hx := x.a1
      unfold r6η at hx
      unfold r6ι; linarith)
    have hv := hu.le
    norm_num at hv
    exact_mod_cast hv
  refine ⟨(div_le_self (by positivity) h₁).trans h₀,r17_left_tau hk hc h₂ (by have := hshift.sum;omega),?_⟩
  rw [mul_comm, mul_div_assoc]
  calc
    _ ≤ (2:ℝ)^i := mul_le_of_le_one_right (by positivity) ((div_le_one hp).mpr (hshift.l.trans hP))
    _ ≤ 2^k := h₀
    _ = (H:ℝ) := by rw [hk];push_cast;rfl
    _ ≤ _ := le_self_pow₀ hh.large.le (by norm_num)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17SpecOff

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

open R15
variable {P G L R j l τ : ℕ} {F X D B W A E E' C c : ℝ}

def rowOff (E E' C : ℝ) :=
  let K := rightK 1
  (128*(K^2)^2*(2*K)) * (22*K^2)^2 * (C*E*E')^2 * (1+4+|Real.pi|)^6 * 64 * 4

theorem rowOff_nn (E E' C : ℝ) : 0 ≤ rowOff E E' C := by
  have := rightK_pos 1
  unfold rowOff
  dsimp only
  positivity

theorem row_error_exact (j l τ P L R : ℕ) (F D B W E E' C : ℝ) :
    rightError 1 (j+1) l τ P L R F D Real.pi (64*B) W (C*E*E') =
      rowOff E E' C * ((((rightC (j+1) F+D)^2*F*(64*B))/P) * F*B*(L.gcd R) *
        ((τ:ℝ)^3 * P.divisors.card) * ((l:ℝ)+1)^4 * (1+W)^6) := by
  unfold rowOff rightError rightFee rightCharge
  dsimp only
  rw [left_grids_card]
  push_cast
  rw [mul_one]
  generalize rightC (j+1) F + D = d
  generalize 1+4+|Real.pi| = a
  generalize 1+W = b
  generalize (l:ℝ)+1 = g
  ring

theorem row_error (hF : 0 < F) (hD : 1 ≤ D) (hB : 0 < B) (hc : 1 ≤ c)
    (hτ : P.divisors.card ≤ τ)
    (hOff : (rightC (j+1) F+D)^2*F*(64*B) ≤ c*P*D*G)
    (l L R : ℕ) (W E E' C : ℝ) :
    rightError 1 (j+1) l τ P L R F D Real.pi (64*B) W (C*E*E') ≤
      rowOff E E' C * (c*rowSize l τ G L R F B D W) := by
  have hc' := zero_lt_one.trans_le hc
  have hD' := zero_lt_one.trans_le hD
  have ht : (τ:ℝ)^3 * P.divisors.card ≤ (τ:ℝ)^4 := by
    rw [pow_succ (τ:ℝ) 3]
    gcongr
  have hu : ((rightC (j+1) F+D)^2*F*(64*B))/P ≤ c*D*G := by
    rcases eq_or_ne P 0 with h|h
    · rw [h,Nat.cast_zero,div_zero]
      positivity
    have hp : 0 < (P:ℝ) := by positivity
    exact (div_le_iff₀ hp).mpr (hOff.trans_eq (by ring))
  rw [row_error_exact]
  refine mul_le_mul_of_nonneg_left ?_ (rowOff_nn E E' C)
  refine le_trans (b:=c*D*G*F*B*(L.gcd R)*(τ:ℝ)^4*((l:ℝ)+1)^4*(1+W)^6) ?_ ?_
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hu hF.le) hB.le) (Nat.cast_nonneg _))
        ht (by positivity) (by positivity)) (by positivity)) (by positivity)
  · unfold rowSize rowCore
    rw [max_eq_right hD]
    exact le_of_eq (by generalize (l:ℝ)+1 = a;generalize 1+W=b;ring)

def rowConstant (A E E' C : ℝ) :=
  let K := overlapConstant
  max (2*K*rowDiag A E E') (K*(2*(rowDiag A E E'+rowOff E E' C+axisDiag A E E')))

theorem rowConstant_nn (A E E' C : ℝ) : 0 ≤ rowConstant A E E' C := by
  have ho : 0 ≤ overlapConstant := by linarith [overlapConstant_ge]
  exact le_trans (show 0 ≤ 2*overlapConstant*rowDiag A E E' by unfold rowDiag; positivity)
    (le_max_left _ _)

theorem row_long (hF : 0 < F) (hX : 0 < X) (hB : 0 < B) (hW : 0 ≤ W)
    (hG : 0 < G) (hL : 0 < L) (hBX : B ≤ G*X) (hc : 1 ≤ c) (hD : 1 ≤ D)
    (hQ : (2:ℝ)^(j+1)*(F*(X*D))/P ≤ c*max 1 D)
    (hτ : P.divisors.card ≤ τ)
    (hOff : (rightC (j+1) F+D)^2*F*(64*B) ≤ c*P*D*G)
    (l R : ℕ) (A E E' C : ℝ) :
    rightBudget j l τ P L R F X D (64*B) A E E' W C ≤
      rowConstant A E E' C * (c*rowSize l τ G L R F B D W) := by
  have hc' := zero_lt_one.trans_le hc
  have ho : 0 ≤ overlapConstant := by linarith [overlapConstant_ge]
  have hZ := rowSize_nn hF hB l τ G L R D W
  have h₁ := row_diag hF hX hB hW hG hL hBX l τ R D A E E'
  rw [max_eq_right hD] at h₁
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hZ hc)
    (by unfold rowDiag; positivity))
  have h₂ := row_error hF hD hB hc hτ hOff l L R W E E' C
  have h₃ := row_axes hF hX hB hW hG hL hc hQ l τ R A E E'
  unfold rowConstant
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hc'.le hZ))
  simp only [mul_assoc overlapConstant, mul_assoc (2:ℝ),add_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h₁' h₂) h₃) (by norm_num)) ho

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R17SpecWindow

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

open R15

set_option maxHeartbeats 600000 in
theorem window :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {P G L R j l τ H B : ℕ} [NeZero P] {F X D c θ φ W : ℝ}
      {S : Finset ℕ} {α : ℤ}, |α| = 1 →
      RightRange P G L R j l τ H F X D B c S → (64*B:ℝ)*|θ| ≤ W → (64*B:ℝ)*|φ| ≤ W →
      let V := F*(X*D)
      RightInputs P j 8 6 V (leftBand V) (r17Vector B S α L R θ φ V)
        (K * (c*rowSize l τ G L R F B D W)) := by
  obtain ⟨A,hA,hχ⟩ := left_cutoff_bound r16_band.continuous r16_band_support
  obtain ⟨E,hE,hψ⟩ := r17_window
  obtain ⟨C,hC,hh⟩ := right_long r16_band r16_band_support
  let K := rowConstant A E E C
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro P G L R j l τ H B _ F X D c θ φ W S α ha hd ht hp V
  have hW : 0 ≤ W := (mul_nonneg (by positivity) (abs_nonneg _)).trans ht
  have hB := zero_lt_one.trans_le hd.b
  have hL := Nat.cast_pos.mp (hd.size.trans_le hd.left)
  have hM := rowSize_nn hd.pos hB l τ G L R D W
  have hZ := mul_nonneg (zero_le_one.trans hd.c1) hM
  have hw : ∀ f ∈ S, ‖(fun _ : ℕ => (1:ℂ)) f‖ ≤ 1 := fun f _ => by simp
  refine RightInputs.mono ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 K) hZ)
  rcases le_or_gt D 1 with h|h
  · obtain ⟨hs,hτ⟩ := hd.short h
    have hB' : (1:ℝ) ≤ 64*B := by linarith [hd.b]
    have hi := right_short (P:=P) hd.d h hB' hd.size hd.left hd.pos hs hw ha hτ hχ
      hψ.value hψ.value (-θ) (-φ) R j 8 6
    exact hi.mono ((row_short hd.pos hd.size hB hW hd.g hL hd.bx hd.c1 h hd.overlap
      l τ R A E E).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hZ))
  · obtain ⟨hr,hb,h₀,hτ,h₁⟩ := hd.long h
    have hi := hh (n:=8) (m:=6) (by decide) (by decide) hr h₀ hχ hψ hψ ha
      (θ:=-θ) (φ:=-φ) hb (by simpa using ht : (64*B:ℝ)*|-θ| ≤ W)
      (by simpa using hp) hw
    exact hi.mono (row_long hd.pos hd.size hB hW hd.g hL hd.bx hd.c1 h.le hd.overlap
      hτ h₁ l R A E E C)

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R16SmoothTail

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r16_tail_difference (f : ℤ → ℂ) (hf : Summable f) {Y : ℝ} (hy : 0 ≤ Y) :
    r3Nonzero f - r16Smooth Y f = ∑' m : ℤ,
      if Y < |(m:ℝ)| then f m * (1-r16Amplitude Y m) else 0 := by
  obtain ⟨hs,he⟩ := r16_smooth_tsum Y f
  have h : Summable (fun m : ℤ => if m = 0 then 0 else f m) :=
    by
      apply Summable.of_norm
      refine hf.norm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      by_cases h : m = 0 <;> simp [h]
  rw [r3Nonzero,←he,←h.tsum_sub hs]
  apply tsum_congr
  intro m
  by_cases hm : m = 0
  · simp [hm,r16_amplitude_zero,not_lt_of_ge hy]
  rw [ite_eq_right hm]
  by_cases hn : Y < |(m:ℝ)|
  · rw [ite_eq_left hn];ring
  rw [ite_eq_right hn,r16_amplitude_low hm (not_lt.mp hn),one_mul,sub_self]

theorem r16_tail {e σ c ρ : ℕ} [NeZero e] (hp : 0 < σ*c)
    (H y : ℤ) (G : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 < N) (k : ℕ) {A Y : ℝ} (ha : 0 < A)
    (hy : A * (((e * (σ*c) : ℕ) : ℝ) / N) ≤ Y) :
    let F := r3Dual e σ c ρ H y G N
    ‖r3Nonzero F - r16Smooth Y F‖ ≤
      r3TailCost G k ((σ*c:ℕ):ℝ) (((e*(σ*c):ℕ):ℝ)/N) A := by
  intro F
  let : NeZero (σ*c) := ⟨hp.ne'⟩
  let L := ((e * (σ*c) : ℕ) : ℝ) / N
  have hl : 0 < L := div_pos (by exact_mod_cast Nat.mul_pos (NeZero.pos e) hp) hN
  have hh := (mul_pos ha hl).le.trans hy
  let W (j : ℤ) := ZMod.stdAddChar ((j : ZMod e) * (σ : ZMod e)⁻¹) *
    kloostermanSum (σ*c) (j : ZMod (σ*c)) (((H*y : ℤ) : ZMod (σ*c)) *
      (ρ : ZMod (σ*c))⁻¹)
  have hw (j : ℤ) : ‖W j‖ ≤ ((σ*c:ℕ):ℝ) := by
    have hz {q : ℕ} [NeZero q] (z : ZMod q) : ‖ZMod.stdAddChar z‖ = 1 :=
      (ZMod.toCircle _).norm_coe
    rw [show W j = ZMod.stdAddChar ((j : ZMod e) * (σ : ZMod e)⁻¹) * kloostermanSum (σ*c) (j : ZMod (σ*c)) (((H*y : ℤ) : ZMod (σ*c)) * (ρ : ZMod (σ*c))⁻¹) from rfl, norm_mul, hz, one_mul]
    unfold kloostermanSum
    refine (norm_sum_le _ _).trans ?_
    simp only [hz, sum_const, card_univ, nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient]
    exact Nat.cast_le.mpr (Nat.totient_le _)
  have hW (j : ℤ) : ‖W j * (1-r16Amplitude Y j)‖ ≤ ((σ*c:ℕ):ℝ) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (r16_amplitude_bound Y j)).trans (hw j)
  rw [r16_tail_difference F (r3_summable e σ c ρ H y G hN) hh]
  simpa only [F,r3Dual,dite_eq_left hp,W,L,r3TailCost,mul_assoc] using
    norm_r3Completion_tail_le G k hl ha (Nat.cast_nonneg _) hy _ hW

theorem r16_mode_tail {e C σ ρ n Q : ℕ} [NeZero e] (hσ : 0 < σ) (hC : 0 < C)
    (hQ : σ * (2*C) ≤ Q)
    (H s : ℤ) (U : Finset ℕ) (hu : U ⊆ Icc C (2*C)) (a : ℕ → ℝ)
    {W : ℝ} (hw : 0 ≤ W) (ha : ∀ c ∈ U, |a c| ≤ W)
    (G : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 < N) (k : ℕ)
    {Z : ℝ} (hz : 0 < Z) (Y : ℕ → ℝ)
    (hy : Z * (((e * (σ*(2*C)) : ℕ) : ℝ) / N) ≤ Y σ) :
    ‖r3Mode e H s U a G N (n,ρ,σ) r3Nonzero -
      r3Mode e H s U a G N (n,ρ,σ) (r16Smooth (Y σ))‖ ≤
      (U.card : ℝ) * (W * r3TailCost G k Q (((e*Q:ℕ):ℝ)/N) Z) := by
  let V := U.filter fun c => ρ.Coprime (σ*c)
  let M := r3TailCost G k Q (((e*Q:ℕ):ℝ)/N) Z
  have hM : 0 ≤ M := by
    have hC := apply_nonneg (SchwartzMap.seminorm ℝ (k + 2) 0) (𝓕 G)
    unfold M r3TailCost
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  rw [r3Mode, r3Mode, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _c ∈ V, W * M := by
      apply sum_le_sum
      intro c hc
      obtain ⟨hc', _⟩ := mem_filter.mp hc
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hu hc')
      have hp := Nat.mul_pos hσ (hC.trans_le h₁)
      have hs := Nat.mul_le_mul_left σ h₂
      have hs' := hs.trans hQ
      have hy' : Z * (((e * (σ*c) : ℕ) : ℝ) / N) ≤ Y σ := by
        refine LE.le.trans ?_ hy
        gcongr
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (ha c hc') ?_ (norm_nonneg _) hw
      exact (r16_tail (ρ := ρ) hp H (s*n) G hN k hz hy').trans
        (r3_tail_mono G k hz (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast hs')
          (by gcongr))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

def r16Truncated (e : ℕ) [NeZero e] (H s : ℤ) (U : Finset ℕ) (a : ℕ → ℝ)
    (G : 𝓢(ℝ, ℂ)) (N : ℝ) (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ))
    (ξ : ℤ → ℕ × ℕ → ℂ) (Y : ℕ → ℝ) : ℂ :=
  ∑ j ∈ r3J B A P s, r3β B A P s ξ j * r3Mode e H s U a G N j (r16Smooth (Y j.2.2))

 
 
theorem r16_total_tail {F R D K C e : ℕ} [NeZero e] (hR : 0 < R) (hD : 0 < D)
    (hK : R ≤ K * D) (hC : 0 < C) (H : ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (U : Finset ℕ) (hU : U ⊆ Icc C (2*C))
    (a : ℕ → ℝ) {W : ℝ} (hW : 0 ≤ W) (ha : ∀ c ∈ U, |a c| ≤ W)
    (G : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 < N)
    (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ))
    (hF : A ⊆ Icc 1 F) (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D))
    (hX : ∀ r ∈ P, ∀ r' ∈ P, (r.1 * r'.1).Coprime (r.2 * r'.2))
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1)
    (k : ℕ) {Z : ℝ} (hz : 0 < Z) (Y : ℕ → ℝ)
    (hy : ∀ σ ∈ Icc D (4*D^2), Z * (((e * (σ*(2*C)) : ℕ) : ℝ) / N) ≤ Y σ) :
    let Q : ℕ := 4*D^2 * (2*C)
    ‖r3Combined e H s U a G N B A P ξ r3Nonzero -
      r16Truncated e H s U a G N B A P ξ Y‖ ≤
      64 * (F:ℝ) * B^2 * R^2 * D^2 *
        (U.card * (W * r3TailCost G k Q (((e*Q:ℕ):ℝ)/N) Z)) := by
  intro Q
  let M := U.card * (W * r3TailCost G k Q (((e*Q:ℕ):ℝ)/N) Z)
  have hM : 0 ≤ M := by
    have hC := apply_nonneg (SchwartzMap.seminorm ℝ (k + 2) 0) (𝓕 G)
    unfold M r3TailCost
    exact mul_nonneg (by positivity) (mul_nonneg hW (mul_nonneg (by positivity)
      (tsum_nonneg fun _ => by positivity)))
  rw [r3Combined, r16Truncated, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ r3J B A P s, ‖r3β B A P s ξ j‖ * M := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨_, _, _, hσ, _⟩ := r3_support hR hD hK B A P s hF hP hX j hj
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (r16_mode_tail (hD.trans_le (mem_Icc.mp hσ).1) hC
        (Nat.mul_le_mul_right _ (mem_Icc.mp hσ).2) H s U hU a hW ha G hN k hz Y (hy _ hσ))
        (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (r3_mass_dyadic hR hD B A P hs hF hP ξ hξ) hM

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R16SmoothRows

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal R15
noncomputable section

def r16GeoRow (e : ℕ) [NeZero e] (H : ℕ) (s : ℤ) (U : Finset ℕ)
    (a : ℕ → ℝ) (G : 𝓢(ℝ,ℂ)) (N : ℝ) (p : ℕ × ℕ) (T : Finset ℕ) (b : ℕ → ℂ)
    (j : ℕ) (t : ℤ) :=
  r3GeoBox p.1 p.2 s t H U (leftBand (2^j)) T (r3GeoWeight e p.2 a G N t)
    (r16Left e p.2 t j 0) b

theorem r16_signed_geo {e ρ σ : ℕ} [NeZero e] (hρ : 0<ρ) (hσ : 0<σ)
    (s : ℤ) {t : ℤ} (ht : t=1 ∨ t= -1) (H j : ℕ) (U T : Finset ℕ)
    (hu : ∀ c ∈ U,0<c) (a : ℕ → ℝ) (G : 𝓢(ℝ,ℂ)) (N : ℝ) (b : ℕ → ℂ) :
    (∑ n ∈ T, star (b n) * r3Mode e H s U a G N (n,ρ,σ) (r16Side t j)) =
      r3Norm e ρ N * r16GeoRow e H s U a G N (ρ,σ) T b j t := by
  rw [r16GeoRow,r3GeoBox,sum_comm (s:=leftBand (2^j)) (t:=T),mul_sum]
  refine sum_congr rfl fun n _ => ?_
  unfold r3Mode r16Side
  simp only [mul_sum]
  rw [sum_comm (t:=leftBand (2^j))]
  refine sum_congr rfl fun m _ => ?_
  simp only [show ∀ c : ℕ, (a c:ℂ) * (r16Band (m/2^j) * r3Dual e σ c ρ H (s*n) G N (t*m)) =
    r16Band (m/2^j) * ((a c:ℂ) * r3Dual e σ c ρ H (s*n) G N (t*m)) from
    fun c => mul_left_comm _ _ _, ←mul_sum]
  rw [r3_entry_dual hρ hσ s ht H U hu a G N m n,r16_left_zero]
  ring

theorem r16_mode_sides {e : ℕ} [NeZero e] (H s : ℤ) (U : Finset ℕ) (a : ℕ → ℝ)
    (G : 𝓢(ℝ,ℂ)) (N : ℝ) (i : ℕ × ℕ × ℕ) (Y : ℝ) :
    r3Mode e H s U a G N i (r16Smooth Y) =
    ∑ j ∈ r16Steps Y, (r3Mode e H s U a G N i (r16Side 1 j) +
      r3Mode e H s U a G N i (r16Side (-1) j)) := by
  unfold r3Mode r16Smooth
  simp only [mul_sum,mul_add]
  rw [sum_comm]
  simp only [sum_add_distrib]

theorem r16_smooth_geo {e ρ σ : ℕ} [NeZero e] (hρ : 0<ρ) (hσ : 0<σ)
    (s : ℤ) (H : ℕ) (U T : Finset ℕ) (hu : ∀ c ∈ U,0<c)
    (a : ℕ → ℝ) (G : 𝓢(ℝ,ℂ)) (N : ℝ) (b : ℕ → ℂ) (Y : ℝ) :
    (∑ n ∈ T, star (b n) * r3Mode e H s U a G N (n,ρ,σ) (r16Smooth Y)) =
      r3Norm e ρ N * ∑ j ∈ r16Steps Y,
        (r16GeoRow e H s U a G N (ρ,σ) T b j 1 + r16GeoRow e H s U a G N (ρ,σ) T b j (-1)) := by
  simp_rw [r16_mode_sides,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_add,sum_add_distrib]
  rw [r16_signed_geo hρ hσ s (Or.inl rfl),r16_signed_geo hρ hσ s (Or.inr rfl)] <;> exact hu

theorem r16_smooth_rows {e : ℕ} [NeZero e] (s : ℤ) (H : ℕ) (U : Finset ℕ)
    (hu : ∀ c ∈ U,0<c) (a : ℕ → ℝ) (G : 𝓢(ℝ,ℂ)) (N : ℝ)
    (J : Finset (ℕ × ℕ × ℕ)) (β : ℕ × ℕ × ℕ → ℂ) (Y : ℕ → ℝ)
    (hp : ∀ p ∈ r3Rows J,0 < p.1 ∧ 0 < p.2) :
    (∑ i ∈ J, β i * r3Mode e H s U a G N i (r16Smooth (Y i.2.2))) =
      ∑ p ∈ r3Rows J, r3Norm e p.1 N * ∑ j ∈ r16Steps (Y p.2),
        (r16GeoRow e H s U a G N p (r3Heights J p) (r3DispRight β p) j 1 +
         r16GeoRow e H s U a G N p (r3Heights J p) (r3DispRight β p) j (-1)) := by
  rw [r3_row_sum]
  refine sum_congr rfl fun p h => ?_
  have he := r16_smooth_geo (e:=e) (hp p h).1 (hp p h).2 s H _ (r3Heights J p) hu a G N
    (r3DispRight β p) (Y p.2)
  simpa only [r3DispRight,star_star] using he

theorem r16_truncated_eq {e : ℕ} [NeZero e] (s : ℤ) (H : ℕ) (U : Finset ℕ)
    (hu : ∀ c ∈ U,0<c) (a : ℕ → ℝ) (G : 𝓢(ℝ,ℂ)) (N : ℝ)
    (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) (Y : ℕ → ℝ)
    (hp : ∀ p ∈ r3Rows (r3J B A P s),0 < p.1 ∧ 0 < p.2) :
    let J := r3J B A P s
    let β := r3β B A P s ξ
    r16Truncated e H s U a G N B A P ξ Y =
      ∑ p ∈ r3Rows J, r3Norm e p.1 N * ∑ j ∈ r16Steps (Y p.2),
        (r16GeoRow e H s U a G N p (r3Heights J p) (r3DispRight β p) j 1 +
         r16GeoRow e H s U a G N p (r3Heights J p) (r3DispRight β p) j (-1)) :=
  r16_smooth_rows s H U hu a G N _ _ Y hp

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R16SmoothBox

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal R15
noncomputable section

def r16Box (H ρ σ e N C z : ℕ) [NeZero e] (s t : ℤ) (j : ℕ) (T : Finset ℕ) (b : ℕ → ℂ) :=
  r6CompleteBox H ρ σ e N C z s t (leftBand (2^j)) T (r16Left e σ t j 0) b

def r16Difference (H ρ σ e N C : ℕ) [NeZero e] (s t : ℤ) (j : ℕ)
    (T : Finset ℕ) (b : ℕ → ℂ) :=
  r16Box H ρ σ e N C 1 s t j T b -
    if e = 1 then 0 else r16Box H ρ σ e N C e s t j T b

theorem r16_unmask {H N e : ℕ} [NeZero e] (he : e ∈ r4Aux H N) (C : ℕ) (s t : ℤ)
    (p : ℕ × ℕ) (T : Finset ℕ) (b : ℕ → ℂ) (j : ℕ) :
    r16GeoRow e H s (r5CSlot C e) (fun c => r5CW ((c:ℝ)/C)) r5DispersionSchwartzTest N p T b j t =
      r16Difference H p.1 p.2 e N C s t j T b := by
  unfold r16Difference r16Box r16GeoRow
  rw [r6_complete_one]
  rcases r6_aux_prime he with rfl|hp
  · have hu : r5CSlot C 1 = Icc C (2*C) := by simp [r5CSlot]
    rw [hu,if_pos rfl,sub_zero]
    rfl
  · rw [if_neg hp.ne_one,r5CSlot,r3_box_prime_physical hp]
    rfl

theorem r16_unmask_norm {H ρ σ e N C j : ℕ} [NeZero e] (s t : ℤ)
    (T : Finset ℕ) (b : ℕ → ℂ) {Z : ℝ} (h :
      ∀ z : ℕ, z = 1 ∨ z = e → ‖r16Box H ρ σ e N C z s t j T b‖ ≤ Z) :
    ‖r16Difference H ρ σ e N C s t j T b‖ ≤ 2*Z := by
  have h₁ := h 1 (Or.inl rfl)
  unfold r16Difference
  split
  · rw [sub_zero]
    exact h₁.trans (by linarith [(norm_nonneg _).trans h₁])
  · exact (norm_sub_le _ _).trans ((add_le_add h₁ (h e (Or.inr rfl))).trans_eq (two_mul _).symm)

def r16Expanded (e : ℕ) [NeZero e] (H N C : ℕ) (s : ℤ)
    (J : Finset (ℕ × ℕ × ℕ)) (β : ℕ × ℕ × ℕ → ℂ) (Y : ℕ → ℝ) :=
  ∑ p ∈ r3Rows J, r3Norm e p.1 N * ∑ j ∈ r16Steps (Y p.2),
    (r16Difference H p.1 p.2 e N C s 1 j (r3Heights J p) (r3DispRight β p) +
     r16Difference H p.1 p.2 e N C s (-1) j (r3Heights J p) (r3DispRight β p))

theorem r16_expanded_eq {H N e C : ℕ} [NeZero e] (he : e ∈ r4Aux H N) (hC : 0<C)
    (s : ℤ) (J : Finset (ℕ × ℕ × ℕ)) (β : ℕ × ℕ × ℕ → ℂ) (Y : ℕ → ℝ)
    (hp : ∀ p ∈ r3Rows J,0 < p.1 ∧ 0 < p.2) :
    (∑ i ∈ J, β i * r3Mode e H s (r5CSlot C e) (fun c => r5CW ((c:ℝ)/C))
      r5DispersionSchwartzTest N i (r16Smooth (Y i.2.2))) = r16Expanded e H N C s J β Y := by
  have hu : ∀ c ∈ r5CSlot C e,0<c := fun _ hc => hC.trans_le (mem_Icc.mp (mem_filter.mp hc).1).1
  rw [r16_smooth_rows s H _ hu _ _ _ J β Y hp]
  simp_rw [r16_unmask he]
  rfl

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17SpecBox

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

open R15

set_option maxHeartbeats 700000 in
theorem sparse_box :
    ∃ Q : ℝ, 1 ≤ Q ∧
    ∀ {ρ σ z e C N k i j ℓ w l τ H G L R B : ℕ} [NeZero e]
      {t s α : ℤ} {S : Finset ℕ} {F X D c θ φ W : ℝ},
      let P := ρ*(z*σ)
      let V := F*(X*D)
      Odd ρ → Odd (z*σ) → ρ.Coprime (z*σ) → |t*s| = 1 → |α| = 1 →
      0 < C → 0 < N → k = j+ℓ+w+2 →
      e < P → (2:ℝ)^i/e ≤ 2^l → LeftTau H e ℓ l τ → (2:ℝ)^ℓ*2^i/P ≤ (H:ℝ)^16 →
      RightRange P G L R j l τ H F X D B c S →
      (64*B:ℝ)*|θ| ≤ W → (64*B:ℝ)*|φ| ≤ W →
      ‖r16Box (2^k) ρ σ e N C z s t i (leftBand V) (r17Vector B S α L R θ φ V)‖ ≤
        Q * shape 8 (xScale ρ σ k C (2^i) V) * shiftCost ℓ w *
        (Real.sqrt (2^i * (1+leftLoss P e ℓ l τ (2^i))) *
         Real.sqrt (c*rowSize l τ G L R F B D W)) := by
  obtain ⟨Q,hQ,hq⟩ := physical 8 6
  obtain ⟨A,hA,ha⟩ := left_inputs
  obtain ⟨Z,hZ,hz⟩ := window
  have hA' := zero_le_one.trans hA
  have hZ' := zero_le_one.trans hZ
  refine ⟨Q * Real.sqrt A * Real.sqrt Z,
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hQ
      (Real.one_le_sqrt.mpr hA)) (Real.one_le_sqrt.mpr hZ),?_⟩
  intro ρ σ z e C N k i j ℓ w l τ H G L R B _ t s α S F X D c θ φ W P V
    hρ hs hc ht hα hC hN hk he hi hτ hH hr hθ hφ
  have ho := hρ.mul hs
  let _ : NeZero (ρ*(z*σ)) := ⟨ho.pos.ne'⟩
  have hl := ha (n:=8) (m:=6) (by decide) (by decide) ho he hi hτ hH σ t
  have hv : 0 < V := mul_pos hr.pos (mul_pos hr.size hr.d)
  have hright := hz hα hr hθ hφ
  have h := hq (N:=N) (C:=C) (k:=k) hρ hs hc ht (NeZero.pos e) hC hN
    (broad_left (by positivity : 0 < (2:ℝ)^i)) (broad_left hv) hk (join hl hright)
  refine h.trans_eq ?_
  rw [mul_assoc A,Real.sqrt_mul hA',Real.sqrt_mul hZ']
  unfold P
  ac_rfl

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R17SpecLog

-/
section
open Filter
namespace Goldbach.Dyadic2k.HighModulus
open R15Spec R15 BilateralLocal
noncomputable section

variable {H k J j ℓ w G L R τ : ℕ} [hh : R6Large H]
    {F B D W c A E Q β f₁ γ u δ ζ : ℝ} {x : R6Axis}

theorem r17_shift_up (hH : H = 2^k) (hl : R6Slow H k J)
    (hk : k = j+ℓ+w+2) (hℓ : (H:ℝ)^A ≤ 2*2^ℓ) (hj : (H:ℝ)^E ≤ 2*2^j) :
    R6Up H (shiftCost ℓ w) ((1-A-E)/4+4*r6ι) := by
  have h₂ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h₈ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have hK := (h₂.times (show R6Up H H 1 from ⟨by positivity,by rw [Real.rpow_one]⟩)).over
    (r6_lower_mul hℓ hj)
  have he : (2:ℝ)*H/(2*2^ℓ*(2*2^j)) = (2:ℝ)^(w+1) := by
    rw [hH,hk]
    push_cast
    rw [div_eq_iff (by positivity)]
    ring
  rw [he] at hK
  have hw' : ((w+1:ℕ):ℝ)+1 ≤ 2*k+1 := by exact_mod_cast (show w+1+1 ≤ 2*k+1 by omega)
  have hℓ' : (ℓ:ℝ)+1 ≤ 2*k+1 := by exact_mod_cast (show ℓ+1 ≤ 2*k+1 by omega)
  have hw := (hl.index.of_le (by positivity) hw').times
    (hK.realPower (by norm_num : (0:ℝ) ≤ 1/4))
  exact ((h₈.times hw).times (hl.index.of_le (by positivity) hℓ')).raise
    (by linarith [r6_ιpos])

theorem r17_size_up (hl : R6Slow H k J) (hF : R6Up H F f₁) (hB : R6Up H B β)
    (hD : R6Up H D δ) (hG : R6Up H G (γ+x.a+2*r6ι)) (hz : R6Up H (L.gcd R) ζ)
    (hτ : R6Up H ((τ:ℝ)^4) r6ι) (hW : R6Up H W (14*r6η)) (hc : R6Up H c r6ι) :
    R6Up H (c * rowSize k τ G L R F B D W) (f₁+β+max 0 δ+γ+ζ+1/10000) := by
  have hd : R6Up H (max 1 D) (max 0 δ) :=
    ⟨le_trans zero_le_one (le_max_left _ _),max_le
      ((r6_unit H).raise (le_max_left _ _)).le (hD.raise (le_max_right _ _)).le⟩
  have hi := hl.index.of_le (by positivity : 0 ≤ (k:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have hw := ((r6_unit H).plus hW (by linarith [r6_ηpos]) le_rfl).power 6
  have hp := ((((hF.times hB).times hd).times hG).times hz).times hτ
  refine (hc.times ((hp.times (hi.power 4)).times hw)).raise ?_
  have ha := x.a1
  unfold r6η at ha
  unfold r6ι r6η
  push_cast
  linarith

theorem r17_spec_up (hH : H = 2^k) (hl : R6Slow H k J)
    (hk : k = j+ℓ+w+2) (hℓ : (H:ℝ)^(2*x.wide-γ) ≤ 2*2^ℓ)
    (hj : (H:ℝ)^(x.amplify β f₁ δ) ≤ 2*2^j)
    (hQ : R6Up H Q r6ι) (hF : R6Up H F f₁) (hB : R6Up H B β)
    (hD : R6Up H D δ) (hG : R6Up H G (γ+x.a+2*r6ι)) (hz : R6Up H (L.gcd R) ζ)
    (hτ : R6Up H ((τ:ℝ)^4) r6ι) (hW : R6Up H W (14*r6η)) (hc : R6Up H c r6ι)
    (ha : R6Up H A (((x.y-γ-u)+(x.f-f₁)+(β-δ))/4+1/1000))
    (he : R6Up H E (u+3*x.a+1/1000)) :
    R6Up H (Q * A * shiftCost ℓ w *
      (Real.sqrt E * Real.sqrt (c * rowSize k τ G L R F B D W)))
      (x.price16 β f₁ δ γ u ζ - (x.n+x.r-x.a+2*x.wide) + 3/1000) := by
  have hs := r17_shift_up hH hl hk hℓ hj
  have hr := r17_size_up hl hF hB hD hG hz hτ hW hc
  refine (((hQ.times ha).times hs).times (he.root.times hr.root)).raise ?_
  unfold R6Axis.price16 r6ι
  linarith

def R17SpecReady (H₀ : ℕ) : Prop :=
  ∃ Q : ℝ, 1 ≤ Q ∧ R6Up H₀ Q r6ι ∧
    ∀ {ρ σ z e C N k i j ℓ w l τ H G L R B : ℕ} [NeZero e]
      {t s α : ℤ} {S : Finset ℕ} {F X D c θ φ W : ℝ},
      let P := ρ*(z*σ)
      let V := F*(X*D)
      Odd ρ → Odd (z*σ) → ρ.Coprime (z*σ) → |t*s| = 1 → |α| = 1 →
      0 < C → 0 < N → k = j+ℓ+w+2 →
      e < P → (2:ℝ)^i/e ≤ 2^l → LeftTau H e ℓ l τ → (2:ℝ)^ℓ*2^i/P ≤ (H:ℝ)^16 →
      RightRange P G L R j l τ H F X D B c S →
      (64*B:ℝ)*|θ| ≤ W → (64*B:ℝ)*|φ| ≤ W →
      ‖r16Box (2^k) ρ σ e N C z s t i (leftBand V) (r17Vector B S α L R θ φ V)‖ ≤
        Q * shape 8 (xScale ρ σ k C (2^i) V) * shiftCost ℓ w *
        (Real.sqrt (2^i * (1+leftLoss P e ℓ l τ (2^i))) *
         Real.sqrt (c*rowSize l τ G L R F B D W))

theorem r17_spec_ready : ∀ᶠ H : ℕ in atTop, R17SpecReady H := by
  obtain ⟨Q,hQ,h⟩ := sparse_box
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((tendsto_rpow_atTop r6_ιpos).eventually_ge_atTop Q)] with H hH
  exact ⟨Q,hQ,⟨zero_le_one.trans hQ,hH⟩,h⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17SpecBound

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open R15Spec R15 BilateralLocal
noncomputable section

variable {H k J ρ σ z e C N i j ℓ w G L R τ B : ℕ} [R6Large H] [NeZero e]
    {F X D V W c θ φ β f₁ γ u δ ζ : ℝ} {x : R6Axis}
    {t s α : ℤ} {S : Finset ℕ}

theorem R17SpecReady.box_up_aux (p : R17SpecReady H)
    (hH : H = 2^k) (hl : R6Slow H k J) (sh : R17Shift H k j ℓ w x β f₁ γ δ)
    (hρ : Odd ρ) (hs : Odd (z*σ)) (hc : ρ.Coprime (z*σ)) (ht : |t*s| = 1)
    (ha : |α| = 1) (hC : 0 < C) (hN : 0 < N)
    (he : e < ρ*(z*σ)) (hi : (2:ℝ)^i/e ≤ 2^k) (hL : LeftTau H e ℓ k τ)
    (hk : (2:ℝ)^ℓ*2^i/((ρ*(z*σ):ℕ):ℝ) ≤ (H:ℝ)^16)
    (hr : RightRange (ρ*(z*σ)) G L R j k τ H F X D B c S)
    (hθ : (64*B:ℝ)*|θ| ≤ W) (hφ : (64*B:ℝ)*|φ| ≤ W) (hv : F*(X*D) = V)
    (hF : R6Up H F f₁) (hB : R6Up H B β) (hD : R6Up H D δ)
    (hG : R6Up H G (γ+x.a+2*r6ι)) (hz : R6Up H (L.gcd R) ζ)
    (hτ : R6Up H ((τ:ℝ)^4) r6ι) (hW : R6Up H W (14*r6η)) (hc' : R6Up H c r6ι)
    (hshape : R6Up H (shape 8 (xScale ρ σ k C (2^i) V))
      (((x.y-γ-u)+(x.f-f₁)+(β-δ))/4+1/1000))
    (hleft : R6Up H (2^i*(1+leftLoss (ρ*(z*σ)) e ℓ k τ (2^i))) (u+3*x.a+1/1000)) :
    R6Up H ‖r16Box H ρ σ e N C z s t i (leftBand V) (r17Vector B S α L R θ φ V)‖
      (x.price16 β f₁ δ γ u ζ - (x.n+x.r-x.a+2*x.wide) + 3/1000) := by
  obtain ⟨Q,_,hq,hb⟩ := p
  have h := hb hρ hs hc ht ha hC hN sh.sum he hi hL hk hr hθ hφ
  rw [hv,← hH] at h
  exact (r17_spec_up hH hl sh.sum sh.l' sh.j' hq hF hB hD hG hz hτ hW hc' hshape hleft).of_le
    (norm_nonneg _) h

set_option maxHeartbeats 750000 in
theorem R17SpecReady.box_up (p : R17SpecReady H) (ready : R17RowReady H)
    (hH : H = 2^k) (hl : R6Slow H k J)
    (sh : R17Shift H k j ℓ w x (x.b+10*r6ι) f₁ γ δ)
    (hρ : Odd ρ) (hs : Odd (z*σ)) (hc : ρ.Coprime (z*σ)) (ht : |t*s| = 1)
    (ha : |α| = 1) (hC : 0 < C) (hN : 0 < N)
    (he : e < ρ*(z*σ)) (hL : LeftTau H e ℓ k (r3Tau (H^128)))
    (hr : RightRange (ρ*(z*σ)) G L R j k (r3Tau (H^128)) H F X D B 64 S)
    (hθ : (64*B:ℝ)*|θ| ≤ (H:ℝ)^(14*r6η)) (hφ : (64*B:ℝ)*|φ| ≤ (H:ℝ)^(14*r6η))
    (hv : F*(X*D) = V) (hU : (H:ℝ)^u = (2:ℝ)^i)
    (hF : (H:ℝ)^f₁ = F) (hB : R6Up H B x.b) (hD : (H:ℝ)^δ = D)
    (hG : R6Up H G (γ+x.a+2*r6ι)) (hz : (H:ℝ)^ζ = (L.gcd R:ℝ))
    (hf : 0 ≤ f₁) (hfx : f₁ ≤ x.f) (hd : δ ≤ x.b+10*r6ι) (hg : 0 ≤ γ)
    (hu : u ≤ x.y-γ+10*r6ι)
    (hshape : R6Up H (shape 8 (xScale ρ σ k C (2^i) V))
      (((x.y-γ-u)+(x.f-f₁)+(x.b-δ))/4+1/1000))
    (hleft : R6Up H (2^i*(1+leftLoss (ρ*(z*σ)) e ℓ k (r3Tau (H^128)) (2^i)))
      (u+3*x.a+1/1000)) :
    R6Up H ‖r16Box H ρ σ e N C z s t i (leftBand V) (r17Vector B S α L R θ φ V)‖
      (x.z - (x.n+x.r-x.a+2*x.wide) + γ + ζ - 4/1000) := by
  have h₀ : 1 ≤ (H:ℝ) := R6Large.large.le
  have hp : 1 ≤ ((ρ*(z*σ):ℕ):ℝ) := by exact_mod_cast (hρ.mul hs).pos
  have hx : u ≤ 1 := by
    have ha' := x.a1
    unfold R6Axis.y at hu
    unfold r6η r6ι at *
    linarith only [hu,hg,x.r2,x.w0,x.wt,ha']
  have hI : (2:ℝ)^i ≤ H := hU.symm.le.trans ((r6_mono hx).trans_eq (Real.rpow_one _))
  have hi : (2:ℝ)^i/e ≤ 2^k := by
    refine (div_le_self (by positivity) (show 1 ≤ (e:ℝ) by exact_mod_cast NeZero.pos e)).trans ?_
    simpa only [hH,Nat.cast_pow,Nat.cast_ofNat] using hI
  have hK : (2:ℝ)^ℓ*2^i/((ρ*(z*σ):ℕ):ℝ) ≤ (H:ℝ)^16 := by
    refine (div_le_self (by positivity) hp).trans ?_
    exact (mul_le_mul (sh.upper hH).2 hI (by positivity) (by positivity)).trans
      ((sq (H:ℝ)).symm.le.trans (pow_le_pow_right₀ h₀ (by decide)))
  have hβ : 0 ≤ x.b := r6_exp_le (H:=H) (by rw [Real.rpow_zero]; exact hr.b.trans hB.le)
  have hl' : 0 < L := Nat.cast_pos.mp (hr.size.trans_le hr.left)
  have hz' : 0 ≤ ζ := r6_exp_le (H:=H) (by
    rw [Real.rpow_zero,hz]
    exact_mod_cast Nat.gcd_pos_of_pos_left R hl')
  have hh := p.box_up_aux hH hl sh hρ hs hc ht ha hC hN he hi hL hK hr hθ hφ hv
    (r6_from_eq hF) (hB.raise (by linarith only [r6_ιpos])) (r6_from_eq hD)
    hG (r6_from_eq hz) ready.tau (r6_exact _ _) (r6_cst (by norm_num) le_rfl)
    (hshape.raise (by linarith only [r6_ιpos])) hleft
  exact hh.raise (by linarith only [x.paid (by linarith only [hβ,r6_ιpos]) le_rfl hf hfx hd hg hz' hu,
    r6_ιpos])

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R16SmoothDirect

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal R15
noncomputable section

variable {H N e C ρ σ Q : ℕ} [NeZero e]

theorem r16_row_unmasked (he : e ∈ r4Aux H N) (hC : 0<C) (hρ : 0<ρ) (hσ : 0<σ)
    (s : ℤ) (T : Finset ℕ) (b : ℕ → ℂ) (Y : ℝ) :
    (∑ n∈T, star (b n) * r3Mode e H s (r5CSlot C e) (fun c => r5CW ((c:ℝ)/C))
      r5DispersionSchwartzTest N (n,ρ,σ) (r16Smooth Y)) =
    r3Norm e ρ N * ∑ j∈r16Steps Y,
      (r16Difference H ρ σ e N C s 1 j T b + r16Difference H ρ σ e N C s (-1) j T b) := by
  have hu : ∀ c ∈ r5CSlot C e,0<c := fun _ hc => hC.trans_le (mem_Icc.mp (mem_filter.mp hc).1).1
  rw [r16_smooth_geo hρ hσ s H _ T hu]
  simp_rw [r16_unmask he]

theorem r16_row_tail (hσ : 0<σ) (hC : 0<C) (hN : 0<N) (hQ : σ*(2*C) ≤ Q)
    (H : ℕ) (s : ℤ) (ρ n k : ℕ) {Z Y : ℝ} (hZ : 0 < Z) (hY : r6DispY N e C Z σ ≤ Y) :
    ‖r3Mode e H s (r5CSlot C e) (fun c => r5CW ((c:ℝ)/C))
        r5DispersionSchwartzTest N (n,ρ,σ) r3Nonzero -
      r3Mode e H s (r5CSlot C e) (fun c => r5CW ((c:ℝ)/C))
        r5DispersionSchwartzTest N (n,ρ,σ) (r16Smooth Y)‖ ≤
      ((r5CSlot C e).card:ℝ)*r3TailCost r5DispersionSchwartzTest k Q (((e*Q:ℕ):ℝ)/N) Z := by
  have ha (c : ℕ) (_ : c ∈ r5CSlot C e) : |r5CW ((c:ℝ)/C)| ≤ 1 :=
    (abs_of_nonneg (r5_CW_unit _).1).le.trans (r5_CW_unit _).2
  simpa only [one_mul] using r16_mode_tail (e:=e) (n:=n) (ρ:=ρ) hσ hC hQ H s (r5CSlot C e)
    (filter_subset _ _) (fun c => r5CW ((c:ℝ)/C)) zero_le_one ha r5DispersionSchwartzTest
    (Nat.cast_pos.mpr hN) k hZ (fun _ => Y) hY

theorem r16_row_global (he : e ∈ r4Aux H N) (hC : 0<C) (hρ : 0<ρ) (hσ : 0<σ)
    (hN : 0<N) (hQ : σ*(2*C) ≤ Q)
    (s : ℤ) (T : Finset ℕ) (b : ℕ → ℂ) (k : ℕ)
    {Z Y : ℝ} (hZ : 0 < Z) (hY : r6DispY N e C Z σ ≤ Y) :
    ‖(∑ n∈T, star (b n) * r3Mode e H s (r5CSlot C e) (fun c => r5CW ((c:ℝ)/C))
        r5DispersionSchwartzTest N (n,ρ,σ) r3Nonzero) -
      r3Norm e ρ N * ∑ j∈r16Steps Y,
        (r16Difference H ρ σ e N C s 1 j T b + r16Difference H ρ σ e N C s (-1) j T b)‖ ≤
      (∑ n∈T, ‖b n‖) * (((r5CSlot C e).card:ℝ) *
        r3TailCost r5DispersionSchwartzTest k Q (((e*Q:ℕ):ℝ)/N) Z) := by
  rw [←r16_row_unmasked he hC hρ hσ s T b Y,←sum_sub_distrib,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [←mul_sub,norm_mul,norm_star]
  exact mul_le_mul_of_nonneg_left (r16_row_tail hσ hC hN hQ H s ρ n k hZ hY) (norm_nonneg _)

theorem r16_row_bound (he : e ∈ r4Aux H N) (hC : 0<C) (hρ : 0<ρ) (hσ : 0<σ)
    (s : ℤ) (T : Finset ℕ) (b : ℕ → ℂ) (Y : ℝ) (Z : ℕ → ℝ)
    (hB : ∀ j∈r16Steps Y, ∀ t : ℤ, t = 1 ∨ t = -1 → ∀ z : ℕ, z = 1 ∨ z = e →
      ‖r16Box H ρ σ e N C z s t j T b‖ ≤ Z j) :
    ‖∑ n∈T, star (b n) * r3Mode e H s (r5CSlot C e) (fun c => r5CW ((c:ℝ)/C))
      r5DispersionSchwartzTest N (n,ρ,σ) (r16Smooth Y)‖ ≤
      ((N:ℝ)*Real.sqrt ρ/e) * (4*∑ j∈r16Steps Y,Z j) := by
  rw [r16_row_unmasked he hC hρ hσ s T b Y,norm_mul,r3Norm,norm_div,norm_mul,
    Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg (Nat.cast_nonneg _),
    Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_sum]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_))
    (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add
    (r16_unmask_norm s 1 T b (hB j hj _ (Or.inl rfl)))
    (r16_unmask_norm s (-1) T b (hB j hj _ (Or.inr rfl)))).trans_eq ?_)
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17GramGoal

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def R17SmoothNonzero : Prop := ∀ J P : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
  ∀ [R6Large H], R6Slow H k J → ∀ (M N Q D R : ℕ) (A₀ A : ℕ → ℝ),
    R4Physical H P M N A₀ A → R4Scale H (r4X H N) Q D R →
    R6DispRanges H M N Q D R (r6BoxU H) →
    ∀ x : R6Axis, R6Fit H M N Q D R (r5DispShort H N) x → x.middle →
    ∀ e ∈ r4Aux H N, ∀ [NeZero e],
      let s := r5DispShort H N
      let F := r6DispF N Q D (r4ZeroE H N)
      let B := r6DispB M Q D R (r6BoxU H)
      ∀ d ∈ r4Ds H D, ∀ t : ℤ, (t = 1 ∨ t = -1) → ∀ c : ℕ × ℕ → ℂ,
      (∀ r ∈ r5PhysP s H R e, ‖c r‖ ≤ 1) →
      ∀ y ∈ r5Window ((Q:ℝ)*r5WSize s R) ((H:ℝ)/((M:ℝ)*N)),
      ∀ C ∈ r5Centers (N*r5WSize s R), ∀ P' ⊆ r5PhysP s H R e,
      (∀ p ∈ P', ∀ q ∈ P', p.1.Coprime q.2) → ∀ α : ℤ, (α=1 ∨ α= -1) →
      R6Up H ‖r16Truncated e H α (r5CSlot C e) (fun c => r5CW ((c:ℝ)/C))
        r5DispersionSchwartzTest N (2*B) (Icc 1 F) P'
        (fun j r => r16Xi d M ((R:ℝ)*r5WSize (!s) R) c y B (t*j) r)
        (r6DispY N e C (r6BoxU H))‖ (x.z-1/1000)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17RowPrice

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped ComplexConjugate FourierTransform SchwartzMap
open R15
variable {H k M N Q D R J B F C e z i b v j ℓ w : ℕ} [hh : R6Large H]
  {s : Bool} {x : R6Axis} {r r' : ℕ × ℕ} {γ f₁ δ u β : ℝ}
variable {θ φ : ℝ} {α t : ℤ} [NeZero e]

def r17Price (H : ℕ) (x : R6Axis) (r r' : ℕ × ℕ) :=
  x.z-(x.n+x.r-x.a+2*x.wide)+r6Log H (r17RowG r r')+r6Log H (r17RowZ r r')-4/1000

def r17Steps (H N e C : ℕ) (r r' : ℕ × ℕ) :=
  r16Steps (r6DispY N e C (r6BoxU H) (r.2.lcm r'.2))

def R17Single (H k N R C e F B : ℕ) [NeZero e] (s : Bool) (x : R6Axis)
    (r r' : ℕ × ℕ) (α : ℤ) (θ φ : ℝ) : Prop :=
  ∀ b ∈ r17Slices k F, ∀ v ∈ r17Cells k (r17Span b B (r17X s R r r')),
    ∀ i ∈ r17Steps H N e C r r', ∀ t : ℤ, t=1 ∨ t= -1 → ∀ z : ℕ, z=1 ∨ z=e →
    R6Up H ‖r16Box H (r.1*r'.1) (r.2.lcm r'.2) e N C z α t i
      (leftBand (2^v)) (r17Vec F B b v α r r' θ φ)‖ (r17Price H x r r')

theorem r17_tau_small (p : R17RowReady H) : R6Up H (r3Tau (H^128)) r6ι := by
  apply p.tau.of_le (by positivity)
  exact_mod_cast (show r3Tau (H^128) ≤ (r3Tau (H^128))^4 from Nat.le_self_pow (by decide) _)

theorem r17_count (hl : R6Slow H k J) {S : Finset ℕ} (h : ∀ i ∈ S, i ≤ k) :
    R6Up H S.card r6ι := by
  have hs := card_le_card (show S ⊆ range (k+1) from fun i hi => mem_range.mpr (Nat.lt_succ_of_le (h _ hi)))
  rw [card_range] at hs
  apply hl.index.of_le (by positivity)
  exact (Nat.cast_le.mpr hs).trans (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k])

theorem r17_step_count (hk : H = 2^k) (hl : R6Slow H k J)
    (h : R6Fit H M N Q D R s x) (he : e ∈ r4Aux H N)
    (hcn : 20 ≤ N*r5WSize s R) (hc : C ∈ r5Centers (N*r5WSize s R))
    (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e) :
    R6Up H (r17Steps H N e C r r').card r6ι :=
  r17_count hl fun _ hi => r17_i_le hk (r6_log_nn (r17_row_g_pos (r17_row_rpos h) hr r'))
    (r17_u h he hcn hc (r17_row_sigma h hr hr').2 hi)

def r17Mode (H N e C : ℕ) [NeZero e] (α : ℤ) (j : ℕ × ℕ × ℕ) :=
  r3Mode e H α (r5CSlot C e) (fun c => r5CW ((c:ℝ)/C))
    r5DispersionSchwartzTest N j (r16Smooth (r6DispY N e C (r6BoxU H) j.2.2))

theorem r17_norm_scale (h : R6Fit H M N Q D R s x) (he : e ∈ r4Aux H N)
    (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e) :
    R6Up H ((N:ℝ)*Real.sqrt (r.1*r'.1:ℕ)/e) (x.n+x.r-x.a+r6ι) := by
  have h₂ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hρ := (h₂.times ((r6_from_eq h.r).power 2)).of_le (Nat.cast_nonneg (α:=ℝ) (r.1*r'.1))
    (by exact_mod_cast (r17_row_rho hr hr').2)
  exact (((r6_from_eq h.n).times hρ.root).over (r6_fit_e h he).1).raise
    (by norm_num;linarith only [r6_ιpos])

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17Sum

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped ComplexConjugate FourierTransform SchwartzMap
open R15
variable {H k M N Q D R J B F C e z i b v j ℓ w : ℕ} [hh : R6Large H]
  {s : Bool} {x : R6Axis} {r r' : ℕ × ℕ} {γ f₁ δ u β : ℝ}
variable {θ φ : ℝ} {α t : ℤ} [NeZero e]

theorem r17_sum_left (hk : H = 2^k) (hl : R6Slow H k J)
    (h : R6Fit H M N Q D R s x) (he : e ∈ r4Aux H N)
    (hcn : 20 ≤ N*r5WSize s R) (hc : C ∈ r5Centers (N*r5WSize s R))
    (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e)
    (hp : R17Single H k N R C e F B s x r r' α θ φ)
    (hb : b ∈ r17Slices k F) (hv : v ∈ r17Cells k (r17Span b B (r17X s R r r'))) :
    R6Up H ‖∑ n ∈ leftBand (2^v), star (r17Vec F B b v α r r' θ φ n) *
      r17Mode H N e C α (n,r.1*r'.1,r.2.lcm r'.2)‖
      (x.n+x.r-x.a+r17Price H x r r'+3*r6ι) := by
  have h₁ := r17_norm_scale h he hr hr'
  have h₂ := r17_step_count hk hl h he hcn hc hr hr'
  have h₃ := r6_sum_up h₂ (fun _ _ => r6_exact H (r17Price H x r r'))
  have h₄ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hρ := (pow_pos (r17_row_rpos h) 2).trans_le (r17_row_rho hr hr').1
  have hσ := Nat.lcm_pos (r6_P_arith hr).2.1.pos (r6_P_arith hr').2.1.pos
  have hC := (r5_centers_range hcn hc).1
  refine ((h₁.times (h₄.times h₃)).of_le (norm_nonneg _) ?_).raise (by linarith)
  exact r16_row_bound he hC hρ hσ α (leftBand (2^v)) (r17Vec F B b v α r r' θ φ)
    (r6DispY N e C (r6BoxU H) (r.2.lcm r'.2)) (fun _ => (H:ℝ)^(r17Price H x r r'))
    (fun _ hi _ ht _ hz => (hp b hb v hv _ hi _ ht _ hz).le)

theorem r17_sum_row (hk : H = 2^k) (hl : R6Slow H k J)
    (h : R6Fit H M N Q D R s x) (he : e ∈ r4Aux H N)
    (hcn : 20 ≤ N*r5WSize s R) (hc : C ∈ r5Centers (N*r5WSize s R))
    (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e)
    (hp : R17Single H k N R C e F B s x r r' α θ φ) :
    R6Up H ‖r17Value k F B R s α r r' θ φ (r17Mode H N e C α)‖
      (x.z-2*x.wide-3/1000+r6Log H (r17RowG r r')+r6Log H (r17RowZ r r')) := by
  have hf : R6Up H (r17Slices k F).card r6ι :=
    r17_count hl fun _ hi => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
  have hg (b : ℕ) : R6Up H (r17Cells k (r17Span b B (r17X s R r r'))).card r6ι :=
    r17_count hl fun _ hi => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
  have hx := r6_sum_up hf fun b hb => r6_sum_up (hg b) fun v hv =>
    r17_sum_left hk hl h he hcn hc hr hr' hp hb hv
  unfold r17Value
  exact (hx.of_le (norm_nonneg _) ((norm_sum_le _ _).trans
    (sum_le_sum fun _ _ => norm_sum_le _ _))).raise (by unfold r17Price r6ι;linarith)

theorem r17_factor {A : ℝ} (hA : 0 ≤ A) {c : ℕ × ℕ → ℂ}
    (hc : ‖c r‖ ≤ 1) (hr : A ≤ (r.1:ℝ)*r.2) : ‖r16Row A c r‖ ≤ 1 := by
  rw [r16Row, norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (by positivity) hc).trans ?_
  rcases hA.eq_or_lt with he|hp
  · simp [←he]
  exact (div_le_one (hp.trans_le hr)).mpr hr

theorem r17_scale_phase {B : ℕ} (hθ : (B:ℝ)*|θ| ≤ (H:ℝ)^(13*r6η)) :
    (64*B:ℝ)*|θ| ≤ (H:ℝ)^(14*r6η) := by
  rw [mul_assoc]
  exact ((r6_cst (by norm_num : (0:ℝ)≤64) le_rfl).times
    (R6Up.mk (by positivity) hθ)).le.trans (r6_mono (by unfold r6ι r6η;norm_num))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17RowSumRight

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
open R15
noncomputable section
variable {H M N Q D R e z k j : ℕ} [hh : R6Large H]
    {s : Bool} {x : R6Axis} {r r' : ℕ × ℕ} {S : Finset ℕ} {F B D₀ c : ℝ}

theorem r17_row_f_lt (h : R6Fit H M N Q D R s x) (hm : x.middle)
    (hF : R6Up H F x.f) {f : ℕ} (hf : (f:ℝ) ≤ 2*F) : f < R := by
  have h₁ := ((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times hF).le
  have h₂ : r6ι+x.f < x.r := by unfold r6ι;linarith [(R6Axis.middle_lengths hm).1]
  have h₃ := Real.rpow_lt_rpow_of_exponent_lt hh.large h₂
  exact Nat.cast_lt.mp ((hf.trans h₁).trans_lt (h₃.trans_eq h.r))

set_option maxHeartbeats 1200000 in
theorem r17_row_right (h₀ : R17RowReady H) (hH : H = 2^k)
    (h : R6Fit H M N Q D R s x) (hm : x.middle)
    (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e)
    (he : e ∈ r4Aux H N) (hz : z = 1 ∨ z = e)
    (hF : R6Up H F x.f) (hB : R6Up H B x.b)
    (hf : 0 < F) (hb : 1 ≤ B)
    (hS : ∀ f ∈ S, F ≤ (f:ℝ) ∧ (f:ℝ) ≤ 2*F)
    (hi : (2:ℝ)^(j+1) ≤ H)
    (hD : 0 < D₀) (hD' : D₀ ≤ 64*B) (hc : 1 ≤ c) :
    let X := (H:ℝ)^x.wide/r17RowG r r'
    let P := (r.1*r'.1)*(z*r.2.lcm r'.2)
    let G := z*r17RowG r r'
    (2:ℝ)^(j+1)*(F*(X*D₀))/P ≤ c*max 1 D₀ →
    (1 < D₀ → (rightC (j+1) F+D₀)^2*F*(64*B) ≤ c*P*D₀*G) →
    R15Spec.RightRange P G (r17RowL r r') (r17RowR r r') j k (r3Tau (H^128))
      H F X D₀ B c S := by
  intro X P G ho hshift
  have hR := r17_row_rpos h
  have hg := r17_row_g_pos hR hr r'
  have hz' : 0 < z := by rcases hz with rfl|rfl;exact one_pos;exact r4_aux_pos he
  have hG : 0 < G := Nat.mul_pos hz' hg
  have hHp := r6_pos (H:=H)
  have hX : 0 < X := by unfold X;positivity
  have hg' := r6_log_nn (H:=H) hg
  have heX : (H:ℝ)^(x.wide-r6Log H (r17RowG r r')) = X := r17_row_X hg x
  have hX₀ : R6Up H X 1 := (r6_from_eq heX).raise (by unfold R6Axis.wide;linarith [x.r2,x.w0,x.wt])
  have hF₀ := hF.raise x.f2
  have hD₀ : R6Up H D₀ 1 :=
    (((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 64) le_rfl).times hB).of_le hD.le hD').raise
      (by unfold r6ι;linarith [x.b2,x.r2,x.w0,x.wt])
  have hD₂ : D₀ ≤ (2:ℝ)^k := by
    have ht : D₀ ≤ (H:ℝ) := by simpa only [Real.rpow_one] using hD₀.le
    rw [hH,Nat.cast_pow,Nat.cast_ofNat] at ht
    exact ht
  have hwidth := r17_row_widths hR hr hr'
  dsimp only at hwidth
  rw [←r17_row_wide h] at hwidth
  have hBX : B ≤ (G:ℝ)*X := by
    have hb' := (hB.raise (show x.b ≤ x.wide from x.b2)).le
    have hex : (G:ℝ)*X = z*(H:ℝ)^x.wide := by
      unfold X G
      rw [Nat.cast_mul]
      field_simp
    rw [hex]
    exact hb'.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hz'))
  obtain ⟨ho₁,ho₂⟩ := r17_row_odd h₀ hr hr' he hz
  have hPo : Odd P := ho₁.mul ho₂
  have hPu : R6Up H P 128 := (r17_row_p_bounds h hr hr' he hz).2.raise (by
    have ha := x.a1
    unfold r6η at ha
    unfold r6ι R6Axis.wide
    linarith [x.r2,x.w0,x.wt])
  have h₁ (f : ℕ) (h₁ : f ∈ S) : f < R*r5WSize (!s) R :=
    (r17_row_f_lt h hm hF (hS _ h₁).2).trans_le (Nat.le_mul_of_pos_right _ (r5_wsize_pos _ hR))
  refine ⟨hG,hf,hX,hwidth.1.1,hD,hb,hBX,hc,ho,?_,?_⟩
  · intro _
    refine ⟨hS,?_⟩
    intro n hn hₙ
    exact r17_row_divisors hn (hₙ.trans
      (((r17_row_cutoff hF₀ hX₀ hD₀ hi).2).raise (by norm_num : (4:ℝ) ≤ 128)).le)
  intro hd
  refine ⟨?_,hD',r17_row_overlap hF₀ hX₀ hD₀ hi hPo.pos,
    r17_row_divisors hPo.pos hPu.le,hshift hd⟩
  refine ⟨r17_row_level hg z,hPo,hf,hX,hd.le,hD₂,hS,hwidth.1,hwidth.2.1,?_,?_,?_⟩
  · intro f hfs
    unfold G
    rw [mul_assoc,r17_row_L_exact]
    exact (h₁ _ hfs).trans_le ((r5_physP_bounds hr').1.trans (Nat.le_mul_of_pos_left _ hz'))
  · intro f hfs
    unfold G
    rw [mul_assoc,r17_row_R_exact]
    exact (h₁ _ hfs).trans_le ((r5_physP_bounds hr).1.trans (Nat.le_mul_of_pos_left _ hz'))
  intro n hn hₙ
  exact r17_row_divisors hn (hₙ.trans (r17_row_range h₀ hH hf hX hd.le hF₀ hX₀ hD₀ hi).le)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17RowSumCell

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
open R15
noncomputable section
variable {H M N Q D R e z k j ℓ w : ℕ} [hh : R6Large H]
    {s : Bool} {x : R6Axis} {r r' : ℕ × ℕ} {S : Finset ℕ} {F B D₀ f₁ γ δ : ℝ}

set_option maxHeartbeats 900000 in
theorem r17_cell_right (h₀ : R17RowReady H) (hH : H = 2^k)
    (h : R6Fit H M N Q D R s x) (hm : x.middle)
    (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e)
    (he : e ∈ r4Aux H N) (hz : z = 1 ∨ z = e)
    (hF : R6Up H F x.f) (hB : R6Up H B x.b)
    (hb : 1 ≤ B)
    (hS : ∀ f ∈ S, F ≤ (f:ℝ) ∧ (f:ℝ) ≤ 2*F)
    (hγ : γ = r6Log H (r17RowG r r'))
    (hshift : R17Shift H k j ℓ w x (x.b+10*r6ι) f₁ γ δ)
    (hFe : (H:ℝ)^f₁ = F) (hD : (H:ℝ)^δ = D₀)
    (hf : 0 ≤ f₁) (hv : 0 ≤ f₁+x.wide-γ+δ) (hd' : D₀ ≤ 64*B) :
    let X := (H:ℝ)^x.wide/r17RowG r r'
    let P := (r.1*r'.1)*(z*r.2.lcm r'.2)
    let G := z*r17RowG r r'
    R15Spec.RightRange P G (r17RowL r r') (r17RowR r r') j k (r3Tau (H^128))
      H F X D₀ B 64 S := by
  intro X P G
  have hg₀ := r17_row_g_pos (r17_row_rpos h) hr r'
  have hg : 0 ≤ γ := hγ.symm ▸ (r6_log_nn (H:=H) hg₀)
  have hp : (H:ℝ)^(2*x.wide-γ) ≤ P := by
    rw [hγ]
    exact (r17_row_p_bounds h hr hr' he hz).1
  have hG : (H:ℝ)^γ ≤ G := by
    have hz' : 0 < z := by rcases hz with rfl|rfl;exact one_pos;exact r4_aux_pos he
    rw [hγ,r6_log_eq hg₀]
    unfold G
    exact_mod_cast Nat.le_mul_of_pos_left (r17RowG r r') hz'
  have hV : (H:ℝ)^(f₁+x.wide-γ+δ) = F*(X*D₀) := by
    rw [show f₁+x.wide-γ+δ = f₁+(x.wide-γ+δ) by ring,
      Real.rpow_add r6_pos,Real.rpow_add r6_pos,hFe,hD,hγ,r17_row_X hg₀]
  have hf' : f₁ ≤ x.f := r6_exp_le (H:=H) (hFe.le.trans hF.le)
  have hb' : R6Up H (64*B) (x.b+10*r6ι) :=
    ((r6_cst (by norm_num : (0:ℝ) ≤ 64) le_rfl).times hB).raise (by linarith only [r6_ιpos])
  have hd : δ ≤ x.b+10*r6ι := r6_exp_le (H:=H) (hD.le.trans (hd'.trans hb'.le))
  refine r17_row_right h₀ hH h hm hr hr' he hz hF hB
    ((Real.rpow_pos_of_pos r6_pos _).trans_eq hFe) hb hS (hshift.upper hH).1
    ((Real.rpow_pos_of_pos r6_pos _).trans_eq hD) hd' (by norm_num) ?_ ?_
  · exact hshift.overlap hm le_rfl hf hf' hd hg hv hp hV hD
  exact fun h₁ => hshift.long hm le_rfl hf hf' hd hg hv hp hG hFe hb' hD h₁.le

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17Single

-/
set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5500 in
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped ComplexConjugate FourierTransform SchwartzMap
open R15
variable {H k M N Q D R J B F C e z i b v j ℓ w : ℕ} [hh : R6Large H]
  {s : Bool} {x : R6Axis} {r r' : ℕ × ℕ} {γ f₁ δ u β : ℝ}
variable {θ φ : ℝ} {α t : ℤ} [NeZero e]

theorem r17_single (p : R17SpecReady H) (q : R17RowReady H) (h₀ : leftDivConst ≤ H)
    (hk : H = 2^k) (hl : R6Slow H k J)
    (h : R6Fit H M N Q D R s x) (hm : x.middle)
    (he : e ∈ r4Aux H N) (hcn : 20 ≤ N*r5WSize s R) (hc : C ∈ r5Centers (N*r5WSize s R))
    (hF : R6Up H F x.f) (hB : R6Up H B x.b) (hB' : 0 < B)
    (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e)
    (hcop : r.1.Coprime r'.2) (hcop' : r'.1.Coprime r.2)
    (ha : α = 1 ∨ α = -1)
    (hθ : (64*B:ℝ)*|θ| ≤ (H:ℝ)^(14*r6η)) (hφ : (64*B:ℝ)*|φ| ≤ (H:ℝ)^(14*r6η)) : R17Single H k N R C e F B s x r r' α θ φ := by
  intro b hb v hv i hi t ht z hz
  let γ := r6Log H (r17RowG r r')
  let ζ := r6Log H (r17RowZ r r')
  let δ := r17Delta H b v x γ
  let X := (H:ℝ)^x.wide/r17RowG r r'
  have hR := r17_row_rpos h
  have hg' := r17_row_g_pos hR hr r'
  have hg : 0 ≤ γ := r6_log_nn hg'
  obtain ⟨hf,hd,hhv,j,ℓ,w,hshift⟩ := r17_choose hk h hm hr hF hB hb hv
  have hρ := r17_row_rho hr hr'
  have hσ := r17_row_sigma h hr hr'
  have hch := r17_row_cop hr hr' hcop hcop' hz
  have ho := r17_row_odd q hr hr' he hz
  have hP := (r17_row_p_bounds h hr hr' he hz).1
  have hN := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.n)
  have hC := (r5_centers_range hcn hc).1
  have hps := r17_e_lt h hm hr hr' he hz
  have hu := r17_u h he hcn hc hσ.2 hi
  have hi' := r17_i_le hk hg hu
  have hl₁ := r17_left_ready hk h he h₀ hshift hP hi'
  have ha' : |α| = 1 := by rcases ha with rfl|rfl <;> norm_num
  have ht' : |t*α| = 1 := by rcases ht with rfl|rfl <;> simp [ha']
  have hU := r17_exp (H:=H) i
  have hFe := r17_exp (H:=H) b
  have hfi := r17_exp_nn (H:=H) b
  have hbi : (1:ℝ) ≤ B := by exact_mod_cast hB'
  have hf₁ := (r6_from_eq hFe).raise hf
  have hD' := r17_delta_le h hr hv
  have hS : ∀ f ∈ r17Slice F b, (2:ℝ)^b ≤ f ∧ (f:ℝ) ≤ 2*(2:ℝ)^b :=
    fun _ hf => (r17_slice_range hf).2
  have hr₀ := r17_cell_right q hk h hm hr hr' he hz hf₁ hB hbi hS
    (show γ = r6Log H (r17RowG r r') from rfl) hshift hFe (rfl : (H:ℝ)^δ = (H:ℝ)^δ)
      hfi hhv hD'
  have ht₀ := r17_delta H b v x γ
  have hV : (2:ℝ)^b*(X*(H:ℝ)^δ) = 2^v := by
    rw [show X = (H:ℝ)^(x.wide-γ) from (r17_row_X hg' x).symm]
    exact ht₀.2
  have hh₁ := r17_shape_up hk hl h hcn hc hρ.1 hρ.2 hσ.1 hσ.2 hU ht₀.1
    (r17_exp_nn i) (one_le_pow₀ (by norm_num)) hg hu hf hd
  have hh₂ := r17_left_up_k hl h he hU hu hshift.l hP (r17_tau_small q)
  exact R17SpecReady.box_up p q hk hl hshift ho.1 ho.2 hch ht' ha' hC hN hps hl₁.2.1 hr₀
    hθ hφ hV hU hFe hB rfl (r17_row_g_up h hr r' he hz) (r17_row_z_eq h hr hr') hfi hf hd hg hu hh₁ hh₂

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17Nonzero

-/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped ComplexConjugate FourierTransform SchwartzMap
open R15

theorem r17_nonzero : R17SmoothNonzero := by
  intro J P
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually r17_row_ready,ht.eventually r17_spec_ready,
    hu.eventually_ge_atTop leftDivConst] with k hq hp h₀
  intro H hh hl M N Q D R A₀ A hphys hsc hrg x h hm e he he' s F B d hd t ht c hc y hy C hC P' hP hcop α ha
  have hR := hsc.rpos
  have hN : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hphys.short
  have hbox : 0 < r6BoxU H := Real.rpow_pos_of_pos r6_pos _
  obtain ⟨hF',hB'⟩ := r6_cut_pos hN (hN.trans_le hphys.order) hsc.qpos hsc.dpos hR
    (r4_zero_e_pos (H:=H) (by positivity) N) hbox
  have hFk := (r6_cuts_upper hR hF' hB' hrg.height).1
  have hF := r6_fit_F h hrg
  have hB := r6_fit_B h
  have hmax : 64*(F:ℝ)*((R:ℝ)*r5WSize (!s) R)*B ≤ (2:ℝ)^k :=
    (r17_size h hm hF hB).trans_eq (by unfold H;push_cast;rfl)
  let R₀ := (R:ℝ)*r5WSize (!s) R
  let θ := r16Slope d M y t
  let a := r16Row R₀ c
  let u := fun r r' => r17Value k F B R s α r r' (θ r) (-(θ r')) (r17Mode H N e C α)
  let w := fun r r' => (a r * conj (a r')) * u r r'
  have hξ : ∀ r ∈ P', ‖a r‖ ≤ 1 := fun r hr =>
    r17_factor (by unfold R₀;positivity) (hc _ (hP hr)) (by unfold R₀; exact_mod_cast (r5_physP_bounds (hP hr)).1)
  have hθ : ∀ r ∈ P', (64*B:ℝ)*|θ r| ≤ (H:ℝ)^(14*r6η) :=
    fun r hr => r17_scale_phase (r16_slope_bound h hB hd ht (hP hr) hy)
  have hw : ∀ r ∈ P', ∀ r' ∈ P', R6Up H ‖w r r'‖
      (x.z-2*x.wide-3/1000+r6Log H (r17RowG r r')+r6Log H (r17RowZ r r')) := by
    intro r hr r' hr'
    have hφ : (64*B:ℝ)*|-(θ r')| ≤ (H:ℝ)^(14*r6η) := by rw [abs_neg]; exact hθ _ hr'
    have hcell := r17_single hp hq h₀ rfl hl h hm he hrg.nlarge hC hF hB hB' (hP hr) (hP hr')
      (hcop r hr r' hr') (hcop r' hr' r hr) ha (hθ r hr) hφ
    have hval := r17_sum_row rfl hl h he hrg.nlarge hC (hP hr) (hP hr') hcell
    refine hval.of_le (norm_nonneg _) ?_
    unfold w
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_right (norm_nonneg _)
      (hξ r' hr')).trans (hξ r hr))
  have htotal := r17_row_log hl h hP hcop (W:=fun r r' => ‖w r r'‖)
    (b:=x.z-2*x.wide-3/1000) hw
  refine (htotal.of_le (norm_nonneg _) ?_).raise (by unfold r6ι;linarith)
  have hsum := r17_expand hR hP hB' hFk hmax ha ht d M R₀ y c (r17Mode H N e C α)
  exact (congrArg norm hsum).le.trans ((norm_sum_le P' (fun r => ∑ r' ∈ P',w r r')).trans
    (sum_le_sum fun r _ => norm_sum_le P' (w r)))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17GramSplit

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

set_option maxHeartbeats 600000 in
theorem r17_full_square_le {F R D K C e k X : ℕ} [NeZero e]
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
    {E : ℝ} (hgeo : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ‖r3Combined e ((2^k:ℕ):ℤ) s I a G N B A P ξ r3Nonzero‖ ≤ E) :
    |r3SecondExponentialSquare B 1 (((2^k : ℕ):ℤ) * e) A (r3Congruent e I T) P ξ
      (fun v => a v.1 * w v.2)| ≤
      8 * (F : ℝ) * B * R * D * (r3Tau (B * (2 * R) * (2 * D)) : ℝ)^2 *
        (((2*C + 1) * (X / e + 1) : ℕ) : ℝ) * (W*W') +
      2 * (64 * (F:ℝ) * B^2 * R^2 * D^2 *
        ((2 * (W*N*‖𝓕 (G : ℝ → ℂ) 0‖) / e) * r3Tau (2^k * r3Height B F R D K)) + E) := by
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
      ‖r3Off B (H*e) A V P ξ Ψ s‖ ≤ (64 * (F:ℝ) * B^2 * R^2 * D^2 *
        ((2 * (W*N*‖𝓕 (G : ℝ → ℂ) 0‖) / e) * r3Tau (2^k * r3Height B F R D K)) + E) := by
    rw [r3_off_split H s I T a w G hN (fun c hc => ⟨hI' c hc,hIe c hc⟩)
      hg hw B A P ξ (fun p hp => ⟨hP' p hp, he p hp⟩)]
    refine (norm_add_le _ _).trans (add_le_add
      (r3_zero_total hR hD hK hC hH hs I hI a hW ha G hN B A P hF hP hX ξ hξ) ?_)
    exact hgeo s hs
  rw [← Real.norm_eq_abs, ← Complex.norm_real,
    r3_sq_eq B (H*e) A V P ξ Ψ (fun v hv => hI' _ (mem_product.mp (mem_filter.mp hv).1).1)
      hP' hX, two_mul ((64 * (F:ℝ) * B^2 * R^2 * D^2 *
        ((2 * (W*N*‖𝓕 (G : ℝ → ℂ) 0‖) / e) * r3Tau (2^k * r3Height B F R D K)) + E)), ← add_assoc]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (r3_diag hR hD B (H*e) A V P hF hP hv ξ Ψ hξ (mul_nonneg hW hW') hΨ)
    (hoff 1 (Or.inl rfl)))) (hoff (-1) (Or.inr rfl)))
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17GramDouble

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Finset
noncomputable section

variable {H M N Q D R e B : ℕ} {s : Bool} {x : R6Axis} [hh : R6Large H]

theorem R6Axis.b_lower (x : R6Axis) : 2*r6ι ≤ x.b := by
  have hq := x.q1
  have hd := x.d1
  have hh := x.high
  rcases x.cut with ⟨hn,_,_,_,hu⟩|⟨hn,_,_,_,hu⟩
  · rw [hbSplit,ite_eq_left hn] at hq
    unfold R6Axis.b
    unfold r6ι r6η at *
    linarith
  · rw [hbSplit,ite_eq_right (not_lt.mpr hn)] at hq
    unfold R6Axis.b
    unfold r6ι r6η at *
    linarith

theorem r17_fit_double (h : R6Fit H M N Q D R s x) :
    R6Up H ((2*r6DispB M Q D R ((H:ℝ)^r6η):ℕ):ℝ) x.b := by
  have hc := (r6_cst (by norm_num : (0:ℝ) ≤ 32) (by norm_num)).times (r6_from_eq h.q)
  have hv := (r6_exact H r6η).times
    ((((hc.times (r6_from_eq h.d)).times (r6_from_eq h.r)).times (r6_from_eq h.r)).over h.ml)
  have h' := hv.plus (r6_unit H) (c := x.b-2*r6ι)
    (by unfold R6Axis.b; linarith [x.u0,r6_ιpos]) (by linarith [x.b_lower])
  have h₂ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (h₂.times (h'.of_le (Nat.cast_nonneg _) (Nat.ceil_lt_add_one hv.nn).le)).raise (by linarith)

theorem r17_second_unit (h : R6Fit H M N Q D R s x) (hb : R6Up H B x.b) : B ≤ H := by
  have hx : x.b ≤ 1 := by linarith [x.b2,x.wt,x.r2,x.w0]
  have hu := (hb.raise hx).le
  rw [Real.rpow_one] at hu
  exact Nat.cast_le.mp hu

omit hh in
theorem r17_xi_bound {c : ℕ × ℕ → ℂ} (hc : ∀ r∈r5PhysP s H R e, ‖c r‖ ≤ 1)
    (hr : 0<R) (d M B : ℕ) (y : ℝ) (t : ℤ) (j : ℤ) {r : ℕ × ℕ} (h : r ∈ r5PhysP s H R e) :
    ‖r16Xi d M ((R:ℝ)*r5WSize (!s) R) c y B (t*j) r‖ ≤ 1 := by
  have ht := r5_wsize_pos (!s) hr
  have hp := (r5_physP_bounds h).1
  rw [r16Xi,r16W,norm_mul]
  exact (mul_le_mul (r16_cut_bounds _).1
    (r5_xi_norm d M (by positivity) y (t*j) r (by exact_mod_cast hp) (hc r h))
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17GramCosts

-/
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {H M N Q D R F B K T e C k J : ℕ} {s : Bool} {x : R6Axis}
  [hh : R6Large H]

theorem r17_cost_off (hk : H = 2^k) (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (he : e ∈ r4Aux H N) :
    R6Up H (r6OffCost F B R (r5WSize (!s) R) (r5WSize s R) e k
      0 N (1/(H:ℝ)^2 + (H:ℝ)^(x.z-1/1000)) 0)
      (x.z-1598*r6ι) := by
  have hR := r6_from_eq h.r
  have hT := r6_from_eq h.t
  have hN := r6_from_eq h.n
  have hW := r6_from_eq h.w
  have hE := (r6_fit_e h he).1
  have hX := r6_real_height hf hb hR hT hW
  have hY : R6Up H (2^k:ℕ) 1 := by rw [← hk];exact ⟨by positivity,by simp⟩
  have hτ := hl.tau (2^k*r3Height B F R (r5WSize (!s) R) (r5WSize s R))
    (by rw [Nat.cast_mul];exact (hY.times hX).raise (by norm_num))
  have hc₆ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 64) le_rfl
  have h₁ := ((((hc₆.times hf).times (hb.power 2)).times (hR.power 2)).times (hT.power 2)).times
    (((((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (hN.times hl.integral)).over hE).times hτ)
  have h₂ := h₁.raise (b := x.z-1600*r6ι) (by norm_num;linarith only [x.zero,r6_ιpos])
  have h₇ := (r6_exact H (x.z-1/1000)).raise
    (b:=x.z-1600*r6ι) (by unfold r6ι;linarith)
  have h₈ : R6Up H (1/(H:ℝ)^2) (0-2) :=
    (r6_unit H).over (by norm_num : (H:ℝ)^(2:ℝ) ≤ (H:ℝ)^2)
  have h₉ := h₈.plus h₇ (by unfold r6ι;linarith [x.z0]) le_rfl
  have h₁₀ := (h₂.plus h₉ (by linarith only [r6_ιpos]) le_rfl).raise
    (b:=x.z-1598*r6ι) (by linarith)
  simpa only [r6OffCost,zero_mul,mul_zero,add_zero] using h₁₀

theorem r17_cost_geo (hk : H = 2^k) (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (he : e ∈ r4Aux H N) (hc : C ≤ 3*(N*r5WSize s R)) :
    R6Up H (r6GeoCost s N R e F B C k
      0 (1/(H:ℝ)^2 + (H:ℝ)^(x.z-1/1000)) 0)
      (x.z-1596*r6ι) := by
  have hR := r6_from_eq h.r
  have hT := r6_from_eq h.t
  have hN := r6_from_eq h.n
  have hE := (r6_fit_e h he).1
  have hX := (hb.times (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times hR)).times (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times hT)
  have hτ := hl.tau (B * (2*R) * (2*r5WSize (!s) R))
    (by push_cast; exact hX.raise (by unfold r6ι;linarith [x.b2,x.r2,x.wt,x.w0]))
  have h₁ := (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r6_fit_C h hc)).plus (r6_unit H) le_rfl
    (by linarith [x.w0,x.nr.1,r6_ιpos])
  have h₃ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  have h₄ := ((h₃.times hN).over hE).of_le (Nat.cast_nonneg (α := ℝ) ((3*N)/e))
    (by refine Nat.cast_div_le.trans ?_;push_cast;exact le_rfl)
  have h₅ := h₄.plus (r6_unit H) le_rfl (by linarith [x.n1,r6_ιpos])
  have h₆ := h₁.times h₅
  have h₇ : R6Up H (((2*C+1)*((3*N)/e+1):ℕ):ℝ) (x.n+x.w+x.n-x.a+5*r6ι) := by
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    exact h₆.raise (by linarith)
  have h₈ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have h₉ := (((((h₈.times hf).times hb).times hR).times hT).times (hτ.power 2)).times h₇
  have h₁₀ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r17_cost_off hk hl h hf hb he)
  exact (h₉.plus h₁₀ (by norm_num;linarith only [x.diag,r6_ιpos]) le_rfl).raise (by linarith)

theorem r17_cost_square (hk : H = 2^k) (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (hn : 20 ≤ N*r5WSize s R) (he : e ∈ r4Aux H N) :
    R6Up H (r5SquareBound s H N R e (fun C =>
      r6GeoCost s N R e F B C k
      0 (1/(H:ℝ)^2 + (H:ℝ)^(x.z-1/1000)) 0))
      (x.z-1591*r6ι) := by
  unfold r5SquareBound
  rw [show x.z-1591*r6ι = r6ι+(4*r6ι+(x.z-1596*r6ι)) by ring]
  exact r6_sum_up (r6_centers _) fun C hc => (r6_color_cost hk hl h e).times
    (r17_cost_geo hk hl h hf hb he (r5_centers_range hn hc).2.2)

end
end Goldbach.Dyadic2k.HighModulus
end

