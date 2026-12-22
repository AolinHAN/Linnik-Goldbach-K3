import K3.PrimeSums.Approximation
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.MinorDivisorBounds

/-! # Cyclic windows and the comparison of quadratic forms -/

/-! Elementary estimates for geometric sums and rational shifts. -/
noncomputable section
open Finset
open scoped Real
namespace K3

theorem wave_one_real (t : ℝ) :
    wave 1 (t:Torus) = Complex.exp (Complex.I * ((2*Real.pi*t : ℝ):ℂ)) := by
  rw [wave_as_phase,LinnikK3Outside.SteppedVariance.phase]
  congr 1
  push_cast
  ring

theorem short_rep (x : Torus) : ∃ t : ℝ, (t:Torus) = x ∧ |t| = ‖x‖ ∧ |t| ≤ 1/2 := by
  obtain ⟨t⟩ := x
  have hr : ((↑(round t) : ℝ) : Torus) = 0 := by
    rw [show (↑(round t) : ℝ) = (round t) • (1:ℝ) by rw [zsmul_eq_mul,mul_one],
      AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero]
  have he : (((t - round t : ℝ)):Torus) = (t:Torus) := by
    rw [AddCircle.coe_sub,hr,sub_zero]
  have hu : |t - round t| ≤ (1:ℝ)/2 := abs_sub_round t
  refine ⟨t-round t,he,?_,hu⟩
  change |t-(round t : ℝ)| = ‖(t:Torus)‖
  rw [AddCircle.norm_eq' _ (by norm_num : (0:ℝ)<1),inv_one,one_mul,one_mul]

theorem chord_lower (x : Torus) : 4 * ‖x‖ ≤ ‖wave 1 x - 1‖ := by
  obtain ⟨t,rfl,ht,hu⟩ := short_rep x
  rw [← ht,wave_one_real,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_two]
  have hp := Real.pi_pos
  have he : |2*Real.pi*t/2| = Real.pi * |t| := by
    rw [show 2*Real.pi*t/2 = Real.pi*t by ring,abs_mul,abs_of_pos hp]
  have hb : |2*Real.pi*t/2| ≤ Real.pi/2 := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hu hp.le]
  have hv := Real.mul_abs_le_abs_sin hb
  rw [he,← mul_assoc, div_mul_cancel₀ _ hp.ne'] at hv
  linarith only [hv]

theorem wave_nat_pow (d j : ℕ) (x : Torus) :
    wave ((j:ℤ)*d) x = wave d x ^ j := by
  induction j with
  | zero => simp [wave]
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul,show wave ((j:ℤ)*d+d) x =
      wave ((j:ℤ)*d) x * wave d x from fourier_add,ih,pow_succ]

theorem block_geom (d H : ℕ) (x : Torus) :
    block0 d H x = ∑ j ∈ range H, wave d x ^ j := by
  simp only [block0,wave_nat_pow]

theorem block_norm (d H : ℕ) (x : Torus) : ‖block d H x‖ = ‖block0 d H x‖ := by
  rw [block_shift,norm_mul,wave_norm,one_mul]

theorem block_bound (d H : ℕ) (x : Torus) : ‖block d H x‖ ≤ (H:ℝ) := by
  rw [block_norm,block0]
  exact (norm_sum_le _ _).trans_eq (by simp only [wave_norm,sum_const,card_range,nsmul_eq_mul,
    mul_one])

theorem block_geom_bound (d H : ℕ) (x : Torus) :
    ‖block d H x‖ * ‖d • x‖ ≤ (1:ℝ)/2 := by
  have hu := chord_lower (d • x)
  rw [wave_index,one_mul] at hu
  have hv : ‖block d H x‖ * ‖wave d x - 1‖ ≤ 2 := by
    rw [block_norm,← norm_mul,block_geom,geom_sum_mul]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_pow,wave_norm,one_pow,norm_one];norm_num)
  linarith only [hv,mul_le_mul_of_nonneg_left hu (norm_nonneg (block d H x))]

theorem block_price {N d H : ℕ} (hd : 0 < d) (h : d*H ≤ N) (x : Torus) :
    ‖block d H x‖ ≤ 2*((N:ℝ)/arcB N x) := by
  rw [← mul_div_assoc,le_div_iff₀ (B_pos N x)]
  have hu : ‖block d H x‖ * d ≤ N := by
    refine (mul_le_mul_of_nonneg_right (block_bound d H x) (Nat.cast_nonneg d)).trans ?_
    rw [mul_comm]
    exact_mod_cast h
  have hv := mul_le_mul_of_nonneg_left (block_geom_bound d H x) (Nat.cast_nonneg (α:=ℝ) N)
  have he := mul_le_mul_of_nonneg_left (B_le N d hd x) (norm_nonneg (block d H x))
  linarith only [hu,hv,he,Nat.cast_nonneg (α:=ℝ) N]

theorem block_cont (d H : ℕ) : Continuous (block d H) :=
  continuous_finsetSum _ (fun _ _ => continuous_wave _)

theorem block_rep (d H : ℕ) (x : Torus) :
    block d H x = block 1 H (d • x) := by
  unfold block
  exact sum_congr rfl fun j _ => by rw [Nat.cast_one,mul_one,wave_index]

theorem block_geometric_shift {q : ℕ} [NeZero q] (d : ℕ) (x : Torus) (v v' : ZMod q) :
    wave d (x+shift v) ^q = wave ((d*q:ℕ):ℤ) (x+shift v') := by
  rw [← wave_nat_pow,mul_comm (q:ℤ) (d:ℤ),← wave_index,Nat.cast_mul,← wave_index,
    smul_add,smul_add,shift_q,shift_q,add_zero]

end K3


namespace K3

theorem geom_split (a : ℂ) (u v : ℕ) :
    (∑ j ∈ range (u+v), a^j) =
    (∑ j ∈ range u, a^j) + a^u * (∑ j ∈ range v, a^j) := by
  rw [sum_range_add]
  simp only [pow_add,mul_sum]

theorem geom_product (a : ℂ) (q m : ℕ) :
    (∑ j ∈ range (q*m), a^j) = (∑ j ∈ range q, a^j) *
      ∑ j ∈ range m, (a^q)^j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, geom_split,ih,pow_mul,sum_range_succ]
    ring

theorem block_shorter {q : ℕ} [NeZero q] (d Z : ℕ) (x : Torus) (v v' : ZMod q) :
    ‖block d Z (x+shift v)‖ ≤
      (q:ℝ) * (‖block (d*q) (Z/q) (x+shift v')‖ + 1) := by
  let a := wave d (x+shift v)
  have h (l : ℕ) : ‖∑ j ∈ range l, a^j‖ ≤ (l:ℝ) := by
    have ht := block_bound d l (x+shift v)
    rw [block_norm, block_geom] at ht
    exact ht
  have he : ∑ j ∈ range (Z/q), (a^q)^j = block0 (d*q) (Z/q) (x+shift v') := by
    rw [block_geom, show a^q = wave ((d*q:ℕ):ℤ) (x+shift v') from block_geometric_shift _ _ _ _]
  have hr : (↑(Z%q):ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt Z (NeZero.pos _)).le
  rw [block_norm,block_geom, block_norm]
  change ‖∑ j ∈ range Z, a^j‖ ≤ _
  conv_lhs => rw [← Nat.div_add_mod Z q, geom_split,geom_product,he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_pow,show ‖a‖ = 1 from wave_norm _ _,one_pow,one_mul,mul_add,mul_one]
  exact add_le_add (mul_le_mul_of_nonneg_right (h q) (norm_nonneg _)) ((h _).trans hr)

theorem block_dyadic (d H : ℕ) (hh : 0 < H) (x : Torus) :
    ‖block d H x‖ ≤ 32 * ∑ k ∈ range (Nat.log 2 H+1),
      ‖block d (2^k) x‖^2 / ((2^k:ℕ):ℝ) := by
  obtain ⟨t,rfl,_,_⟩ := short_rep x
  simp only [block_norm,block_real]
  exact LinnikK3Outside.SteppedVariance.dyadic_majorant H hh _

theorem block_kernel_shift {q : ℕ} [NeZero q] (d Z : ℕ) (hz : q ≤ Z)
    (x : Torus) (v v' : ZMod q) :
    ‖block d Z (x+shift v)‖ ≤
    33 * (q:ℝ) * ∑ k ∈ range (Nat.log 2 (Z/q)+1),
      ‖block (d*q) (2^k) (x+shift v')‖^2 / ((2^k:ℕ):ℝ) := by
  have hp := Nat.div_pos hz (NeZero.pos q)
  have hb := block_dyadic (d*q) _ hp (x+shift v')
  let a := fun k : ℕ =>
    ‖block (d*q) (2^k) (x+shift v')‖^2 / ((2^k:ℕ):ℝ)
  have h1 : 1 ≤ ∑ k ∈ range (Nat.log 2 (Z/q)+1), a k := by
    have hu : a 0 = 1 := by
      simp [a,block_norm,block_geom]
    exact hu.symm.le.trans (single_le_sum (s:=range (Nat.log 2 (Z/q)+1)) (f:=a)
      (fun _ _ => by unfold a;positivity) (mem_range.mpr (Nat.succ_pos _)))
  refine (block_shorter d Z x v v').trans ?_
  unfold a at h1
  rw [mul_comm 33,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [h1,hb]) (Nat.cast_nonneg _)

end K3
end

/-! The symmetric kernel and the weighted Schur inequality in §6.
Only the integral against |g|² is used. There is no supremum of a row. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace K3

abbrev PairCircle := Torus × Torus
abbrev productHaar : Measure PairCircle := haar.prod haar

def fejer (K : ℕ) (x : Torus) : ℝ := ‖block0 1 K x‖^2 / K

def interval (Z : ℕ) := Ico Z (2*Z)

def kernel (M Z : ℕ) (x y : Torus) :=
  ∑ s ∈ interval Z, ∑ t ∈ interval Z, fejer (2*M) (s • x - t • y)

def rowMass (M Z : ℕ) (H : Torus → ℝ) (x : Torus) :=
  ∫ y, kernel M Z x y * H y ∂haar

def weightedRow (M Z : ℕ) (H : Torus → ℝ) (g : Torus → ℂ) :=
  ∫ x, ‖g x‖^2 * rowMass M Z H x ∂haar

def pairMass (M Z : ℕ) (g : Torus → ℂ) :=
  ∫ p : PairCircle, (‖g p.1‖ * ‖g p.2‖) * kernel M Z p.1 p.2 ∂productHaar

theorem interval_card (Z : ℕ) : (interval Z).card = Z := by
  rw [interval,Nat.card_Ico];omega

theorem block0_cont (d K : ℕ) : Continuous (block0 d K) :=
  continuous_finsetSum _ fun _ _ => continuous_wave _

theorem fejer_cont (K : ℕ) : Continuous (fejer K) :=
  ((block0_cont _ _).norm.pow 2).div_const _

theorem fejer_nonneg (K : ℕ) (x : Torus) : 0 ≤ fejer K x := by
  unfold fejer;positivity

theorem fejer_neg (K : ℕ) (x : Torus) : fejer K (-x) = fejer K x := by
  have h : block0 1 K (-x) = conj (block0 1 K x) := by
    rw [block0,block0,map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show wave ((j:ℤ)*↑(1:ℕ)) (-x) = wave (-((j:ℤ)*↑(1:ℕ))) x by
      simp only [wave,fourier_apply,smul_neg,neg_smul]]
    exact fourier_neg
  rw [fejer,fejer,h,Complex.norm_conj]

theorem kernel_symm (M Z : ℕ) (x y : Torus) : kernel M Z y x = kernel M Z x y := by
  unfold kernel
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [← fejer_neg,neg_sub]

theorem kernel_nonneg (M Z : ℕ) (x y : Torus) : 0 ≤ kernel M Z x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => fejer_nonneg _ _

theorem kernel_cont (M Z : ℕ) :
    Continuous fun p : PairCircle => kernel M Z p.1 p.2 :=
  continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
    (fejer_cont _).comp (((continuous_nsmul s).comp continuous_fst).sub
      ((continuous_nsmul t).comp continuous_snd))

theorem row_nonneg {H : Torus → ℝ} (hH : ∀ x, 0 ≤ H x) (M Z : ℕ) (x : Torus) :
    0 ≤ rowMass M Z H x :=
  integral_nonneg fun _ => mul_nonneg (kernel_nonneg _ _ _ _) (hH _)

theorem kernel_integrable {a b : Torus → ℝ} (ha : Integrable a haar)
    (hb : Integrable b haar) (M Z : ℕ) :
    Integrable (fun p : PairCircle => (a p.1*b p.2) * kernel M Z p.1 p.2) productHaar := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (kernel_cont M Z).continuousOn
  exact (ha.mul_prod hb).mul_bdd (c:=C) (kernel_cont M Z).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC x (Set.mem_univ x))

theorem pairMass_integrable (M Z : ℕ) {g : Torus → ℂ} (hg : OnCircle g) :
    Integrable (fun p : PairCircle => (‖g p.1‖ * ‖g p.2‖) * kernel M Z p.1 p.2) productHaar := by
  have hi := (hg.integrable (by norm_num)).norm
  exact kernel_integrable hi hi _ _

theorem pairMass_nonneg (M Z : ℕ) (g : Torus → ℂ) : 0 ≤ pairMass M Z g :=
  integral_nonneg fun _ => mul_nonneg (by positivity) (kernel_nonneg _ _ _ _)

theorem weighted_integrable (M Z : ℕ) {g : Torus → ℂ} {H : Torus → ℝ}
    (hg : OnCircle g) (hH : Continuous H) :
    Integrable (fun x => ‖g x‖^2 * rowMass M Z H x) haar := by
  have hi := (kernel_integrable (int_sq hg) (circle_int hH) M Z).integral_prod_left
  simpa only [rowMass,mul_assoc,mul_comm (H _) (kernel _ _ _ _),integral_const_mul] using hi

theorem weighted_as_pair (M Z : ℕ) {g : Torus → ℂ} {H : Torus → ℝ}
    (hg : OnCircle g) (hH : Continuous H) :
    (∫ p : PairCircle, (‖g p.1‖^2 * H p.2)*kernel M Z p.1 p.2 ∂productHaar) =
       weightedRow M Z H g := by
  rw [integral_prod _ (kernel_integrable (int_sq hg) (circle_int hH) M Z)]
  simp only [weightedRow,rowMass,mul_assoc,mul_comm (H _) (kernel _ _ _ _),integral_const_mul]

theorem schur_point {g : Torus → ℂ} {H : Torus → ℝ} (hH : ∀ x, 0 ≤ H x)
    (hg : ∀ x, g x ≠ 0 → 1 ≤ H x) (x y : Torus) :
    2*(‖g x‖*‖g y‖) ≤ ‖g x‖^2 * H y + ‖g y‖^2 * H x := by
  by_cases hx : g x = 0
  · simp only [hx,norm_zero,zero_mul,mul_zero,ne_eq,OfNat.ofNat_ne_zero,
       not_false_eq_true,zero_pow,zero_add]
    exact mul_nonneg (sq_nonneg _) (hH _)
  by_cases hy : g y = 0
  · simp only [hy,norm_zero,zero_mul,mul_zero,ne_eq,OfNat.ofNat_ne_zero,
       not_false_eq_true,zero_pow,add_zero]
    exact mul_nonneg (sq_nonneg _) (hH _)
  have ht := mul_le_mul_of_nonneg_left (hg x hx) (sq_nonneg ‖g y‖)
  have hu := mul_le_mul_of_nonneg_left (hg y hy) (sq_nonneg ‖g x‖)
  linarith only [ht,hu,sq_nonneg (‖g x‖-‖g y‖)]

theorem weighted_schur (M Z : ℕ) {g : Torus → ℂ} {H : Torus → ℝ}
    (hg : OnCircle g) (hH : Continuous H) (hp : ∀ x, 0 ≤ H x)
    (hs : ∀ x, g x ≠ 0 → 1 ≤ H x) :
    pairMass M Z g ≤ weightedRow M Z H g := by
  let A := fun p : PairCircle => (‖g p.1‖^2 * H p.2)*kernel M Z p.1 p.2
  have ha : Integrable A productHaar := kernel_integrable (int_sq hg) (circle_int hH) _ _
  have hb : Integrable (fun p : PairCircle => A p.swap) productHaar := ha.swap
  have he : (∫ p, A p ∂productHaar) = weightedRow M Z H g := weighted_as_pair M Z hg hH
  have hswap : (∫ p : PairCircle, A p.swap ∂productHaar) = weightedRow M Z H g :=
    (integral_prod_swap A).trans he
  have hu : 2*pairMass M Z g ≤ (∫ p, A p ∂productHaar) +
      ∫ p : PairCircle, A p.swap ∂productHaar := by
    rw [pairMass,← integral_const_mul, ← integral_add ha hb]
    apply integral_mono ((pairMass_integrable M Z hg).const_mul _) (ha.add hb)
    intro p
    dsimp only [A,Function.comp_apply,Pi.add_apply,Prod.fst_swap,Prod.snd_swap]
    rw [kernel_symm M Z p.1 p.2,← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (schur_point hp hs p.1 p.2) (kernel_nonneg _ _ _ _)
  rw [he,hswap] at hu
  linarith only [hu]

end K3
end

/-! The triangular Fourier weights by pairs of indices. Keeping both
indices gives the factor 2 in the majorization of [M,2M). -/
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate
namespace K3

def mode (Z : ℕ) (b : ℕ → ℂ) (k : ℤ) (x : Torus) : ℂ :=
  ∑ s ∈ interval Z, b s * wave k (s • x)

def bilinear (M Z : ℕ) (a b : ℕ → ℂ) (x : Torus) : ℂ :=
  ∑ k ∈ interval M, a k * mode Z b k x

def freq (M u v : ℕ) : ℤ := (M:ℤ) + u - v

def packet (M Z : ℕ) (b : ℕ → ℂ) (p : PairCircle) : ℂ :=
  ∑ u ∈ range (2*M), ∑ v ∈ range (2*M),
    mode Z b (freq M u v) p.1 * conj (mode Z b (freq M u v) p.2)

theorem mode_cont (Z : ℕ) (b : ℕ → ℂ) (k : ℤ) : Continuous (mode Z b k) :=
  continuous_finsetSum _ fun s _ => continuous_const.mul
    ((continuous_wave _).comp (continuous_nsmul s))

theorem bilinear_cont (M Z : ℕ) (a b : ℕ → ℂ) : Continuous (bilinear M Z a b) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (mode_cont _ _ _)

theorem packet_cont (M Z : ℕ) (b : ℕ → ℂ) : Continuous (packet M Z b) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    ((mode_cont _ _ _).comp continuous_fst).mul
      (Complex.continuous_conj.comp ((mode_cont _ _ _).comp continuous_snd))

theorem triangle_cover (M : ℕ) (f : ℤ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (M:ℝ) * ∑ k ∈ interval M, f k ≤
      ∑ u ∈ range (2*M), ∑ v ∈ range (2*M), f (freq M u v) := by
  rw [sum_comm (s:=range (2*M))]
  have he (v : ℕ) : ∑ k ∈ interval M, f k =
      ∑ u ∈ Ico v (v+M), f (freq M u v) := by
    rw [interval,sum_Ico_eq_sum_range,sum_Ico_eq_sum_range,
      Nat.add_sub_cancel_left,show 2*M-M=M by omega]
    exact sum_congr rfl fun j _ => by rw [show freq M (v+j) v = ((M+j:ℕ):ℤ) by
      unfold freq;push_cast;ring]
  have hk : (M:ℝ) * ∑ k ∈ interval M, f k = ∑ _v ∈ range M, ∑ k ∈ interval M, f k := by
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [hk]
  refine le_trans (b:=∑ v ∈ range M, ∑ u ∈ range (2*M), f (freq M u v)) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun _ _ _ => sum_nonneg fun _ _ => hf _))
  refine sum_le_sum (fun v hv => ?_)
  rw [he v]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hf _)
  intro u hu
  rw [mem_Ico] at hu
  rw [mem_range] at hv ⊢
  omega

theorem fejer_expand (K : ℕ) (x : Torus) :
    ∑ u ∈ range K, ∑ v ∈ range K, wave ((u:ℤ)-v) x =
      ((‖block0 1 K x‖^2:ℝ):ℂ) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,block0,map_sum,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [Nat.cast_one,mul_one,mul_one,sub_eq_add_neg]
  change fourier ((u:ℤ)+ -v) x = fourier (u:ℤ) x * conj (fourier (v:ℤ) x)
  rw [fourier_add,fourier_neg]

theorem packet_wave (M : ℕ) (x : Torus) :
    ∑ u ∈ range (2*M), ∑ v ∈ range (2*M), wave (freq M u v) x =
      wave M x * ((‖block0 1 (2*M) x‖^2:ℝ):ℂ) := by
  rw [← fejer_expand,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [freq,add_sub_assoc]
  exact fourier_add

theorem mode_product (Z : ℕ) (b : ℕ → ℂ) (k : ℤ) (x y : Torus) :
    mode Z b k x * conj (mode Z b k y) =
    ∑ s ∈ interval Z, ∑ t ∈ interval Z,
      b s * conj (b t) * wave k (s • x - t • y) := by
  rw [mode,mode,map_sum,sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_mul,wave_sub_arg]
  ring

theorem sum_four {ι κ : Type*} {R : Type*} [AddCommMonoid R]
    (A : Finset ι) (B : Finset κ) (f : ι → ι → κ → κ → R) :
    (∑ i ∈ A, ∑ j ∈ A, ∑ s ∈ B, ∑ t ∈ B, f i j s t) =
    ∑ s ∈ B, ∑ t ∈ B, ∑ i ∈ A, ∑ j ∈ A, f i j s t := by
  simp_rw [Finset.sum_comm (s:=A) (t:=B)]

theorem packet_eq (M Z : ℕ) (b : ℕ → ℂ) (p : PairCircle) :
    packet M Z b p =
    ∑ s ∈ interval Z, ∑ t ∈ interval Z, b s * conj (b t) *
      (wave M (s • p.1 - t • p.2) *
        ((‖block0 1 (2*M) (s • p.1 - t • p.2)‖^2:ℝ):ℂ)) := by
  simp only [packet,mode_product]
  rw [sum_four (range (2*M)) (interval Z)]
  simp only [← mul_sum,packet_wave]

theorem fejer_scale {K : ℕ} (hK : 0 < K) (x : Torus) :
    (K:ℝ) * fejer K x = ‖block0 1 K x‖^2 :=
  mul_div_cancel₀ _ (by positivity)

theorem packet_bound {M Z : ℕ} (hM : 0 < M) {b : ℕ → ℂ} {B : ℝ}
    (hb : ∀ s ∈ interval Z, ‖b s‖ ≤ B) (p : PairCircle) :
    ‖packet M Z b p‖ ≤ B^2 * (2*(M:ℝ)) * kernel M Z p.1 p.2 := by
  rw [packet_eq,kernel,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_conj,wave_norm,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _),mul_assoc (B^2),
    show 2*(M:ℝ) = ((2*M:ℕ):ℝ) by push_cast;rfl,fejer_scale (by positivity)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul (hb s hs) (hb t ht) (norm_nonneg _) ((norm_nonneg _).trans (hb s hs))).trans_eq
      (sq B).symm) (sq_nonneg _)

end K3
end

/-! Frequency indexing for the kernel row. Coefficients of H use
the negative sign and H itself is real-valued. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace K3

def hCoeff (H : Torus → ℝ) (k : ℤ) : ℂ :=
  ∫ x, wave (-k) x * (H x:ℂ) ∂haar

def coeffPair (H : Torus → ℝ) (n : ℕ) : ℝ :=
  ‖hCoeff H n‖ + ‖hCoeff H (-(n:ℤ))‖

def coeffMass (H : Torus → ℝ) (N : ℕ) : ℝ :=
  ‖hCoeff H 0‖ + ∑ n ∈ Icc 1 N, coeffPair H n

def BandLimited (H : Torus → ℝ) (N : ℕ) : Prop :=
  ∀ j : ℤ, N < j.natAbs → hCoeff H j = 0

theorem coeffPair_nonneg (H : Torus → ℝ) (n : ℕ) : 0 ≤ coeffPair H n :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem coeffMass_nonneg (H : Torus → ℝ) (N : ℕ) : 0 ≤ coeffMass H N :=
  add_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => coeffPair_nonneg _ _)

theorem coeff_zero {H : Torus → ℝ} (hp : ∀ x, 0 ≤ H x) :
    ‖hCoeff H 0‖ = ∫ x, H x ∂haar := by
  simp only [hCoeff,neg_zero,show ∀ x : Torus, wave 0 x = 1 from fun _ => fourier_zero,
    one_mul,integral_complex_ofReal,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg hp)]

theorem coeffPair_zero {H : Torus → ℝ} {N : ℕ} (hb : BandLimited H N)
    {n : ℕ} (hn : N < n) : coeffPair H n = 0 := by
  rw [coeffPair,hb _ (by simpa),hb _ (by simpa),norm_zero,zero_add]

theorem sum_diff_bound {K u : ℕ} (hu : u < K) (f : ℤ → ℝ)
    (hf : ∀ k, 0 ≤ f k) :
    (∑ v ∈ range K, f ((u:ℤ)-v)) ≤
       f 0 + ∑ l ∈ Icc 1 K, (f l + f (-(l:ℤ))) := by
  let p := fun l : ℕ => (l:ℤ)
  let m := fun l : ℕ => -(l:ℤ)
  let a := fun v : ℕ => (u:ℤ) - v
  let s := Icc 1 K
  have hp : Function.Injective p := fun i j he => by unfold p at he;omega
  have hm : Function.Injective m := fun i j he => by unfold m at he;omega
  have ha : Function.Injective a := fun i j he => by unfold a at he;omega
  have hd : Disjoint (s.image p) (s.image m) := by
    refine disjoint_left.mpr ?_
    intro n hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,h⟩ := mem_image.mp hy
    have := (mem_Icc.mp hi).1
    unfold p m at h
    omega
  have h0 : 0 ∉ s.image p ∪ s.image m := by
    intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨i,hi,he⟩ := mem_image.mp h
      have := (mem_Icc.mp hi).1
      unfold p at he;omega
    · obtain ⟨i,hi,he⟩ := mem_image.mp h
      have := (mem_Icc.mp hi).1
      unfold m at he;omega
  have hsub : (range K).image a ⊆ insert 0 (s.image p ∪ s.image m) := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    rw [mem_range] at hv
    rcases lt_trichotomy u v with h|h|h
    · exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr
        ⟨v-u,mem_Icc.mpr (by omega),by unfold a m;omega⟩))
    · exact mem_insert.mpr (Or.inl (by unfold a;omega))
    · exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr
        ⟨u-v,mem_Icc.mpr (by omega),by unfold a p;omega⟩))
  have he := sum_le_sum_of_subset_of_nonneg (f:=f) hsub (fun i _ _ => hf i)
  rw [sum_image ha.injOn,sum_insert h0,sum_union hd,sum_image hp.injOn,sum_image hm.injOn,
    ← sum_add_distrib] at he
  exact he

theorem interval_mode_pos (Z k : ℕ) (x : Torus) :
    ‖∑ s ∈ interval Z, wave (k:ℤ) (s • x)‖ = ‖block k Z x‖ := by
  have he : (∑ s ∈ interval Z, wave (k:ℤ) (s • x)) =
      wave ((Z:ℤ)*k) x * block0 k Z x := by
    rw [interval,sum_Ico_eq_sum_range,show 2*Z-Z=Z by omega,block0,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [wave_index,Nat.cast_add,mul_comm (k:ℤ),add_mul]
    exact fourier_add
  rw [he,norm_mul,wave_norm,one_mul,block_norm]

theorem interval_mode_neg (Z k : ℕ) (x : Torus) :
    ‖∑ s ∈ interval Z, wave (-(k:ℤ)) (s • x)‖ = ‖block k Z x‖ := by
  have h (s : ℕ) : wave (-(k:ℤ)) (s • x) = conj (wave k (s • x)) := fourier_neg
  simp only [h,← map_sum,Complex.norm_conj,interval_mode_pos]

def rowFrequency (Z t : ℕ) (H : Torus → ℝ) (x : Torus) (k : ℤ) : ℂ :=
  (∑ s ∈ interval Z, wave k (s • x)) * hCoeff H (k*t)

def rowTerms (M Z t : ℕ) (H : Torus → ℝ) (x : Torus) : ℝ :=
  ∑ l ∈ Icc 1 (2*M), coeffPair H (l*t) * ‖block l Z x‖

theorem row_frequency_zero (Z t : ℕ) (H : Torus → ℝ) (x : Torus) :
    ‖rowFrequency Z t H x 0‖ = (Z:ℝ)*‖hCoeff H 0‖ := by
  simp [rowFrequency,wave,sum_const,interval_card,nsmul_eq_mul]

theorem frequency_sum (M Z t : ℕ) (H : Torus → ℝ) (x : Torus) {u : ℕ} (hu : u < 2*M) :
    ‖∑ v ∈ range (2*M), rowFrequency Z t H x ((u:ℤ)-v)‖ ≤
      (Z:ℝ)*‖hCoeff H 0‖ + rowTerms M Z t H x := by
  apply (norm_sum_le _ _).trans
  have hf := sum_diff_bound hu (fun k => ‖rowFrequency Z t H x k‖) fun _ => norm_nonneg _
  rw [row_frequency_zero] at hf
  refine hf.trans_eq (congrArg (fun r : ℝ => (Z:ℝ)*‖hCoeff H 0‖ + r)
    (sum_congr rfl fun l _ => ?_))
  rw [rowFrequency,rowFrequency,norm_mul,norm_mul,interval_mode_pos,interval_mode_neg,
    coeffPair,Nat.cast_mul,neg_mul]
  ring

end K3
end

/-! The Fourier expansion of each kernel row and the divisor count
behind (6.10). The zero Fourier coefficient is separated exactly. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace K3

theorem fejer_integrate {K : ℕ} (hK : 0 < K) (t : ℕ)
    {H : Torus → ℝ} (hH : Continuous H) (z : Torus) :
    (K:ℂ) * ((∫ y, fejer K (z - t • y) * H y ∂haar : ℝ):ℂ) =
      ∑ u ∈ range K, ∑ v ∈ range K, wave ((u:ℤ)-v) z *
        hCoeff H (((u:ℤ)-v)*t) := by
  let g := fun (u v : ℕ) y => wave ((u:ℤ)-v) z *
    (wave (-(((u:ℤ)-v)*t)) y * (H y:ℂ))
  have hg (u v) : Integrable (g u v) haar :=
    circle_int (continuous_const.mul ((continuous_wave _).mul
      (Complex.continuous_ofReal.comp hH)))
  have he (y : Torus) : (K:ℂ)*((fejer K (z-t • y)*H y:ℝ):ℂ) =
      ∑ u ∈ range K, ∑ v ∈ range K, g u v y := by
    rw [Complex.ofReal_mul,← mul_assoc,← Complex.ofReal_natCast,
      ← Complex.ofReal_mul,fejer_scale hK,← fejer_expand,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun v _ => ?_
    have hw : wave (-(((u:ℤ)-v)*t)) y = conj (wave (((u:ℤ)-v)*t) y) := fourier_neg
    rw [wave_sub_arg,wave_index,mul_assoc]
    unfold g
    rw [hw]
  rw [← integral_complex_ofReal,← integral_const_mul]
  simp_rw [he]
  rw [integral_finsetSum (range K) (f:=fun u y => ∑ v ∈ range K, g u v y)
    (fun u _ => integrable_finsetSum _ (fun v _ => hg u v))]
  refine sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ (fun v _ => hg u v)]
  exact sum_congr rfl fun v _ => integral_const_mul _ _

theorem row_expand {M Z : ℕ} (hM : 0 < M)
    {H : Torus → ℝ} (hH : Continuous H) (x : Torus) :
    ((2*M:ℕ):ℂ) * (rowMass M Z H x:ℂ) =
      ∑ t ∈ interval Z, ∑ u ∈ range (2*M), ∑ v ∈ range (2*M),
        rowFrequency Z t H x ((u:ℤ)-v) := by
  let f := fun s t : ℕ => fun y : Torus => fejer (2*M) (s • x - t • y) * H y
  have hf (s t) : Integrable (f s t) haar :=
    circle_int (((fejer_cont _).comp (continuous_const.sub (continuous_nsmul t))).mul hH)
  have he : rowMass M Z H x =
      ∑ t ∈ interval Z, ∑ s ∈ interval Z, ∫ y, f s t y ∂haar := by
    rw [rowMass]
    have hg (y : Torus) : kernel M Z x y * H y =
        ∑ t ∈ interval Z, ∑ s ∈ interval Z, f s t y := by
      simp only [kernel,sum_mul,f]
      exact sum_comm
    simp_rw [hg]
    rw [integral_finsetSum _ (f:=fun t y => ∑ s ∈ interval Z, f s t y)
      (fun t _ => integrable_finsetSum _ (fun s _ => hf s t))]
    exact sum_congr rfl fun t _ => integral_finsetSum _ (fun s _ => hf s t)
  rw [he,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Complex.ofReal_sum,mul_sum]
  unfold f
  simp_rw [fejer_integrate (show 0 < 2*M by positivity) t hH]
  simp_rw [sum_comm (s:=interval Z) (t:=range (2*M))]
  simp only [rowFrequency,sum_mul]

theorem row_bound {M Z : ℕ} (hM : 0 < M) {H : Torus → ℝ}
    (hH : Continuous H) (x : Torus) :
    rowMass M Z H x ≤ (Z:ℝ)^2*‖hCoeff H 0‖ +
      ∑ t ∈ interval Z, rowTerms M Z t H x := by
  have hp : (0:ℝ) < (↑(2*M:ℕ):ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    _ ≤ ‖((2*M:ℕ):ℂ)* (rowMass M Z H x:ℂ)‖ := by
      rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) hp.le
    _ ≤ ∑ t ∈ interval Z, ∑ _u ∈ range (2*M),
          ((Z:ℝ)*‖hCoeff H 0‖ + rowTerms M Z t H x) := by
      rw [row_expand hM hH]
      exact (norm_sum_le _ _).trans (sum_le_sum fun t _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun u hu => frequency_sum _ _ _ _ _ (mem_range.mp hu)))
    _ = _ := by
      simp only [sum_const,card_range,nsmul_eq_mul, ← mul_sum,sum_add_distrib,interval_card]
      ring

theorem rowTerms_nonneg (M Z t : ℕ) (H : Torus → ℝ) (x : Torus) :
    0 ≤ rowTerms M Z t H x :=
  sum_nonneg fun _ _ => mul_nonneg (coeffPair_nonneg _ _) (norm_nonneg _)

theorem rowTerms_cont (M Z t : ℕ) (H : Torus → ℝ) :
    Continuous (rowTerms M Z t H) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (block_cont _ _).norm

end K3
end

/-! Absorption of constants, logarithms and divisor functions into
arbitrarily small positive powers. -/
noncomputable section
open Filter Finset
open scoped Topology
namespace K3

abbrev power (N : ℕ) (t : ℝ) : ℝ := (N:ℝ)^t

theorem power_nonneg (N : ℕ) (e : ℝ) : 0 ≤ power N e :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem power_pos {N : ℕ} (hN : 0 < N) (e : ℝ) : 0 < power N e :=
  Real.rpow_pos_of_pos (by positivity) _

theorem power_mono {N : ℕ} (hN : 0 < N) {a b : ℝ} (h : a ≤ b) :
    power N a ≤ power N b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N from hN)) h

theorem power_top {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N => power N a) atTop atTop :=
  (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop

theorem const_power (C : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, C ≤ power N e :=
  (power_top he).eventually (eventually_ge_atTop C)

theorem absorb_log (k : ℕ) (C : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, C * (logn N)^k ≤ power N e := by
  have hl : Tendsto (fun N => (logn N)^k / power N e) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop k he).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [Function.comp_def,Real.rpow_natCast] using h
  have hc : Tendsto (fun N => C * ((logn N)^k / power N e)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hl.const_mul C
  filter_upwards [hc.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with N hn hp
  exact (div_le_one (power_pos hp e)).mp (by rw [mul_div_assoc];exact le_of_lt hn)

theorem subpower {a : ℝ} (ha : a < 1) :
    Sublinear fun N => power N a := by
  intro ε hε
  unfold EventuallyEven
  filter_upwards [const_power (1/ε) (sub_pos.mpr ha), eventually_gt_atTop 0] with N hn hp _
  rw [div_le_iff₀ hε] at hn
  have he := mul_le_mul_of_nonneg_left hn (power_nonneg N a)
  rw [mul_one,← mul_assoc] at he
  unfold power at he
  rw [← Real.rpow_add (by positivity),add_sub_cancel,Real.rpow_one,mul_comm] at he
  exact he

theorem Sublinear.of_power {f : ℕ → ℝ} {a : ℝ} (ha : a < 1)
    (h : ∀ᶠ N : ℕ in atTop, f N ≤ power N a) : Sublinear f :=
  (subpower ha).mono (h.mono fun _ hn _ => hn)

theorem power_mul {N : ℕ} (hN : 0 < N) (a b : ℝ) :
    power N a * power N b = power N (a+b) :=
  (Real.rpow_add (by positivity : (0:ℝ)<N) _ _).symm

theorem power_pow {N : ℕ} (hN : 0 < N) (a : ℝ) (k : ℕ) :
    power N a ^ k = power N (a*k) := by
  rw [power,power,Real.rpow_mul (by positivity),Real.rpow_natCast]

theorem logScale4_le : ∀ᶠ N : ℕ in atTop, logScale4 N ≤ 4 * logn N := by
  filter_upwards [logn_top.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0] with N hl hp
  unfold logScale4
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  norm_num
  unfold logn at *
  linarith only [hl,Real.log_two_lt_d9]

theorem tau_uniform {e : ℝ} (he : 0 < e) (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ N → (n.divisors.card:ℝ)^m ≤ power N e := by
  have hp := half_pos he
  obtain ⟨C,hC,h⟩ := LinnikK3Outside.MinorDivisorBounds.divisor_card_pow_le_rpow hm hp
  filter_upwards [const_power C hp,eventually_gt_atTop 0] with N hc hn
  intro n h1 h2
  refine (h n h1).trans ?_
  have hu : power n (e/2) ≤ power N (e/2) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2) hp.le
  exact (mul_le_mul hc hu (power_nonneg _ _) (power_nonneg _ _)).trans_eq (by
    rw [power_mul hn,add_halves])

theorem totient_uniform {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ N → (n:ℝ)/n.totient ≤ power N e := by
  filter_upwards [absorb_log 1 3 he,logn_top.eventually (eventually_ge_atTop 1)] with N hc hn
  intro n h1 h2
  have hu : Real.log n ≤ logn N :=
    Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hp : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hv : Real.log n / Real.log 2 ≤ 2 * logn N := by
    rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
    nlinarith only [hn,hu,mul_le_mul_of_nonneg_left hp (show 0 ≤ logn N by linarith)]
  rw [pow_one] at hc
  exact (LinnikK3Outside.SteppedVariance.totient_ratio_le n h1).trans
    (by linarith only [hn,hv,hc])

end K3
end

/-! Pointwise control of the arithmetic progression model, (4.10).
The argument works for every positive d ≤ N, including d=1. -/
noncomputable section
open Finset Filter
open scoped ComplexConjugate
namespace K3

theorem mu_le (d : ℕ) : |mu d| ≤ 1 := by
  unfold mu
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)

theorem mu_sum (n : ℕ) : (∑ d ∈ n.divisors, mu d) = if n=1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n)
    ArithmeticFunction.moebius_mul_coe_zeta
  change (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
    (1 : ArithmeticFunction ℤ) n at h
  rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply] at h
  unfold mu
  rw [← Int.cast_sum,h]
  split <;> simp

theorem coprime_mu {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (∑ l ∈ d.divisors, if l ∣ n then mu l else 0) =
      if n.Coprime d then 1 else 0 := by
  have he : d.divisors.filter (fun l => l ∣ n) = (Nat.gcd n d).divisors := by
    ext l
    have hg := Nat.gcd_pos_of_pos_right n hd
    simp only [mem_filter,Nat.mem_divisors,hg.ne',hd.ne',Nat.dvd_gcd_iff,and_true,
      ne_eq,not_false_eq_true]
    exact and_comm
  rw [← sum_filter,he,mu_sum]

theorem multiples_sum (N d : ℕ) (hd : 0 < d) (x : Torus) :
    (∑ n ∈ Icc 1 N, if d ∣ n then wave n x else 0) = block d (N/d) x := by
  rw [← sum_filter,block]
  symm
  refine sum_bij (fun j _ => j*d) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hl hd,
      (Nat.le_div_iff_mul_le hd).mp hu⟩,dvd_mul_left _ _⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_right hd h
  · intro n hn
    obtain ⟨ht,hdn⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp ht
    refine ⟨n/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hdn) hd, Nat.div_le_div_right hu⟩,
      Nat.div_mul_cancel hdn⟩
  · intro j _
    simp only [Nat.cast_mul]

theorem uniform_expansion (N d : ℕ) (hd : 0 < d) (x : Torus) :
    uniformSum N d x = (((d:ℝ)/d.totient:ℝ):ℂ) *
      ∑ l ∈ d.divisors, (mu l:ℂ) * block l (N/l) x := by
  have h1 (n : ℕ) :
      LinnikK3Outside.SteppedVariance.model d n =
      ((d:ℝ)/d.totient) * ∑ l ∈ d.divisors, if l ∣ n then mu l else 0 := by
    rw [coprime_mu hd,LinnikK3Outside.SteppedVariance.model]
    split <;> simp
  unfold uniformSum
  simp only [h1,Complex.ofReal_mul,Complex.ofReal_sum,mul_assoc,sum_mul,← mul_sum]
  rw [sum_comm (s:=Icc 1 N)]
  refine congrArg (fun z : ℂ => (((d:ℝ)/d.totient:ℝ):ℂ)*z) ?_
  apply sum_congr rfl
  intro l hl
  rw [← multiples_sum _ _ (Nat.pos_of_mem_divisors hl),mul_sum]
  refine sum_congr rfl fun n _ => ?_
  split <;> simp

theorem uniform_finite (N d : ℕ) (hd : 0 < d) (x : Torus) :
    ‖uniformSum N d x‖ ≤ ((d:ℝ)/d.totient) *
      ((d.divisors.card:ℝ) * (2*((N:ℝ)/arcB N x))) := by
  rw [uniform_expansion _ _ hd,norm_mul, Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum (fun l hl => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mu_le _)).trans
    (block_price (Nat.pos_of_mem_divisors hl) (Nat.mul_div_le _ _) _)

def UniformEstimate (e : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N → ∀ x : Torus,
    ‖uniformSum N d x‖ ≤ envelope N e x

theorem uniform_estimate {e : ℝ} (he : 0 < e) : UniformEstimate e := by
  have hp : 0 < e/3 := by positivity
  unfold UniformEstimate
  filter_upwards [totient_uniform hp,tau_uniform hp 1 le_rfl,const_power 2 hp,
    eventually_gt_atTop 0] with N hφ ht h2 hn
  intro d hd hdn x
  have hh := ht d hd hdn
  rw [pow_one] at hh
  have hb := B_pos N x
  have hw := power_nonneg N (e/3)
  have hc := mul_le_mul (hφ d hd hdn) (mul_le_mul hh h2 (by norm_num) hw)
    (by positivity) hw
  refine (uniform_finite _ _ hd x).trans ?_
  calc
    _ = (((d:ℝ)/d.totient)*((d.divisors.card:ℝ)*2))*((N:ℝ)/arcB N x) := by ring
    _ ≤ (power N (e/3)*(power N (e/3)*power N (e/3)))*((N:ℝ)/arcB N x) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [power_mul hn (e/3) (e/3),power_mul hn,show e/3+(e/3+e/3)=e by ring]
      rw [envelope,Real.rpow_add (by positivity),Real.rpow_one]
      unfold power
      ring

end K3
end

/-! The integrated geometric sum in the proof of (6.10).
The factor q in the estimate accounts for two different translates.
No test function containing the artificial weight W occurs here. -/
noncomputable section
open Filter Finset MeasureTheory
namespace K3

def windowMass (d Z : ℕ) (v : Torus) (f : Torus → ℂ) : ℝ :=
  ∫ x, ‖f x‖^2 * ‖block d Z (x+v)‖ ∂haar

def stepPart (N d H : ℕ) (x : Torus) : ℝ :=
  ‖S N x - uniformSum N d x‖^2 * ‖block d H x‖^2

def stepPiece (N d k : ℕ) (v : Torus) (x : Torus) : ℝ :=
  stepPart N d (2^k) (x+v) / ((2^k:ℕ):ℝ)

def StepConstant (C : ℝ) : Prop :=
  ∀ N d H : ℕ, 0 < d → 0 < H → d*H ≤ N →
    (∫ x, stepPart N d H x ∂haar) ≤ C * N * H * logScale4 N ^5

theorem stepPiece_cont (N d k : ℕ) (v : Torus) : Continuous (stepPiece N d k v) :=
  (((((continuous_S N).sub (continuous_uniformSum N d)).norm.pow 2).mul
    ((block_cont d (2^k)).norm.pow 2)).comp (continuous_id.add continuous_const)).div_const _

theorem window_int (d Z : ℕ) (v : Torus) {f : Torus → ℂ} (hf : OnCircle f) :
    Integrable (fun x => ‖f x‖^2 * ‖block d Z (x+v)‖) haar := by
  refine (int_sq hf).mul_bdd (c:=(Z:ℝ))
    (continuous_move v (block_cont d Z)).norm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (norm_nonneg _)];exact block_bound _ _ _

theorem piece_bound {C : ℝ} (hc : StepConstant C) (N d k : ℕ) (v : Torus)
    (hd : 0 < d) (h : d*2^k ≤ N) :
    (∫ x, stepPiece N d k v x ∂haar) ≤ C * N * logScale4 N ^5 := by
  have hp : (0:ℝ) < (↑(2^k:ℕ):ℝ) := by positivity
  unfold stepPiece
  rw [integral_div, integral_add_right_eq_self,div_le_iff₀ hp]
  exact (hc _ _ _ hd (by positivity) h).trans_eq (by ring)

theorem window_majorant {q : ℕ} [NeZero q] (N i d Z : ℕ) (e : ℝ)
    (v v' : ZMod q) (hz : q ≤ Z)
    (hu : ∀ y, ‖uniformSum N (d*q) y‖ ≤ envelope N e y) (x : Torus) :
    ‖picked N i e (shift v') x‖^2 * ‖block d Z (x+shift v)‖ ≤
      132*(q:ℝ)*∑ k ∈ range (Nat.log 2 (Z/q)+1), stepPiece N (d*q) k (shift v') x := by
  have h1 := trim_dominate N (d*q) i e (shift v') (hu (x+shift v'))
  have h2 := block_kernel_shift d Z hz x v v'
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2
    (norm_nonneg _) (sq_nonneg _)).trans_eq
  simp only [stepPiece,stepPart,mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem window_finite {q : ℕ} [NeZero q] {C : ℝ} (hc : StepConstant C)
    (N i d Z : ℕ) (e : ℝ) (v v' : ZMod q) (hd : 0 < d) (hz : q ≤ Z) (h : d*Z ≤ N)
    (hu : ∀ y, ‖uniformSum N (d*q) y‖ ≤ envelope N e y) :
    windowMass d Z (shift v) (picked N i e (shift v')) ≤
      132*(q:ℝ)*((Nat.log 2 (Z/q):ℝ)+1)*(C*N*logScale4 N^5) := by
  let s := range (Nat.log 2 (Z/q)+1)
  let g := fun k => stepPiece N (d*q) k (shift v')
  have hg (k) (_ : k ∈ s) : Integrable (g k) haar := circle_int (stepPiece_cont _ _ _ _)
  have hb (k) (hk : k ∈ s) : d*q*2^k ≤ N := by
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    have hm : 2^k ≤ Z/q := (Nat.pow_le_pow_right (by decide : 0<2) hk').trans
      (Nat.pow_log_le_self _ (Nat.div_pos hz (NeZero.pos _)).ne')
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left q hm).trans (Nat.mul_div_le _ _))).trans h
  calc
    _ ≤ ∫ x, 132*(q:ℝ)*(∑ k ∈ s, g k x) ∂haar :=
      integral_mono (window_int _ _ _ (picked_L2 _ _ _ _))
        ((integrable_finsetSum s hg).const_mul _)
        (window_majorant N i d Z e v v' hz hu)
    _ = 132*(q:ℝ)*(∑ k ∈ s, ∫ x, g k x ∂haar) := by
      rw [integral_const_mul,integral_finsetSum s hg]
    _ ≤ 132*(q:ℝ)*(∑ _k ∈ s, C * N * logScale4 N^5) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun k hk =>
        piece_bound hc _ _ _ _ (Nat.mul_pos hd (NeZero.pos _)) (hb k hk)) (by positivity)
    _ = _ := by simp only [s,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one];ring

def energyConstant (q : ℕ) [NeZero q] : ℝ :=
  (q:ℝ) * ∑ j : ZMod q, ‖wFourier q j‖^2

theorem energyConstant_nonneg (q : ℕ) [NeZero q] : 0 ≤ energyConstant q :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem trimmed_majorant {q : ℕ} [NeZero q] (N i : ℕ) (e : ℝ) (x : Torus) :
    ‖trimmed N q i e x‖^2 ≤
      (q:ℝ)*∑ j : ZMod q, ‖wFourier q j‖^2 * ‖picked N i e (shift j) x‖^2 := by
  apply (sum_sq_norm univ _).trans
  rw [card_univ,ZMod.card]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
  rw [norm_mul,mul_pow,zTimes,norm_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
     (mul_le_of_le_one_left (norm_nonneg _) (norm_z_le _ _ _)) 2) (sq_nonneg _)

theorem trimmed_window {q : ℕ} [NeZero q] {C : ℝ} (hc : StepConstant C)
    (N i d Z : ℕ) (e : ℝ) (v : ZMod q) (hd : 0 < d) (hz : q ≤ Z) (h : d*Z ≤ N)
    (hu : ∀ y, ‖uniformSum N (d*q) y‖ ≤ envelope N e y) :
    windowMass d Z (shift v) (trimmed N q i e) ≤
      energyConstant q * (132*(q:ℝ)*((Nat.log 2 (Z/q):ℝ)+1)*(C*N*logScale4 N^5)) := by
  let g := fun (j : ZMod q) x => ‖wFourier q j‖^2 *
    (‖picked N i e (shift j) x‖^2 * ‖block d Z (x+shift v)‖)
  have hg (j : ZMod q) (_ : j ∈ (univ : Finset (ZMod q))) : Integrable (g j) haar :=
    (window_int d Z (shift v) (picked_L2 _ _ _ _)).const_mul _
  calc
    _ ≤ ∫ x, (q:ℝ)*(∑ j, g j x) ∂haar := by
      apply integral_mono (window_int _ _ _ (trimmed_L2 _ _ _ _))
        ((integrable_finsetSum _ hg).const_mul _)
      intro x
      apply (mul_le_mul_of_nonneg_right (trimmed_majorant N i e x) (norm_nonneg _)).trans_eq
      rw [mul_assoc,sum_mul]
      exact congrArg (fun v : ℝ => q*v) (sum_congr rfl fun _ _ => mul_assoc _ _ _)
    _ = (q:ℝ) * ∑ j : ZMod q, ‖wFourier q j‖^2 * windowMass d Z (shift v)
        (picked N i e (shift j)) := by
      rw [integral_const_mul,integral_finsetSum univ hg]
      simp only [g,integral_const_mul,windowMass]
    _ ≤ _ := by
      rw [energyConstant,mul_assoc,sum_mul]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ =>
        mul_le_mul_of_nonneg_left (window_finite hc _ _ _ _ _ _ _ hd hz h hu) (sq_nonneg _))
        (Nat.cast_nonneg _)

end K3
end

/-! The cost of each geometric sum, uniformly for all admissible
frequencies and pairs of translates. -/
noncomputable section
open Filter
namespace K3

def WindowEstimate (q i : ℕ) [NeZero q] (e : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᶠ N : ℕ in atTop,
    ∀ v : ZMod q, ∀ d Z : ℕ, 0 < d → q ≤ Z → d*Z ≤ N →
      windowMass d Z (shift v) (trimmed N q i e) ≤ power N (1+a)

theorem natlog_bound {N m : ℕ} (h : m ≤ N) (hp : 0 < m) (hl : 1 ≤ logn N) :
    (Nat.log 2 m:ℝ)+1 ≤ 3*logn N := by
  have hx := Real.natLog_le_logb m 2
  rw [Real.logb,Nat.cast_ofNat] at hx
  have ht : Real.log m ≤ logn N :=
    Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast h)
  have hc : Real.log m / Real.log 2 ≤ 2*logn N := by
    rw [div_le_iff₀ (by linarith only [Real.log_two_gt_d9] : 0 < Real.log 2)]
    have hu : 1/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    nlinarith only [ht,mul_le_mul_of_nonneg_left hu (show 0 ≤ logn N by linarith)]
  linarith only [hl,hx,hc]

theorem logScale4_pos {N : ℕ} (hn : 0 < N) : 0 < logScale4 N := by
  have hu : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hn)
  have hv : (1:ℝ) ≤ 2*(N:ℝ)^2 := by nlinarith
  exact add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg hv)

theorem window_estimate_of_step (hs : StepBound) (q i : ℕ) [NeZero q]
    {e : ℝ} (he : 0 < e) : WindowEstimate q i e := by
  obtain ⟨C,hC,hv⟩ := hs
  have hc : StepConstant C := hv
  let A := energyConstant q * (132*q:ℝ) * 3 * C * 4^5
  intro a ha
  filter_upwards [uniform_estimate he, absorb_log 6 A ha, logScale4_le,
    logn_top.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0]
    with N hu hh hl hlog hn
  intro v d Z hd hz h
  have hg : d*q ≤ N := (Nat.mul_le_mul_left _ hz).trans h
  have hm : Z/q ≤ N := (Nat.div_le_self _ _).trans
    ((Nat.le_mul_of_pos_left Z hd).trans h)
  have h1 := natlog_bound hm (Nat.div_pos hz (NeZero.pos _)) hlog
  have h2 := pow_le_pow_left₀ (logScale4_pos hn).le hl 5
  have h3 := energyConstant_nonneg q
  have hp : 0 < logn N := zero_lt_one.trans_le hlog
  have hu' := hu (d*q) (Nat.mul_pos hd (NeZero.pos _)) hg
  refine (trimmed_window hc N i d Z e v hd hz h hu').trans ?_
  calc
    _ ≤ energyConstant q * (132*(q:ℝ)*(3*logn N)*(C*N*(4*logn N)^5)) := by
      have := logScale4_pos hn
      gcongr
    _ = (N:ℝ)*(A*(logn N)^6) := by unfold A;ring
    _ ≤ (N:ℝ)*power N a := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
    _ = power N (1+a) := by rw [← power_mul hn];simp [power]

end K3
end

/-! Uniform averaging of the nonzero frequencies in a kernel row. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped ComplexConjugate
namespace K3

theorem interval_pos {Z t : ℕ} (ht : t ∈ interval Z) : 0 < t := by
  rcases mem_Ico.mp ht with ⟨h1,h2⟩
  omega

theorem divisor_reindex {N : ℕ} (K Z : ℕ) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (h0 : ∀ n, N < n → a n = 0) :
    (∑ t ∈ interval Z, ∑ l ∈ Icc 1 K, a (l*t)) ≤
    ∑ n ∈ Icc 1 N, (n.divisors.card:ℝ) * a n := by
  have hu (t : ℕ) (ht : t ∈ interval Z) :
      ∑ l ∈ Icc 1 K, a (l*t) ≤ ∑ n ∈ Icc 1 N, if t ∣ n then a n else 0 := by
    have hp := interval_pos ht
    let s := (Icc 1 K).filter fun l => l*t ≤ N
    have he : ∑ l ∈ s, a (l*t) = ∑ l ∈ Icc 1 K, a (l*t) := by
      refine sum_subset (filter_subset _ _) (fun i hi hj => ?_)
      exact h0 _ (lt_of_not_ge fun h => hj (mem_filter.mpr ⟨hi,h⟩))
    have hi : Function.Injective fun l : ℕ => l*t := fun _ _ h => Nat.eq_of_mul_eq_mul_right hp h
    have hs : s.image (fun l => l*t) ⊆ (Icc 1 N).filter (fun n => t ∣ n) := by
      intro n hn
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hn
      obtain ⟨h1,h2⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp h1).1 hp,h2⟩,dvd_mul_left _ _⟩
    rw [← he,← sum_filter]
    have hb := sum_le_sum_of_subset_of_nonneg (f:=a) hs (fun _ _ _ => ha _)
    rwa [sum_image hi.injOn] at hb
  apply (sum_le_sum hu).trans
  rw [sum_comm]
  apply sum_le_sum
  intro n hn
  have hs : (interval Z).filter (fun t => t ∣ n) ⊆ n.divisors := by
    intro t ht
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp ht).2,ne_of_gt (mem_Icc.mp hn).1⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (ha _)

theorem coeff_sum {H : Torus → ℝ} {N : ℕ} (hb : BandLimited H N) (K Z : ℕ)
    {A : ℝ} (hA : 0 ≤ A) (ht : ∀ n ∈ Icc 1 N, (n.divisors.card:ℝ) ≤ A) :
    (∑ t ∈ interval Z, ∑ l ∈ Icc 1 K, coeffPair H (l*t)) ≤ A * coeffMass H N := by
  apply (divisor_reindex K Z (coeffPair H) (coeffPair_nonneg H)
    (fun _ h => coeffPair_zero hb h)).trans
  apply le_trans (b:=A * ∑ n ∈ Icc 1 N, coeffPair H n)
  · rw [mul_sum]
    exact sum_le_sum fun _ hn => mul_le_mul_of_nonneg_right (ht _ hn) (coeffPair_nonneg _ _)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hA

theorem row_integrable (M Z t : ℕ) (H : Torus → ℝ) (v : Torus)
    {f : Torus → ℂ} (hf : OnCircle f) :
    Integrable (fun x => ‖f x‖^2 * rowTerms M Z t H (x+v)) haar := by
  have he : Continuous fun x => rowTerms M Z t H (x+v) :=
    (rowTerms_cont _ _ _ _).comp (continuous_id.add continuous_const)
  obtain ⟨C,h⟩ := isCompact_univ.exists_bound_of_continuousOn he.continuousOn
  exact (int_sq hf).mul_bdd (c:=C) he.aestronglyMeasurable
    (Eventually.of_forall fun x => h x (Set.mem_univ x))

theorem term_integral (M Z t : ℕ) (H : Torus → ℝ) (v : Torus)
    {f : Torus → ℂ} (hf : OnCircle f) :
    (∫ x, ‖f x‖^2 * rowTerms M Z t H (x+v) ∂haar) =
    ∑ l ∈ Icc 1 (2*M), coeffPair H (l*t) * windowMass l Z v f := by
  have he (x) : ‖f x‖^2 * rowTerms M Z t H (x+v) =
      ∑ l ∈ Icc 1 (2*M), coeffPair H (l*t)*(‖f x‖^2 * ‖block l Z (x+v)‖) := by
    rw [rowTerms,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [integral_finsetSum (Icc 1 (2*M))
    (f:=fun l x => coeffPair H (l*t)*(‖f x‖^2 * ‖block l Z (x+v)‖))
    (fun l _ => (window_int _ _ _ hf).const_mul _)]
  simp only [integral_const_mul,windowMass]

theorem term_integral_bound {M Z t N : ℕ} (ht : t ∈ interval Z)
    {H : Torus → ℝ} (hb : BandLimited H N) (v : Torus)
    {f : Torus → ℂ} (hf : OnCircle f) {A : ℝ}
    (hw : ∀ d : ℕ, 0 < d → d*Z ≤ N → windowMass d Z v f ≤ A) :
    (∫ x, ‖f x‖^2 * rowTerms M Z t H (x+v) ∂haar) ≤
      (∑ l ∈ Icc 1 (2*M), coeffPair H (l*t))*A := by
  rw [term_integral _ _ _ _ _ hf,sum_mul]
  apply sum_le_sum
  intro l hl
  by_cases hu : l*t ≤ N
  · exact mul_le_mul_of_nonneg_left (hw l (mem_Icc.mp hl).1
      ((Nat.mul_le_mul_left l (mem_Ico.mp ht).1).trans hu)) (coeffPair_nonneg _ _)
  · rw [coeffPair_zero hb (lt_of_not_ge hu),zero_mul,zero_mul]

theorem row_integral_bound {M Z N : ℕ} {H : Torus → ℝ}
    (hM : 0 < M) (hH : Continuous H) (hb : BandLimited H N)
    (v : Torus) {f : Torus → ℂ} (hf : OnCircle f)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : ∀ n ∈ Icc 1 N, (n.divisors.card:ℝ) ≤ B)
    (hw : ∀ d : ℕ, 0 < d → d*Z ≤ N → windowMass d Z v f ≤ A) :
    (∫ x, ‖f x‖^2 * rowMass M Z H (x+v) ∂haar) ≤
      whole f * ((Z:ℝ)^2 * ‖hCoeff H 0‖) + B * coeffMass H N * A := by
  let J := fun t x => ‖f x‖^2 * rowTerms M Z t H (x+v)
  let c := (Z:ℝ)^2 * ‖hCoeff H 0‖
  have hJ (t : ℕ) (_ : t ∈ interval Z) : Integrable (J t) haar :=
    row_integrable _ _ _ _ _ hf
  have h1 : Integrable (fun x => ‖f x‖^2 * rowMass M Z H (x+v)) haar := by
    have hi := weighted_integrable M Z (move_L2 (-v) hf) hH
    have hi' := (measurePreserving_add_right haar v).integrable_comp_of_integrable hi
    simpa only [Function.comp_def,move,add_neg_cancel_right] using hi'
  have h2 := (int_sq hf).mul_const c
  calc
    _ ≤ ∫ x, (‖f x‖^2*c + ∑ t ∈ interval Z, J t x) ∂haar := by
      apply integral_mono h1 (h2.add (integrable_finsetSum _ hJ))
      intro x
      dsimp only [Pi.add_apply,J]
      rw [← mul_sum,← mul_add]
      exact mul_le_mul_of_nonneg_left (row_bound hM hH _) (sq_nonneg _)
    _ = whole f*c + ∑ t ∈ interval Z, ∫ x, J t x ∂haar := by
      rw [integral_add h2 (integrable_finsetSum _ hJ),integral_finsetSum _ hJ,
        integral_mul_const]
      rfl
    _ ≤ _ := by
      apply add_le_add le_rfl
      refine le_trans (b:=(∑ t ∈ interval Z, ∑ l ∈ Icc 1 (2*M), coeffPair H (l*t))*A)
        ?_ (mul_le_mul_of_nonneg_right (coeff_sum hb (2*M) Z hB ht) hA)
      rw [sum_mul]
      exact sum_le_sum fun t h => term_integral_bound h hb v hf hw

end K3
end

/-! Parameters of Propositions 3 and 4. The scale σ is used only in the
proof to absorb fixed constants and logarithmic losses. γκ = 100σ. -/
noncomputable section
open Filter MeasureTheory
namespace K3

def gamma : ℝ := 1/10000000
def kSmall : ℝ := 1/1000000
def sigmaScale : ℝ := 1/1000000000000000

theorem gamma_pos : 0 < gamma := by norm_num [gamma]
theorem kSmall_pos : 0 < kSmall := by norm_num [kSmall]
theorem sigma_pos : 0 < sigmaScale := by norm_num [sigmaScale]
theorem parameter_ratio : gamma*kSmall = 100*sigmaScale := by
  norm_num [gamma,kSmall,sigmaScale]

def BlockRange (N i Z : ℕ) : Prop :=
  power N gamma ≤ Z ∧ (Z:ℝ) ≤ power N (meshT i + kSmall)

def LayerMeasure (i : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    haar.real (layerSet N i) ≤ C * power N (-meshT i - kSmall)

structure Covers (N i : ℕ) (H : Torus → ℝ) : Prop where
  cont : Continuous H
  nonneg : ∀ x, 0 ≤ H x
  major : ∀ x ∈ layerSet N i, 1 ≤ H x
  degree : BandLimited H N

def SpectralCover (i : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ Z : ℕ, BlockRange N i Z →
    ∃ H : Torus → ℝ, Covers N i H ∧
      (Z:ℝ) * ‖hCoeff H 0‖ ≤ C * power Z (-kSmall) ∧
      coeffMass H N ≤ C * power Z (1-kSmall)

def saving (N : ℕ) := power N (-99*sigmaScale)

theorem Z_gain {N i Z : ℕ} (hn : 0 < N) (hz : BlockRange N i Z)
    {C : ℝ} (hc : C ≤ power N sigmaScale) :
    C * power Z (-kSmall) ≤ saving N := by
  have hu : power Z (-kSmall) ≤ power N (gamma*(-kSmall)) := by
    rw [show power N (gamma*(-kSmall)) = (power N gamma)^(-kSmall) from
      Real.rpow_mul (Nat.cast_nonneg _) _ _]
    exact Real.rpow_le_rpow_of_nonpos (power_pos hn _) hz.1 (neg_nonpos.mpr kSmall_pos.le)
  have h := mul_le_mul hc hu (power_nonneg _ _) (power_nonneg _ _)
  rw [power_mul hn,mul_neg,parameter_ratio,
    show sigmaScale + -(100*sigmaScale) = -99*sigmaScale by ring] at h
  exact h

theorem spectral_bound {i : ℕ} (h : SpectralCover i) :
    ∀ᶠ N : ℕ in atTop, ∀ Z : ℕ, BlockRange N i Z →
    ∃ H : Torus → ℝ, Covers N i H ∧
      (Z:ℝ) * ‖hCoeff H 0‖ ≤ saving N ∧
      coeffMass H N ≤ (Z:ℝ) * saving N := by
  obtain ⟨C,_,hs⟩ := h
  filter_upwards [const_power C sigma_pos,hs,eventually_gt_atTop 0] with N hc hN hn
  intro Z hz
  have hp := (power_pos hn gamma).trans_le hz.1
  obtain ⟨H,hH,h1,h2⟩ := hN Z hz
  have hu := Z_gain hn hz hc
  refine ⟨H,hH,h1.trans hu,h2.trans ?_⟩
  rw [power,sub_eq_add_neg,Real.rpow_add hp,Real.rpow_one,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu hp.le

theorem full_small {a : ℕ → ℝ} (h : LinearBound a) {ε : ℝ} (he : 0 < ε) :
    EventuallyEven fun N => a N ≤ power N (1+ε) := by
  obtain ⟨C,_,hC⟩ := h
  unfold EventuallyEven at *
  filter_upwards [hC,const_power C he,eventually_gt_atTop 0] with N hN hc hn hev
  rw [← power_mul hn,show power N 1 = (N:ℝ) from Real.rpow_one _,mul_comm]
  exact (hN hev).trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))

theorem power_one (N : ℕ) : power N 1 = (N:ℝ) := Real.rpow_one _

theorem scaled_gain {N M Z : ℕ} (hn : 0 < N) (hm : M*Z ≤ N)
    (hc : (4:ℝ) ≤ power N sigmaScale) :
    2*(M:ℝ)*power N sigmaScale^2*power N sigmaScale^2 *
      (power N (1+sigmaScale) * ((Z:ℝ)*saving N) +
        power N sigmaScale * ((Z:ℝ)*saving N) * power N (1+sigmaScale)) ≤
      power N (1-46*sigmaScale) ^ 2 := by
  have h1 : 1 ≤ power N sigmaScale :=
    (show (1:ℝ) ≤ 4 by norm_num).trans hc
  have h2 : (M:ℝ)*Z ≤ N := by exact_mod_cast hm
  have h3 : 0 ≤ saving N := power_nonneg _ _
  have h4 := power_nonneg N (1+sigmaScale)
  let A := power N sigmaScale
  have hA : 0 ≤ A := power_nonneg _ _
  have hle := le_mul_of_one_le_left
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) Z) h3) h4) h1
  have he : power N (1+sigmaScale)*((Z:ℝ)*saving N) +
      A*((Z:ℝ)*saving N)*power N (1+sigmaScale) ≤
      2*A*((Z:ℝ)*saving N)*power N (1+sigmaScale) := by
    unfold A;linarith only [hle]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  calc
    _ = 4*((M:ℝ)*Z)*A^5*saving N*power N (1+sigmaScale) := by unfold A;ring
    _ ≤ A*(N:ℝ)*A^5*saving N*power N (1+sigmaScale) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul hc h2 (by positivity) hA) (by positivity))
          h3) h4
    _ = _ := by
      unfold A saving
      rw [← power_one N, power_pow hn sigmaScale 5, power_mul hn,power_mul hn,power_mul hn,
        power_mul hn,power_pow hn]
      congr 1
      push_cast
      ring

end K3
end
