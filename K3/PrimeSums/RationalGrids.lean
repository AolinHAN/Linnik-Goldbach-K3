import K3.PrimeSums.RationalArcs

/-! # The tubes around rational frequencies -/

/-! A finite Riesz product for the estimate (4.9). On averaging over
a rational grid all nonconstant terms disappear. No independence of
successive powers of two is asserted. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace K3

def gridPoint {q : ℕ} [NeZero q] (u : ℕ) (x : Torus) (j : ZMod q) :=
  (2^u:ℕ) • (x+shift j)

theorem int_wave_shift {q : ℕ} [NeZero q] (j : ZMod q) (n : ℤ) :
    wave n (shift j) = ZMod.stdAddChar ((n:ZMod q)*j) := by
  change wave n (ZMod.toAddCircle j) =
    (AddCircle.toCircle (ZMod.toAddCircle ((n:ZMod q)*j)) : ℂ)
  rw [wave,fourier_apply,← map_zsmul,zsmul_eq_mul]

theorem grid_zero {q d : ℕ} [NeZero q] (h : d ∣ q) (ho : Odd d) (u : ℕ)
    (x : Torus) {k : ℤ} (hk : k ≠ 0) (hl : k.natAbs < d) :
    (∑ j : ZMod q, wave k (gridPoint u x j)) = 0 := by
  let t := k * ((2^u:ℕ):ℤ)
  have ht : (t:ZMod q) ≠ 0 := by
    intro hz
    have hq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hd := h.trans (Int.natCast_dvd.mp hq)
    unfold t at hd
    rw [Int.natAbs_mul,Int.natAbs_natCast] at hd
    have h1 := (ho.coprime_two_left.symm.pow_right u).dvd_of_dvd_mul_right hd
    exact hl.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hk) h1)
  have he : (∑ j : ZMod q, ZMod.stdAddChar ((t:ZMod q)*j)) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q ht)
  simp only [gridPoint,wave_index,wave_add_arg,int_wave_shift,← mul_sum]
  change wave t x * (∑ j : ZMod q, ZMod.stdAddChar ((t:ZMod q)*j)) = 0
  rw [he,mul_zero]

def lac (j : ℕ) (x : Torus) := wave ((2^j:ℕ):ℤ) x
def riesz (c : ℂ) (m : ℕ) (x : Torus) : ℝ :=
  ∏ j ∈ range m, (1+0.01*(c*lac j x).re)
def discreteCoeff (q : ℕ) [NeZero q] (c : ℂ) (u : ℕ) (x : Torus) (m : ℕ) (k : ℤ) : ℂ :=
  ∑ j : ZMod q, wave k (gridPoint u x j) * (riesz c m (gridPoint u x j):ℂ)

theorem riesz_step (c : ℂ) (m : ℕ) (k : ℤ) (x : Torus) :
    wave k x * (riesz c (m+1) x:ℂ) = wave k x * (riesz c m x:ℂ) +
    (0.01/2:ℂ) * (c * (wave (k+↑(2^m:ℕ)) x * (riesz c m x:ℂ)) +
       conj c * (wave (k-↑(2^m:ℕ)) x * (riesz c m x:ℂ))) := by
  rw [riesz,prod_range_succ,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.re_eq_add_conj,map_mul,lac,sub_eq_add_neg]
  have hp : wave (k+↑(2^m:ℕ)) x = wave k x * wave ((2^m:ℕ):ℤ) x := fourier_add
  have hn : wave (k+ -↑(2^m:ℕ)) x = wave k x * conj (wave ((2^m:ℕ):ℤ) x) := by
    rw [wave,fourier_add,fourier_neg]
  rw [hp,hn]
  unfold riesz
  norm_num
  ring

theorem discrete_step (q : ℕ) [NeZero q] (c : ℂ) (u : ℕ) (x : Torus) (m : ℕ) (k : ℤ) :
    discreteCoeff q c u x (m+1) k = discreteCoeff q c u x m k +
      (0.01/2:ℂ) * (c * discreteCoeff q c u x m (k+↑(2^m:ℕ)) +
        conj c * discreteCoeff q c u x m (k-↑(2^m:ℕ))) := by
  simp only [discreteCoeff,riesz_step,sum_add_distrib,← mul_sum]

theorem discrete_zero {q d : ℕ} [NeZero q] (h : d ∣ q) (ho : Odd d)
    (c : ℂ) (u : ℕ) (x : Torus) (m : ℕ) (k : ℤ)
    (h1 : 2^m ≤ k.natAbs) (h2 : k.natAbs + 2^m ≤ d) :
    discreteCoeff q c u x m k = 0 := by
  induction m generalizing k with
  | zero =>
    rw [pow_zero] at h1 h2
    have hk : k ≠ 0 := by omega
    simpa only [discreteCoeff,riesz,range_zero,prod_empty,Complex.ofReal_one,mul_one] using
      grid_zero h ho u x hk (by omega)
  | succ m ih =>
    rw [pow_succ] at h1 h2
    have he (a : ℤ) : a.natAbs = if 0 ≤ a then a.toNat else (-a).toNat := by split <;> omega
    have hp : 2^m ≤ (k+↑(2^m:ℕ)).natAbs ∧ (k+↑(2^m:ℕ)).natAbs + 2^m ≤ d := by
      rw [he k] at h1 h2
      rw [he]
      split_ifs at * <;> omega
    have hn : 2^m ≤ (k-↑(2^m:ℕ)).natAbs ∧ (k-↑(2^m:ℕ)).natAbs + 2^m ≤ d := by
      rw [he k] at h1 h2
      rw [he]
      split_ifs at * <;> omega
    rw [discrete_step,ih k (by omega) (by omega),ih _ hp.1 hp.2,ih _ hn.1 hn.2]
    ring

theorem discrete_mass {q d : ℕ} [NeZero q] (h : d ∣ q) (ho : Odd d)
    (c : ℂ) (u : ℕ) (x : Torus) (m : ℕ) (h2 : 2^m ≤ d) :
    discreteCoeff q c u x m 0 = (q:ℂ) := by
  induction m with
  | zero => simp [discreteCoeff,riesz,wave,ZMod.card]
  | succ m ih =>
    rw [pow_succ] at h2
    rw [discrete_step,ih (by omega),zero_add,zero_sub]
    have hp := discrete_zero h ho c u x m (↑(2^m:ℕ)) (by rw [Int.natAbs_natCast])
      (by rw [Int.natAbs_natCast];omega)
    have hn := discrete_zero h ho c u x m (-↑(2^m:ℕ))
      (by rw [Int.natAbs_neg,Int.natAbs_natCast])
      (by rw [Int.natAbs_neg,Int.natAbs_natCast];omega)
    rw [hp,hn];ring

theorem riesz_average {q d : ℕ} [NeZero q] (h : d ∣ q) (ho : Odd d)
    (c : ℂ) (u : ℕ) (x : Torus) (m : ℕ) (h2 : 2^m ≤ d) :
    ∑ j : ZMod q, riesz c m (gridPoint u x j) = (q:ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_natCast]
  simpa only [discreteCoeff,show ∀ z : Torus, wave 0 z = 1 from fun _ => fourier_zero,
    one_mul] using discrete_mass h ho c u x m h2

end K3
end

/-! Four directions suffice for the auxiliary grid estimate (4.9).
These directions are used only in §4 and are independent of the
128 directions in the polynomial construction of §5. -/
noncomputable section
open Finset
namespace K3

def lacSum (m : ℕ) (x : Torus) := ∑ j ∈ range m, lac j x

def signs (j : Fin 4) : ℂ := ![1, -1, Complex.I, -Complex.I] j

theorem signs_norm (j : Fin 4) : ‖signs j‖ = 1 := by
  fin_cases j <;> simp [signs]

theorem sign_large {z : ℂ} {r : ℝ} (h : 2*r < ‖z‖) :
    ∃ i : Fin 4, r < (signs i * z).re := by
  have h1 := h.trans_le (Complex.norm_le_abs_re_add_abs_im z)
  by_contra! he
  have hb : |z.re| ≤ r := by
    rw [abs_le]
    constructor
    · have hv := he 1
      simp [signs] at hv
      linarith only [hv]
    · simpa [signs] using he 0
  have hc : |z.im| ≤ r := by
    rw [abs_le]
    constructor
    · have hv := he 2
      simp [signs] at hv
      linarith only [hv]
    · simpa [signs] using he 3
  linarith only [h1,hb,hc]

theorem lac_norm (k : ℕ) (x : Torus) : ‖lac k x‖ = 1 := wave_norm _ _

theorem lacSum_le (m : ℕ) (x : Torus) : ‖lacSum m x‖ ≤ m :=
  (norm_sum_le _ _).trans_eq (by simp [lac_norm])

theorem log_riesz {t : ℝ} (h : |t| ≤ 1) :
    0.01*t - 0.0002 ≤ Real.log (1+0.01*t) := by
  have ht := abs_le.mp h
  have hp : 0 < 1+0.01*t := by linarith only [ht.1]
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have he : (1+0.01*t)⁻¹ ≤ 1+0.0002-0.01*t := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith only [ht.1,mul_nonneg (sub_nonneg.mpr ht.2) (by linarith only [ht.1] : 0 ≤ 1+t)]
  linarith only [he,hl]

theorem riesz_lower {c : ℂ} (hc : ‖c‖ = 1) (m : ℕ) (x : Torus) :
    Real.exp (0.01*(c * lacSum m x).re - 0.0002*m) ≤ riesz c m x := by
  let a := fun k => (c * lac k x).re
  have ha (k : ℕ) : |a k| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,hc,lac_norm,one_mul])
  have he : 0.01*(c * lacSum m x).re - 0.0002*m =
      ∑ k ∈ range m, (0.01*a k-0.0002) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,← mul_sum,
      lacSum,mul_sum,Complex.re_sum,mul_comm (0.0002:ℝ)]
  rw [he,Real.exp_sum,riesz]
  refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) ?_
  intro k _
  have hu := Real.exp_le_exp.mpr (log_riesz (ha k))
  rw [Real.exp_log (by linarith only [(abs_le.mp (ha k)).1] : 0 < 1+0.01*a k)] at hu
  exact hu

theorem riesz_pos {c : ℂ} (hc : ‖c‖ = 1) (m : ℕ) (x : Torus) :
    0 < riesz c m x := (Real.exp_pos _).trans_le (riesz_lower hc m x)

def fourTest (m : ℕ) (x : Torus) := ∑ i : Fin 4, riesz (signs i) m x

theorem fourTest_nonneg (m : ℕ) (x : Torus) : 0 ≤ fourTest m x :=
  sum_nonneg fun i _ => (riesz_pos (signs_norm i) _ _).le

theorem fourTest_large {m : ℕ} {x : Torus} (h : 0.2*m < ‖lacSum m x‖) :
    Real.exp (0.0008*m) ≤ fourTest m x := by
  obtain ⟨i,hi⟩ := sign_large (show 2*(0.1*m) < ‖lacSum m x‖ by linarith only [h])
  have he := riesz_lower (signs_norm i) m x
  apply le_trans _ (single_le_sum (f:=fun j : Fin 4 => riesz (signs j) m x)
    (fun j _ => (riesz_pos (signs_norm j) _ _).le) (mem_univ i))
  exact (Real.exp_le_exp.mpr (by linarith only [hi])).trans he

theorem fourTest_average {q d : ℕ} [NeZero q] (h : d ∣ q) (ho : Odd d)
    (u : ℕ) (x : Torus) (m : ℕ) (h2 : 2^m ≤ d) :
    ∑ j : ZMod q, fourTest m (gridPoint u x j) = 4*(q:ℝ) := by
  unfold fourTest
  rw [sum_comm]
  simp only [riesz_average h ho _ _ _ _ h2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat]

end K3
end

/-! A long block occurs whenever the full normalized lacunary sum
has modulus greater than 0.24. The final short block is harmless. -/
noncomputable section
open Finset Filter
namespace K3

def gridLength (N : ℕ) := length N / 512

def atBlock (m u : ℕ) (x : Torus) := lacSum m ((2^u:ℕ) • x)

theorem lac_shift (u j : ℕ) (x : Torus) : lac j ((2^u:ℕ) • x) = lac (u+j) x := by
  rw [lac,lac,wave_index,← Nat.cast_mul,← pow_add,add_comm j]

theorem atBlock_eq (m u : ℕ) (x : Torus) :
    atBlock m u x = ∑ j ∈ range m, lac (u+j) x := by
  simp only [atBlock,lacSum,lac_shift]

theorem atBlock_split (m n u : ℕ) (x : Torus) :
    atBlock (m+n) u x = atBlock m u x + atBlock n (u+m) x := by
  simp only [atBlock_eq,sum_range_add,add_assoc]

theorem atBlock_repeat (m r : ℕ) (x : Torus) :
    atBlock (r*m) 1 x = ∑ j ∈ range r, atBlock m (1+j*m) x := by
  induction r with
  | zero => simp [atBlock_eq]
  | succ r ih =>
    rw [Nat.succ_mul,atBlock_split,ih,sum_range_succ]

theorem atBlock_z (N L : ℕ) (x : Torus) :
    z N L x = atBlock L 1 x / L := by
  rw [z_sum,atBlock_eq,show Icc 1 L = Ico 1 (L+1) by ext i;simp,
    sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  rfl

theorem block_detect {N L : ℕ} (hl : 12800 ≤ L) {x : Torus}
    (hz : 0.24 < ‖z N L x‖) :
    ∃ j ∈ range 512, 0.2*((L/512:ℕ):ℝ) < ‖atBlock (L/512) (1+j*(L/512)) x‖ := by
  let m := L/512
  let r := L%512
  have hp : (0:ℝ) < L := by have : 0 < L := by omega
                            positivity
  rw [atBlock_z,norm_div,Complex.norm_natCast,lt_div_iff₀ hp] at hz
  have he : atBlock L 1 x = (∑ j ∈ range 512, atBlock m (1+j*m) x) +
      atBlock r (1+512*m) x := by
    conv_lhs => rw [show L = 512*m+r by unfold m r;omega]
    rw [atBlock_split,atBlock_repeat]
  by_contra! h
  have hs : ‖∑ j ∈ range 512, atBlock m (1+j*m) x‖ ≤ 512*(0.2*m) := by
    have hb := (norm_sum_le _ _).trans (sum_le_sum h)
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at hb
    exact hb
  have hr : ‖atBlock r (1+512*m) x‖ ≤ r := lacSum_le _ _
  have hn : 512*(m:ℝ) ≤ L := by exact_mod_cast (show 512*m ≤ L by unfold m;omega)
  have hu : (r:ℝ) < 512 := by exact_mod_cast Nat.mod_lt L (by decide : 0<512)
  have hv : (12800:ℝ) ≤ L := by exact_mod_cast hl
  rw [he] at hz
  have h1 := (norm_add_le _ _).trans (add_le_add hs hr)
  linarith only [hz,h1,hn,hu,hv]

theorem grid_length_lower :
    ∀ᶠ N : ℕ in atTop, 12800 ≤ length N ∧ logn N ≤ 1024 * (gridLength N:ℝ) := by
  filter_upwards [length_gt_logn,length_top.eventually (eventually_ge_atTop 12800)]
    with N h1 h2
  have hl : 12800 ≤ length N := by exact_mod_cast h2
  exact ⟨hl,h1.le.trans (by exact_mod_cast (show length N ≤ 1024*gridLength N by
    unfold gridLength;omega))⟩

theorem grid_length_upper :
    ∀ᶠ N : ℕ in atTop, ((2^gridLength N:ℕ):ℝ) ≤ power N 0.002 := by
  filter_upwards [three_small,eventually_gt_atTop 0] with N hN hn
  have hu : ((2:ℕ)^gridLength N)^512 ≤ N := by
    rw [← pow_mul]
    have h := Nat.pow_le_pow_right (by decide : 0<2) (Nat.div_mul_le_self (length N) 512)
    unfold gridLength;omega
  have hm : (((2^gridLength N:ℕ):ℝ))^512 ≤ N := by exact_mod_cast hu
  have hh := Real.rpow_le_rpow (by positivity) hm (by norm_num : (0:ℝ) ≤ 1/512)
  rw [← Real.rpow_natCast_mul (by positivity), show ((512:ℕ):ℝ)*(1/512) = 1 by norm_num,
    Real.rpow_one] at hh
  exact hh.trans (power_mono hn (by norm_num))

def gridTest (N : ℕ) (x : Torus) :=
  ∑ j ∈ range 512,
    fourTest (gridLength N) ((2^(1+j*gridLength N):ℕ) • x)

theorem gridTest_nonneg (N : ℕ) (x : Torus) : 0 ≤ gridTest N x :=
  sum_nonneg fun _ _ => fourTest_nonneg _ _

theorem gridTest_large {N : ℕ} (hn : 0 < N) (hl : 12800 ≤ length N)
    (hg : logn N ≤ 1024*(gridLength N:ℝ)) {x : Torus}
    (hz : 0.24 < ‖z N (length N) x‖) :
    power N 0.0000005 ≤ gridTest N x := by
  obtain ⟨j,hj,h⟩ := block_detect hl hz
  unfold gridTest
  refine le_trans ?_ (single_le_sum (f:=fun j =>
    fourTest (gridLength N) ((2^(1+j*gridLength N):ℕ) • x))
    (fun _ _ => fourTest_nonneg _ _) hj)
  have he := fourTest_large (m:=gridLength N) (x:=((2^(1+j*gridLength N):ℕ) • x)) h
  refine le_trans ?_ he
  rw [power,Real.rpow_def_of_pos (by positivity),Real.exp_le_exp]
  unfold logn at hg
  linarith only [hg,Nat.cast_nonneg (α:=ℝ) (gridLength N)]

theorem gridTest_sum {q d : ℕ} [NeZero q] (h : d ∣ q) (ho : Odd d)
    (x : Torus) {N : ℕ} (h2 : 2^gridLength N ≤ d) :
    ∑ j : ZMod q, gridTest N (x+shift j) = 2048*(q:ℝ) := by
  unfold gridTest
  rw [sum_comm]
  have he (k : ℕ) :
      ∑ j : ZMod q, fourTest (gridLength N) ((2^(1+k*gridLength N):ℕ) • (x+shift j)) =
      4*(q:ℝ) := fourTest_average h ho _ x _ h2
  simp only [he,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end K3
end

/-! Uniform grid cancellation gives a power saving for the measure of
a strip intersected with a large-value set. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace K3

def goodGrid (N q : ℕ) : Prop := ∃ d, d ∣ q ∧ Odd d ∧ 2^gridLength N ≤ d

def gridSaving : ℝ := 0.0000005

theorem grid_saving_pos : 0 < gridSaving := by norm_num [gridSaving]

theorem grid_count {N q : ℕ} [NeZero q] (hn : 0 < N) (hl : 12800 ≤ length N)
    (hg : logn N ≤ 1024*(gridLength N:ℝ)) (h : goodGrid N q) (i : ℕ) (x : Torus) :
    (∑ j : ZMod q, (layerSet N i).indicator (fun _ => (1:ℝ)) (x+shift j)) ≤
      2048*(q:ℝ) * power N (-gridSaving) := by
  obtain ⟨d,hd,ho,h2⟩ := h
  rw [power,Real.rpow_neg (Nat.cast_nonneg _),← div_eq_mul_inv,le_div_iff₀ (power_pos hn _),
      sum_mul,← gridTest_sum hd ho x h2]
  refine sum_le_sum fun j _ => ?_
  by_cases he : x+shift j ∈ layerSet N i
  · rw [Set.indicator_of_mem he,one_mul]
    exact gridTest_large hn hl hg (layer_z he)
  · rw [Set.indicator_of_notMem he,zero_mul]
    exact gridTest_nonneg _ _

theorem shift_count_point {q : ℕ} [NeZero q] (V : Set Torus) (w C : ℝ) (x : Torus)
    (h : (∑ j : ZMod q, V.indicator (fun _ => (1:ℝ)) (x+shift j)) ≤ C) :
    (∑ j : ZMod q, (V ∩ strip q w).indicator (fun _ => (1:ℝ)) (x+shift j)) ≤
      (strip q w).indicator (fun _ => C) x := by
  by_cases he : x ∈ strip q w
  · rw [Set.indicator_of_mem he]
    refine le_trans ?_ h
    apply sum_le_sum
    intro j _
    by_cases hu : x+shift j ∈ V
    · have hv : x+shift j ∈ V ∩ strip q w := ⟨hu,(strip_rotate j x w).mpr he⟩
      rw [Set.indicator_of_mem hv,Set.indicator_of_mem hu]
    · have hv : x+shift j ∉ V ∩ strip q w := fun h => hu h.1
      rw [Set.indicator_of_notMem hv,Set.indicator_of_notMem hu]
  · rw [Set.indicator_of_notMem he]
    apply le_of_eq
    refine sum_eq_zero fun j _ => ?_
    have hv : x+shift j ∉ V ∩ strip q w := fun h => he ((strip_rotate j x w).mp h.2)
    exact Set.indicator_of_notMem hv _

theorem sum_rotations {q : ℕ} [NeZero q] {A B : Torus → ℝ} (hA : Integrable A haar)
    (hB : Integrable B haar) (hx : ∀ x, (∑ j : ZMod q, A (x+shift j)) ≤ B x) :
    (q:ℝ)*(∫ x, A x ∂haar) ≤ (∫ x, B x ∂haar) := by
  have hi (j : ZMod q) (_ : j ∈ univ) : Integrable (fun x => A (x+shift j)) haar :=
    (measurePreserving_add_right haar (shift j)).integrable_comp_of_integrable hA
  have hu := integral_mono (integrable_finsetSum univ hi) hB hx
  rw [integral_finsetSum _ hi] at hu
  simpa only [integral_add_right_eq_self,sum_const,card_univ,ZMod.card,nsmul_eq_mul] using hu

theorem strip_from_count {q : ℕ} [NeZero q] {V : Set Torus} (hV : MeasurableSet V)
    (w C : ℝ) (h : ∀ x, (∑ j : ZMod q, V.indicator (fun _ => (1:ℝ)) (x+shift j)) ≤ C) :
    (q:ℝ)*haar.real (V ∩ strip q w) ≤ haar.real (strip q w)*C := by
  have hA := (integrable_const (μ:=haar) (1:ℝ)).indicator (hV.inter (strip_meas q w))
  have hB := (integrable_const (μ:=haar) C).indicator (strip_meas q w)
  have hu := sum_rotations (q:=q) hA hB (fun x => shift_count_point V w C x (h x))
  rw [integral_indicator (hV.inter (strip_meas q w)),
    integral_indicator (strip_meas q w),setIntegral_const,setIntegral_const,smul_eq_mul,
    smul_eq_mul,mul_one] at hu
  exact hu

theorem grid_strip {N q : ℕ} [NeZero q] (hn : 0 < N) (hl : 12800 ≤ length N)
    (hg : logn N ≤ 1024*(gridLength N:ℝ)) (h : goodGrid N q) (i : ℕ) (w : ℝ) :
    haar.real (layerSet N i ∩ strip q w) ≤
      2048*power N (-gridSaving) * haar.real (strip q w) := by
  have hu := strip_from_count (q:=q) (layerSet_meas N i) w _ (grid_count hn hl hg h i)
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast NeZero.pos q : (0:ℝ)<q)).mp
  exact hu.trans_eq (by ring)

def badGrids (N : ℕ) :=
  ((range (depth N)) ×ˢ (range (2^gridLength N))).image
    fun p : ℕ × ℕ => 2^p.1 * p.2

theorem bad_mem {N q : ℕ} (h : ¬goodGrid N q) (hp : 0 < q) (hq : q ≤ N+1) :
    q ∈ badGrids N := by
  obtain ⟨k,d,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd hp.ne'
  have hd : d ∣ q := by rw [he];exact dvd_mul_left _ _
  have hl : d < 2^gridLength N := lt_of_not_ge fun hu => h ⟨d,hd,ho,hu⟩
  have hv : 0 < d := Nat.pos_of_dvd_of_pos hd hp
  have hk : 2^k ≤ N+1 := (Nat.le_mul_of_pos_right _ hv).trans (he ▸ hq)
  exact mem_image.mpr ⟨(k,d),mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hk)),
     mem_range.mpr hl⟩,he.symm⟩

theorem bad_card :
    ∀ᶠ N : ℕ in atTop, ((badGrids N).card:ℝ) ≤ power N 0.005 := by
  filter_upwards [grid_length_upper,absorb_log 1 6 (by norm_num : (0:ℝ)<0.003),
    logn_top.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with N hu hl hv hn
  rw [pow_one] at hl
  unfold badGrids
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [card_product,card_range,card_range,Nat.cast_mul]
  exact (mul_le_mul ((depth_bound hn hv).trans hl) hu (Nat.cast_nonneg _) (power_nonneg _ _)).trans_eq
    (by rw [power_mul hn];norm_num)

end K3
end

/-! Measuring a rational-approximation shell inside a large-value set.
All denominators are at most N+1, by taking the minimizer of B. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace K3

def denominators (N Y : ℕ) := Icc 1 (min Y (N+1))

def shell (N i Y : ℕ) := layerSet N i ∩
  {x | (Y:ℝ) ≤ 2*arcB N x ∧ arcB N x ≤ (Y:ℝ)}

theorem shell_meas (N i Y : ℕ) : MeasurableSet (shell N i Y) :=
  (layerSet_meas N i).inter ((measurableSet_le measurable_const
    (measurable_const.mul (continuous_B N).measurable)).inter
    (measurableSet_le (continuous_B N).measurable measurable_const))

theorem shell_cover {N i Y : ℕ} (hn : 0 < N) :
    shell N i Y ⊆ ⋃ d ∈ denominators N Y, layerSet N i ∩ strip d ((Y:ℝ)/N) := by
  intro x hx
  obtain ⟨hl,_,hu⟩ := hx
  obtain ⟨d,hd,he⟩ := exists_mem_eq_inf' (candidates N) (fun d => price N d x)
  have h : price N d x ≤ (Y:ℝ) := he ▸ hu
  rw [price] at h
  have h1 : (d:ℝ) ≤ Y := (le_add_of_nonneg_right (by positivity)).trans h
  have hk : d ∈ denominators N Y := mem_Icc.mpr
    ⟨(mem_Icc.mp hd).1,le_min (Nat.cast_le.mp h1) (mem_Icc.mp hd).2⟩
  refine Set.mem_iUnion.mpr ⟨d,Set.mem_iUnion.mpr ⟨hk,hl,?_⟩⟩
  change ‖d • x‖ ≤ (Y:ℝ)/N
  rw [le_div_iff₀ (by positivity : (0:ℝ)<N)]
  linarith only [h,Nat.cast_nonneg (α:=ℝ) d]

theorem den_card (N Y : ℕ) : (denominators N Y).card ≤ Y := by
  rw [denominators,Nat.card_Icc,Nat.add_sub_cancel]
  exact min_le_left _ _

theorem short_card {N Y : ℕ} (h : ((badGrids N).card:ℝ) ≤ power N 0.005)
    (hn : 0 < N) (hy : power N 0.01 ≤ (Y:ℝ)) :
    (((denominators N Y).filter fun d => ¬goodGrid N d).card:ℝ) ≤
      (Y:ℝ) * power N (-gridSaving) := by
  have h1 : (denominators N Y).filter (fun d => ¬goodGrid N d) ⊆ badGrids N := by
    intro d hd
    obtain ⟨ht,hu⟩ := mem_filter.mp hd
    obtain ⟨hp,hb⟩ := mem_Icc.mp ht
    exact bad_mem hu hp (le_min_iff.mp hb).2
  refine ((Nat.cast_le.mpr (card_le_card h1)).trans h).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hy (power_nonneg _ _))
  rw [power_mul hn]
  exact power_mono hn (by norm_num [gridSaving])

theorem shell_mass (i : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ Y : ℕ, power N 0.01 ≤ (Y:ℝ) →
      haar.real (shell N i Y) ≤ 4098*(Y:ℝ)^2/N * power N (-gridSaving) := by
  filter_upwards [grid_length_lower,bad_card,eventually_gt_atTop 0] with N hN hc hn
  intro Y hy
  let w := (Y:ℝ)/N
  have hw : 0 ≤ w := by unfold w;positivity
  let A := fun d => haar.real (layerSet N i ∩ strip d w)
  let C := power N (-gridSaving)
  have hp := power_nonneg N (-gridSaving)
  let s := denominators N Y
  have h1 (d) (hd : d ∈ s.filter (goodGrid N)) : A d ≤ 2048*C * (2*w) := by
    obtain ⟨ht,hg⟩ := mem_filter.mp hd
    have hd' : 0 < d := (mem_Icc.mp ht).1
    let _ : NeZero d := ⟨hd'.ne'⟩
    exact (grid_strip hn hN.1 hN.2 hg i w).trans
      (mul_le_mul_of_nonneg_left (strip_mass hd' hw) (mul_nonneg (by norm_num) hp))
  have h2 (d) (hd : d ∈ s.filter fun d => ¬goodGrid N d) : A d ≤ 2*w := by
    have hd' : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    exact (measureReal_mono (s₁:=layerSet N i ∩ strip d w) Set.inter_subset_right (measure_ne_top haar _)).trans
      (strip_mass hd' hw)
  have h3 : ((s.filter (goodGrid N)).card:ℝ) ≤ Y :=
    Nat.cast_le.mpr ((card_filter_le _ _).trans (den_card _ _))
  refine (measureReal_mono (shell_cover hn) (measure_ne_top _ _)).trans ?_
  apply (measureReal_biUnion_finset_le _ _).trans
  change ∑ d ∈ s, A d ≤ _
  rw [← sum_filter_add_sum_filter_not s (goodGrid N) A]
  refine (add_le_add (sum_le_sum h1) (sum_le_sum h2)).trans ?_
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right h3 (by unfold C;positivity))
    (mul_le_mul_of_nonneg_right (short_card hc hn hy) (by positivity))).trans_eq ?_
  unfold C w
  ring

end K3
end

/-! Integral estimate (4.8). The constants are intentionally loose.
The exponent e = 10⁻⁷ is kept throughout the proof of (6.4). -/
noncomputable section
open MeasureTheory Filter Finset
namespace K3

def scaleY (k : ℕ) := 2^(k+1)
def shellIndices (N : ℕ) :=
  (range (depth N)).filter fun k => power N 0.01 ≤ (scaleY k:ℝ)

theorem B_cap (N : ℕ) (x : Torus) : arcB N x ≤ (↑(N+1:ℕ):ℝ) := by
  have h1 := B_le N 1 Nat.one_pos x
  have hx : ‖x‖ ≤ (1:ℝ)/2 :=
    by simpa only [abs_one] using (AddCircle.norm_le_half_period (x:=x) 1 one_ne_zero)
  rw [Nat.cast_add,Nat.cast_one]
  rw [Nat.cast_one,one_smul] at h1
  linarith only [h1,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg N),Nat.cast_nonneg (α:=ℝ) N]

theorem shell_exists {N i : ℕ} {x : Torus} (hx : x ∈ largeArc N i) :
    ∃ k ∈ shellIndices N, x ∈ shell N i (scaleY k) := by
  let n := ⌊arcB N x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by rw [Nat.cast_one];exact B_lower _ _)
  have hN : n ≤ N+1 := Nat.floor_le_of_le (B_cap N x)
  let k := Nat.log 2 n
  have hk : k < depth N := Nat.lt_succ_of_le (Nat.log_mono_right hN)
  have h1 : arcB N x ≤ (scaleY k:ℝ) := by
    have he : n+1 ≤ scaleY k := Nat.lt_pow_succ_log_self (by decide : 1<2) n
    exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast he)
  have h2 : (scaleY k:ℝ) ≤ 2*arcB N x := by
    have hu : (↑(2^k:ℕ):ℝ) ≤ arcB N x := (Nat.cast_le.mpr
      (Nat.pow_log_le_self _ (show n ≠ 0 from by omega))).trans (Nat.floor_le (B_pos N x).le)
    rw [scaleY,pow_succ',Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)
  have h3 : power N 0.01 ≤ arcB N x := by
    have h : ¬arcB N x ≤ (N:ℝ)^((1:ℝ)/100) := hx.2
    rw [show (1:ℝ)/100 = 0.01 by norm_num] at h
    exact (lt_of_not_ge h).le
  exact ⟨k,mem_filter.mpr ⟨mem_range.mpr hk,h3.trans h1⟩,hx.1,h2,h1⟩

theorem envelope_shell {q : ℕ} [NeZero q] (j : ZMod q) (e : ℝ)
    {N Y i : ℕ} (hy : 0 < Y) {x : Torus} (hx : x ∈ shell N i Y) :
    envelope N e (x+shift j) ≤ 2*q*power N (1+e)/Y := by
  have h1 := (B_shift N j x).1
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [div_le_iff₀ hq] at h1
  have h2 : (Y:ℝ) ≤ 2*q*arcB N (x+shift j) := by linarith only [h1,hx.2.1]
  rw [envelope,div_le_div_iff₀ (B_pos N _) (by positivity)]
  exact (mul_le_mul_of_nonneg_left h2 (power_nonneg _ _)).trans_eq (by unfold power;ring)

theorem envelope_shell_cost {q : ℕ} [NeZero q] (j : ZMod q) (e : ℝ)
    {N Y i : ℕ} (hn : 0 < N) (hy : 0 < Y)
    (hs : haar.real (shell N i Y) ≤ 4098*(Y:ℝ)^2/N * power N (-gridSaving)) :
    (∫ x in shell N i Y, envelope N e (x+shift j)^2 ∂haar) ≤
       16392*(q:ℝ)^2 * power N (1+2*e-gridSaving) := by
  have hc : Continuous fun x : Torus => envelope N e (x+shift j)^2 :=
    ((continuous_envelope N e).comp (continuous_id.add continuous_const)).pow 2
  calc
    _ ≤ ∫ _x in shell N i Y, (2*q*power N (1+e)/Y)^2 ∂haar :=
      setIntegral_mono_on (circle_int hc).integrableOn (integrable_const _)
        (shell_meas _ _ _) (fun _ hx => pow_le_pow_left₀ (envelope_nonneg _ _ _)
          (envelope_shell j e hy hx) _)
    _ ≤ _ := by
      rw [setIntegral_const,smul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq ?_
      have ht : power N (1+2*e-gridSaving) =
          power N (-gridSaving)*(power N (1+e))^2 / (N:ℝ) := by
        rw [power_pow hn,power_mul hn]
        have h0 : (N:ℝ) = power N 1 := (power_one N).symm
        apply (eq_div_iff (by positivity : (N:ℝ) ≠ 0)).mpr
        rw [h0,power_mul hn]
        congr 1
        push_cast
        ring
      rw [ht]
      field_simp
      ring

theorem shell_integral {N i : ℕ} {f : Torus → ℝ} (hc : Continuous f)
    (hp : ∀ x, 0 ≤ f x) :
    (∫ x in largeArc N i, f x ∂haar) ≤
    ∑ k ∈ shellIndices N, ∫ x in shell N i (scaleY k), f x ∂haar := by
  let s := shellIndices N
  let g := fun k => (shell N i (scaleY k)).indicator f
  have hf := circle_int hc
  have hg (k) (_ : k ∈ s) : Integrable (g k) haar := hf.indicator (shell_meas _ _ _)
  have he (k) : (∫ x in shell N i (scaleY k), f x ∂haar) = ∫ x, g k x ∂haar :=
    (integral_indicator (shell_meas _ _ _)).symm
  simp_rw [he]
  rw [← integral_indicator (large_meas _ _), ← integral_finsetSum _ hg]
  refine integral_mono (hf.indicator (large_meas _ _)) (integrable_finsetSum _ hg) ?_
  intro x
  have hu (k) (_ : k ∈ s) : 0 ≤ g k x := by
    by_cases h : x ∈ shell N i (scaleY k) <;> simp [g,h,hp]
  by_cases hx : x ∈ largeArc N i
  · obtain ⟨k,hk,hx'⟩ := shell_exists hx
    rw [Set.indicator_of_mem hx]
    exact (show f x = g k x from (Set.indicator_of_mem hx' _).symm).le.trans
      (single_le_sum hu hk)
  · rw [Set.indicator_of_notMem hx];exact sum_nonneg hu

def trimExponent : ℝ := 0.0000001

theorem trimExponent_pos : 0 < trimExponent := by norm_num [trimExponent]

/-- Lemma 6 with its power saving. A rational translate is represented
on the circle by a numerator j modulo its denominator q. -/
theorem tube_rate (q i : ℕ) [NeZero q] (j : ZMod q) :
    ∀ᶠ N : ℕ in atTop,
      (∫ x in largeArc N i, (envelope N trimExponent (x+shift j))^2 ∂haar)
        ≤ power N (1-2*trimExponent) := by
  filter_upwards [shell_mass i,absorb_log 1 (6*(16392*(q:ℝ)^2)) trimExponent_pos,
    logn_top.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with N hm he hl hn
  let f := fun x : Torus => envelope N trimExponent (x+shift j)^2
  have hc : Continuous f :=
    ((continuous_envelope N trimExponent).comp (continuous_id.add continuous_const)).pow 2
  apply (shell_integral (i:=i) hc (fun _ => sq_nonneg _)).trans
  let v := 1+2*trimExponent-gridSaving
  calc
    _ ≤ ∑ _k ∈ shellIndices N, 16392*(q:ℝ)^2 * power N v :=
      sum_le_sum fun k hk => envelope_shell_cost j trimExponent hn
        (by unfold scaleY;positivity) (hm _ (mem_filter.mp hk).2)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      have hs : (shellIndices N).card ≤ depth N := (card_filter_le _ _).trans_eq (card_range _)
      have hu : ((shellIndices N).card:ℝ)*(16392*(q:ℝ)^2) ≤ power N trimExponent := by
        rw [pow_one] at he
        apply le_trans _ he
        exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hs).trans (depth_bound hn hl))
          (by positivity : 0 ≤ 16392*(q:ℝ)^2)).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_right hu (power_nonneg _ _)).trans_eq
        (by rw [power_mul hn];norm_num [v,trimExponent,gridSaving])

theorem tube (q i : ℕ) [NeZero q] : Tube q i trimExponent :=
  fun j => Sublinear.of_power (by norm_num [trimExponent]) (tube_rate q i j)

end K3
end

/-! Partial summation at a rational center. -/
noncomputable section
open Finset Filter ArithmeticFunction
namespace K3

theorem chord_upper (x : Torus) : ‖wave 1 x - 1‖ ≤ 8 * ‖x‖ := by
  obtain ⟨t,rfl,ht,_⟩ := short_rep x
  rw [← ht,wave_one_real,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_two]
  have hv := Real.abs_sin_le_abs (x:=2*Real.pi*t/2)
  rw [show |2*Real.pi*t/2| = Real.pi * |t| by
    rw [show 2*Real.pi*t/2 = Real.pi*t by ring,abs_mul,abs_of_pos Real.pi_pos]] at hv
  linarith only [hv,mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg t)]

theorem wave_incr (n : ℕ) (x : Torus) :
    ‖wave ((n+1:ℕ):ℤ) x - wave n x‖ ≤ 8*‖x‖ := by
  rw [Nat.cast_succ,show wave ((n:ℤ)+1) x = wave n x * wave 1 x from fourier_add,
    ← mul_sub_one,norm_mul,wave_norm,one_mul]
  exact chord_upper _

theorem abel_finite (N : ℕ) (a : ℕ → ℝ) (ha : a 0=0)
    (y z : Torus) {E : ℝ}
    (h : ∀ X ≤ N, ‖phaseSum X a y‖ ≤ E) :
    ‖phaseSum N a (y+z)‖ ≤ (1+8*N*‖z‖)*E := by
  let f := fun j : ℕ => wave j z
  let g := fun j : ℕ => (a j:ℂ)*wave j y
  have hu (X : ℕ) (hX : X ≤ N) : ‖∑ i ∈ range (X+1), g i‖ ≤ E :=
    by simpa only [phase_range ha,g] using h X hX
  have he : phaseSum N a (y+z) = ∑ i ∈ range (N+1), f i • g i := by
    rw [phase_range ha]
    exact sum_congr rfl fun j _ => by rw [wave_add_arg,smul_eq_mul];unfold f g;ring
  rw [he,sum_range_by_parts f g,Nat.add_sub_cancel]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖f N • ∑ i ∈ range (N+1),g i‖ ≤ E := by
    rw [norm_smul,show ‖f N‖ = 1 from wave_norm _ _,one_mul]
    exact hu N le_rfl
  have h2 (i) (hi : i ∈ range N) :
      ‖(f (i+1)-f i) • ∑ j ∈ range (i+1),g j‖ ≤ 8*‖z‖*E := by
    rw [norm_smul]
    exact mul_le_mul (wave_incr i z) (hu i (mem_range.mp hi).le) (norm_nonneg _) (by positivity)
  refine (add_le_add h1 ((norm_sum_le _ _).trans (sum_le_sum h2))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

theorem phase_model_S (N q : ℕ) (x : Torus) :
    phaseSum N (fun n => vonMangoldt n - model N q n) x = S N x - poly N (model N q) x := by
  have h0 : model N q 0 = 0 := by simp [model]
  have he : phaseSum N (model N q) x = poly N (model N q) x := phase_range h0 _ _
  rw [← he]
  simp only [phaseSum,S,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

end K3
end

/-! Equation (5.1) is also a consequence of (5.2) alone, by
taking Z at the last permitted scale. -/
noncomputable section
open MeasureTheory Filter
namespace K3

theorem measure_cover {N i : ℕ} {H : Torus → ℝ} (h : Covers N i H) :
    haar.real (layerSet N i) ≤ ‖hCoeff H 0‖ := by
  have ha := (circle_int h.cont).integrableOn (s:=layerSet N i)
  have ht := setIntegral_mono_on (integrable_const (μ:=haar.restrict (layerSet N i)) (1:ℝ))
    ha (layerSet_meas N i) h.major
  rw [setIntegral_const,smul_eq_mul,mul_one] at ht
  rw [coeff_zero h.nonneg]
  exact ht.trans (setIntegral_le_integral (circle_int h.cont) (Eventually.of_forall h.nonneg))

theorem endpoint_range {i : ℕ} (hi : i < 104) :
    ∀ᶠ N : ℕ in atTop, ∃ Z, BlockRange N i Z ∧ power N (meshT i + kSmall) ≤ 2*(Z:ℝ) := by
  let a := meshT i + kSmall
  have ha : gamma < a := by
    unfold gamma a kSmall
    linarith only [(t_range hi).1]
  filter_upwards [const_power 2 (sub_pos.mpr ha),eventually_gt_atTop 0] with N hN hn
  let Z := ⌊power N a⌋₊
  have hz : power N a < (Z:ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : 1 ≤ power N gamma :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N from hn)) gamma_pos.le
  have h2 := mul_le_mul_of_nonneg_right hN (power_nonneg N gamma)
  rw [power_mul hn,sub_add_cancel] at h2
  exact ⟨Z,⟨by linarith only [hz,h1,h2],Nat.floor_le (power_nonneg _ _)⟩,
    by change power N a ≤ _;linarith only [hz,h1,h2]⟩

theorem measure_from_cover {i : ℕ} (hi : i < 104) (hs : SpectralCover i) :
    LayerMeasure i := by
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [endpoint_range hi,spectral_bound hs,eventually_gt_atTop 0] with N hN h hn
  obtain ⟨Z,hz,he⟩ := hN
  obtain ⟨H,hH,h1,_⟩ := h Z hz
  have hv : saving N ≤ 1 := by
    have hm : -99*sigmaScale ≤ 0 := by linarith only [sigma_pos]
    simpa only [saving,power,Real.rpow_zero] using power_mono hn hm
  have ht := mul_le_mul he (measure_cover hH) measureReal_nonneg
    (show 0 ≤ 2*(Z:ℝ) by positivity)
  have hr : power N (meshT i + kSmall) * haar.real (layerSet N i) ≤ 2 := by
    linarith only [ht,h1,hv]
  rw [show -meshT i - kSmall = -(meshT i+kSmall) by ring,power,
      Real.rpow_neg (Nat.cast_nonneg _),← div_eq_mul_inv,
      le_div_iff₀ (power_pos hn _),mul_comm]
  exact hr

end K3
end

/-! Model on the large-denominator arcs. Since R ≤ N^0.499 its
contribution to the square can be estimated by integration over the
full circle. No Dirichlet approximation is needed in this step. -/
noncomputable section
open MeasureTheory Filter Finset
namespace K3

def fixedRatio (q : ℕ) : ℝ := (↑(2*q:ℕ):ℝ) / ((2*q).totient:ℝ)

def modelCost (q : ℕ) : ℝ :=
  fixedRatio q * 366 * (∑ t ∈ (2*q).divisors, (1+(t:ℝ)))

theorem modelCost_nonneg (q : ℕ) : 0 ≤ modelCost q := by
  unfold modelCost fixedRatio
  positivity

theorem model_pointwise {N : ℕ} (hn : 0 < N) (hl : 1 ≤ logn N) (q : ℕ) [NeZero q]
    (x : Torus) :
    ‖poly N (model N q) x‖ ≤
      modelCost q*(logn N)^3*((level N:ℝ) + (N:ℝ)/arcB N x) := by
  have hp := zero_lt_one.trans_le hl
  have hb := B_pos N x
  have h (t : ℕ) (ht : t ∈ (2*q).divisors) :
      ‖(mu t:ℂ)*modelLine N q t x‖ ≤
        (1+(t:ℝ))*(366*logn N^3*((level N:ℝ)+(N:ℝ)/arcB N x)) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (mu_le _)).trans
      ((line_bound hn hl q t (Nat.pos_of_mem_divisors ht) x).trans ?_)
    rw [mul_left_comm (1+(t:ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (Nat.cast_nonneg (α:=ℝ) (level N)),
      div_nonneg (Nat.cast_nonneg N) hb.le]
  rw [model_poly,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hv := (norm_sum_le _ _).trans (sum_le_sum h)
  rw [← sum_mul] at hv
  apply (mul_le_mul_of_nonneg_left hv (by unfold fixedRatio;positivity : 0 ≤ fixedRatio q)).trans_eq
  unfold modelCost
  ring

theorem model_envelope (q : ℕ) [NeZero q] {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ x : Torus, ‖poly N (model N q) x‖ ≤
      power N 0.4995 + envelope N e x := by
  filter_upwards [absorb_log 3 (modelCost q) he,absorb_log 3 (modelCost q)
    (by norm_num : (0:ℝ)<0.0005),logn_top.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with N h1 h2 hl hn
  intro x
  refine (model_pointwise hn hl q x).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · exact (mul_le_mul h2 (level_real N) (Nat.cast_nonneg _) (power_nonneg _ _)).trans_eq
      (by rw [power_mul hn,show (0.0005:ℝ)+0.499=0.4995 by norm_num])
  · rw [← mul_div_assoc,envelope]
    apply div_le_div_of_nonneg_right _ (B_pos N x).le
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans_eq
      (by rw [Real.rpow_add (by positivity),Real.rpow_one])

theorem large_model {N q i : ℕ} (e : ℝ) (v : Torus)
    (h : ∀ x, ‖poly N (model N q) x‖ ≤ power N 0.4995 + envelope N e x) :
    onSet (largeArc N i) (move v (poly N (model N q))) ≤
      2*((power N 0.4995)^2 + ∫ x in largeArc N i, envelope N e (x+v)^2 ∂haar) := by
  have hc : Continuous fun x : Torus => envelope N e (x+v)^2 :=
    ((continuous_envelope _ _).comp (continuous_id.add continuous_const)).pow 2
  have ha := (integrable_const (μ:=haar.restrict (largeArc N i)) (power N 0.4995 ^2))
  have hb := (circle_int hc).integrableOn (s:=largeArc N i)
  calc
    _ ≤ ∫ x in largeArc N i, 2*(power N 0.4995^2 + envelope N e (x+v)^2) ∂haar := by
      apply integral_mono (int_sq (continuous_L2
        (continuous_move _ (continuous_poly _ _)))).integrableOn ((ha.add hb).const_mul _)
      intro x
      refine (pow_le_pow_left₀ (norm_nonneg _) (h (x+v)) 2).trans ?_
      dsimp only [Pi.add_apply]
      nlinarith only [sq_nonneg (power N 0.4995 - envelope N e (x+v))]
    _ ≤ _ := by
      rw [integral_const_mul, integral_add ha hb,setIntegral_const,smul_eq_mul]
      have hm : haar.real (largeArc N i) ≤ 1 := by
        simp
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_of_le_one_left (sq_nonneg _) hm) le_rfl) (by norm_num)

theorem high_from_tube {q i : ℕ} [NeZero q] {e : ℝ} (he : 0 < e)
    (hu : Tube q i e) : HighApprox q i := by
  have hs : Sublinear fun N => power N 0.4995 ^2 := by
    apply Sublinear.of_power (by norm_num : (0.999:ℝ)<1)
    filter_upwards [eventually_gt_atTop 0] with N hn
    rw [power_pow hn]
    norm_num
  intro j
  refine (((hs.add (hu j)).mul 2 (by norm_num))).mono ?_
  unfold EventuallyEven
  filter_upwards [model_envelope q he] with N hN _
  exact large_model e _ hN

end K3
end

/-! The small-arc integral in (4.7). All bounds are uniform in the
q translates of a fixed denominator. The only analytic input here
is the proved von Mangoldt progression estimate. -/
noncomputable section
open MeasureTheory Filter Finset ArithmeticFunction
namespace K3

theorem small_move {N q : ℕ} [NeZero q] (hn : 0 < N)
    (hq : (q:ℝ) ≤ power N 0.01) (j : ZMod q) {x : Torus} (hx : x ∈ smallArc N) :
    arcB N (x+shift j) ≤ power N 0.02 := by
  have hu : arcB N x ≤ power N 0.01 := by
    change arcB N x ≤ (N:ℝ)^((1:ℝ)/100) at hx
    rwa [show (1:ℝ)/100 = 0.01 by norm_num] at hx
  exact (B_shift N j x).2.trans ((mul_le_mul hq hu (B_pos N x).le (power_nonneg _ _)).trans_eq
    (by rw [power_mul hn];norm_num))

theorem arc_estimate (q : ℕ) [NeZero q] (h : ProgressionError) :
    ∀ᶠ N : ℕ in atTop, ∀ j : ZMod q, ∀ x ∈ smallArc N,
    ‖S N (x+shift j) - poly N (model N q) (x+shift j)‖ ≤ 18*power N 0.57 := by
  filter_upwards [rational_gap q h,const_power q (by norm_num : (0:ℝ)<0.01),
    eventually_gt_atTop 0] with N hr hq hn
  intro j x hx
  obtain ⟨y,z,he,hy,hz⟩ := small_center (small_move hn hq j hx)
  have h0 : vonMangoldt 0 - model N q 0 = 0 := by simp [model]
  have hu := abel_finite N (fun n => vonMangoldt n - model N q n) h0 y z
    (fun X hX => hr X hX y hy)
  rw [← phase_model_S,he]
  apply hu.trans
  have h1 : (1:ℝ) ≤ power N 0.02 := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ N from hn)) (by norm_num)
  have h2 : 1+8*(N:ℝ)*‖z‖ ≤ 9*power N 0.02 := by linarith only [hz,h1]
  apply (mul_le_mul_of_nonneg_right h2 (mul_nonneg (by norm_num) (power_nonneg _ _))).trans_eq
  rw [show 0.57 = (0.02:ℝ)+0.55 by norm_num, ← power_mul hn]
  ring

theorem small_arc_square {N : ℕ} (hn : 0 < N) :
    haar.real (smallArc N) * (18*power N 0.57)^2 ≤ 648*power N 0.16 := by
  apply (mul_le_mul_of_nonneg_right (smallArc_mass hn) (sq_nonneg _)).trans
  have he : power N 0.01 / N = power N (0.01-1) := by
    rw [power,power,Real.rpow_sub (by positivity),Real.rpow_one]
  rw [he,mul_pow,power_pow hn]
  have h1 : 0.16 = (0.01:ℝ)+(0.01-1)+0.57*(↑(2:ℕ):ℝ) := by norm_num
  rw [h1,← power_mul hn,← power_mul hn]
  exact le_of_eq (by ring)

theorem low_approx (q : ℕ) [NeZero q] (h : ProgressionError) :
    LowApprox q := by
  intro j
  apply ((subpower (by norm_num : (0.16:ℝ)<1)).mul 648 (by norm_num)).mono
  unfold EventuallyEven
  filter_upwards [arc_estimate q h,eventually_gt_atTop 0] with N hr hn _
  have ha := continuous_L2 (continuous_move (shift j) (continuous_S N))
  have hb := continuous_L2 (continuous_move (shift j) (continuous_poly N (model N q)))
  refine le_trans ?_ (small_arc_square hn)
  rw [← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on (int_sq (ha.sub hb)).integrableOn (integrable_const _) (small_meas _)
  exact fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hr j x hx) _

end K3
end
