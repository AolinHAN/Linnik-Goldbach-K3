import K3.PrimeSums.RationalGrids
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Logarithmic potentials on and off the interval -/

/-! Exact quadrature for products of two cosines. The equally spaced
points are indexed by ZMod M, so that possible coincidences of their
real parts have the correct multiplicities. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace K3.Mask

variable {M : ℕ} [NeZero M]

def unitPoint (u : ZMod M) := wave 1 (shift u)

theorem unitPoint_norm (u : ZMod M) : ‖unitPoint u‖ = 1 := wave_norm _ _

theorem unitPoint_pow (u : ZMod M) (j : ℕ) :
    unitPoint u ^ j = wave (j:ℤ) (shift u) := by
  simpa only [unitPoint,Nat.cast_one,mul_one] using (wave_nat_pow 1 j (shift u)).symm

theorem mean_real_wave (M : ℕ) [NeZero M] {j : ℤ} (hj : j.natAbs < M) :
    (∑ u : ZMod M, (wave j (shift u)).re) = if j=0 then (M:ℝ) else 0 := by
  by_cases hz : j=0
  · simp [hz,wave,ZMod.card]
  have hn : (j:ZMod M) ≠ 0 := by
    intro h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    exact hj.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natCast_dvd.mp hd))
  have hs : (∑ u : ZMod M, wave j (shift u)) = 0 := by
    simp only [int_wave_shift]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M hn)
  rw [← Complex.re_sum,hs,Complex.zero_re,ite_eq_right hz]

theorem mean_real_power (M : ℕ) [NeZero M] {j : ℕ} (hj : 1 ≤ j) (h : j < M) :
    ∑ u : ZMod M, (unitPoint u^j).re = 0 := by
  simp only [unitPoint_pow]
  rw [mean_real_wave M (by simpa only [Int.natAbs_natCast] using h : (j:ℤ).natAbs < M),
    ite_eq_right (by omega)]

theorem pair_real (u : ZMod M) (j k : ℕ) :
    (unitPoint u^j).re*(unitPoint u^k).re =
      ((wave ((j:ℤ)+k) (shift u)).re+(wave ((j:ℤ)-k) (shift u)).re)/2 := by
  have h1 : wave ((j:ℤ)+k) (shift u) = wave j (shift u)*wave k (shift u) := fourier_add
  have h2 : wave ((j:ℤ)-k) (shift u) = wave j (shift u)*conj (wave k (shift u)) := by
    rw [sub_eq_add_neg]
    exact (show wave ((j:ℤ)+ -k) (shift u) =
      wave j (shift u)*wave (-(k:ℤ)) (shift u) from fourier_add).trans
      (congrArg (fun z => wave j (shift u)*z) fourier_neg)
  rw [unitPoint_pow,unitPoint_pow,h1,h2,Complex.mul_re,Complex.mul_re,Complex.conj_re,
    Complex.conj_im]
  ring

theorem pair_mean (M : ℕ) [NeZero M] {j k : ℕ} (hj : 1 ≤ j) (h : j+k < M) :
    (∑ u : ZMod M, (unitPoint u^j).re*(unitPoint u^k).re) =
      if j=k then (M:ℝ)/2 else 0 := by
  simp only [pair_real,← sum_div,sum_add_distrib]
  rw [mean_real_wave M (by omega : ((j:ℤ)+k).natAbs<M),
    mean_real_wave M (by omega : ((j:ℤ)-k).natAbs<M),ite_eq_right (by omega)]
  split_ifs <;> first | ring1 | omega

end K3.Mask
end

/-! A finite version of the logarithmic potential calculation. All
Taylor estimates below are uniform on the closed disk of radius r<1. -/
noncomputable section
open Finset Filter
open scoped ComplexConjugate Topology
namespace K3.Mask

def partialLog (K : ℕ) (w : ℂ) : ℝ := -∑ j ∈ Icc 1 K, (w^j).re/(j:ℝ)
def tail (K : ℕ) (r : ℝ) := r^(K+1) * (1-r)⁻¹

theorem taylor_re (K : ℕ) (w : ℂ) :
    (Complex.logTaylor (K+1) (-w)).re = partialLog K w := by
  have he (j : ℕ) :
      ((-1:ℂ)^(j+1)*(-w)^j/(j:ℂ)).re = -((w^j).re/(j:ℝ)) := by
    have hx : (-1:ℂ)^(j+1)*(-w)^j = -(w^j) := by
      rw [pow_succ',mul_assoc,← mul_pow];simp
    rw [hx,neg_div,Complex.neg_re,← Complex.ofReal_natCast,Complex.div_ofReal_re]
  rw [Complex.logTaylor,Complex.re_sum,partialLog,show range (K+1)=Icc 0 K by ext;simp,
    ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),show Ioc 0 K=Icc 1 K by ext;simp;omega]
  simp only [he,Nat.cast_zero,div_zero,Complex.zero_re,zero_add,sum_neg_distrib]

theorem log_approx (K : ℕ) {w : ℂ} {r : ℝ} (hw : ‖w‖ ≤ r) (hr : r < 1) :
    |Real.log ‖1-w‖ - partialLog K w| ≤ tail K r := by
  have he := Complex.norm_log_sub_logTaylor_le K (by rw [norm_neg];exact hw.trans_lt hr :
    ‖-w‖ < 1)
  rw [← sub_eq_add_neg,norm_neg] at he
  have hu := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re,Complex.log_re,taylor_re] at hu
  refine hu.trans ((div_le_self ?_ (by simp)).trans ?_)
  · exact mul_nonneg (pow_nonneg (norm_nonneg _) _) (inv_nonneg.mpr (by linarith))
  · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw _)
      (by simpa only [one_div] using (one_div_le_one_div_of_le (show 0 < 1-r by linarith) (sub_le_sub_left hw 1)))
      (inv_nonneg.mpr (by linarith)) (pow_nonneg ((norm_nonneg _).trans hw) _)

theorem tail_limit {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Tendsto (fun K => tail K r) atTop (𝓝 0) := by
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').comp (tendsto_add_atTop_nat 1)
  simpa only [tail,Function.comp_def,zero_mul] using hh.mul_const (1-r)⁻¹

def pairLog (K : ℕ) (w z : ℂ) :=
  ∑ j ∈ Icc 1 K, (-2*(w^j).re/(j:ℝ))*(z^j).re

theorem pairLog_eq (K : ℕ) (w z : ℂ) :
    pairLog K w z = partialLog K (w*z) + partialLog K (w*conj z) := by
  simp only [pairLog,partialLog,← sum_neg_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow,mul_pow,← map_pow,Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem pairLog_error (K : ℕ) {w z : ℂ} {r : ℝ} (hw : ‖w‖ ≤ r)
    (hr : r < 1) (hz : ‖z‖ = 1) :
    |Real.log ‖1-w*z‖ + Real.log ‖1-w*conj z‖ - pairLog K w z| ≤ 2*tail K r := by
  have ha : ‖w*z‖ ≤ r := by rw [norm_mul,hz,mul_one];exact hw
  have hb : ‖w*conj z‖ ≤ r := by rw [norm_mul,Complex.norm_conj,hz,mul_one];exact hw
  rw [pairLog_eq,add_sub_add_comm,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (log_approx K ha hr) (log_approx K hb hr))

theorem log_pair_bound (K : ℕ) {w z : ℂ} (hw : ‖w‖ ≤ 1) (hz : ‖z‖ = 1) :
    |pairLog K w z| ≤ 2*K := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (j : ℕ) (hj : j ∈ Icc 1 K) :
      |(-2*(w^j).re/(j:ℝ))*(z^j).re| ≤ 2 := by
    have h1 : |(w^j).re| ≤ 1 := (Complex.abs_re_le_norm _).trans
      (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hw)
    have h2 : |(z^j).re| ≤ 1 := (Complex.abs_re_le_norm _).trans
      (by rw [norm_pow,hz,one_pow])
    rw [abs_mul,abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)]
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
    exact (mul_le_of_le_one_right (by positivity) h2).trans
      ((div_le_self (by positivity) hj').trans (mul_le_of_le_one_right (by norm_num) h1))
  apply (sum_le_sum h).trans_eq
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_comm]

end K3.Mask
end

/-! The Joukowski parametrization of the two formulas for the
potential. The coordinate is on the unit circle on the supporting
interval and is a real number of modulus less than one outside it. -/
noncomputable section
open scoped ComplexConjugate
namespace K3.Mask

structure Coordinate (a d x : ℝ) (t : ℂ) : Prop where
  nz : 0 < ‖t‖
  bound : ‖t‖ ≤ 1
  eq : 2 * ((x:ℂ) - a) * t = (d:ℂ)*(1+t^2)

def node (a d : ℝ) (z : ℂ) := a + d*z.re

theorem node_lt {a d h : ℝ} (hd : 0 < d) (hh : a+d < h) {z : ℂ} (hz : ‖z‖ = 1) :
    node a d z < h := by
  have ht : z.re ≤ 1 := (Complex.re_le_norm _).trans_eq hz
  exact (add_le_add_right (mul_le_of_le_one_right hd.le ht) a).trans_lt hh

theorem coordinate_product {a d x : ℝ} {t z : ℂ} (hd : 0 < d)
    (ht : Coordinate a d x t) (hz : ‖z‖ = 1) :
    2*|x-node a d z| * ‖t‖ = d*(‖1-t*z‖*‖1-t*conj z‖) := by
  have hh : z*conj z=1 := by rw [Complex.mul_conj',hz];norm_num
  have he : 2 * ((x:ℂ) - (node a d z:ℂ))*t =
      (d:ℂ)*((1-t*z)*(1-t*conj z)) := by
    rw [node,Complex.ofReal_add,Complex.ofReal_mul,Complex.re_eq_add_conj]
    linear_combination ht.eq - (d:ℂ)*t^2 * hh
  have h := congrArg (fun v : ℂ => ‖v‖) he
  simp only [norm_mul,Complex.norm_ofNat,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hd] at h
  exact h

theorem contract_norm {r : ℝ} (hr : 0 < r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    r*‖1-z‖ ≤ ‖1-(r:ℂ)*z‖ := by
  have h1 : z.re ≤ 1 := (Complex.re_le_norm _).trans hz
  have h2 : 0 ≤ (1-r)*(1+r-2*r*z.re) := by
    apply mul_nonneg (by linarith)
    nlinarith only [hr',mul_le_mul_of_nonneg_left h1 hr.le]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub,Complex.normSq_sub]
  simp only [Complex.normSq_one,Complex.normSq_ofReal,
    one_mul,Complex.conj_re,map_mul,Complex.conj_ofReal,Complex.re_ofReal_mul]
  linarith only [h2]

def damp (r : ℝ) (t : ℂ) := (r:ℂ)*t

theorem damp_bound {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ‖damp r t‖ ≤ r := by
  rw [damp,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le ht

theorem contracted_product {a d x r : ℝ} {t z : ℂ} (hd : 0 < d)
    (ht : Coordinate a d x t) (hr : 0 < r) (hr' : r < 1) (hz : ‖z‖ = 1) :
    r^2 * (2*|x-node a d z| * ‖t‖) ≤ d*(‖1-damp r t*z‖*‖1-damp r t*conj z‖) := by
  have hu := contract_norm hr hr' (z:=t*z)
    (by rw [norm_mul,hz,mul_one];exact ht.bound)
  have hv := contract_norm hr hr' (z:=t*conj z)
    (by rw [norm_mul,Complex.norm_conj,hz,mul_one];exact ht.bound)
  rw [coordinate_product hd ht hz,damp,mul_assoc (r:ℂ),mul_assoc (r:ℂ)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul hu hv (by positivity)
    (norm_nonneg _)) hd.le)
  exact le_of_eq (by ring)

theorem disk_dist {t z : ℂ} (ht : ‖t‖ < 1) (hz : ‖z‖ = 1) : 0 < ‖1-t*z‖ := by
  apply norm_pos_iff.mpr
  intro he
  have h : ‖(1:ℂ)‖ = ‖t*z‖ := congrArg (fun w : ℂ => ‖w‖) (sub_eq_zero.mp he)
  rw [norm_mul,hz,mul_one,norm_one] at h
  exact ht.ne h.symm

end K3.Mask
end

/-! Upper and lower bounds for the finite expression used at one
node of the quadrature. Only its lower bound is needed for rounding
down the multiplicity. In particular, no logarithm of zero is used. -/
noncomputable section
open scoped ComplexConjugate
namespace K3.Mask

def regularLog (K : ℕ) (r : ℝ) (w t z : ℂ) :=
  Real.log ‖w‖ - Real.log ‖t‖ - 2*Real.log r + 4*tail K r +
    (pairLog K (damp r t) z - pairLog K w z)

theorem regular_lower (K : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {w t z : ℂ} (hw : ‖w‖ ≤ r) (ht : ‖t‖ ≤ 1) (hz : ‖z‖ = 1) :
    Real.log ‖w‖ - 4*K ≤ regularLog K r w t z := by
  have h1 := log_pair_bound K ((damp_bound hr ht).trans hr'.le) hz
  have h2 := log_pair_bound K (hw.trans hr'.le) hz
  have h3 := Real.log_nonpos (norm_nonneg t) ht
  have h4 := Real.log_nonpos hr.le hr'.le
  have h5 : 0 ≤ tail K r := by have := sub_pos.mpr hr';unfold tail;positivity
  unfold regularLog
  linarith only [(abs_le.mp h1).1,(abs_le.mp h2).2,h3,h4,h5]

theorem ratio_upper (K : ℕ) {r a d h x : ℝ} {w t z : ℂ} (hd : 0 < d)
    (hh : a+d < h) (hw : Coordinate a d h w) (ht : Coordinate a d x t)
    (hr : 0 < r) (hr' : r < 1) (hw' : ‖w‖ ≤ r) (hz : ‖z‖ = 1) :
    |(x-node a d z)/(h-node a d z)| ≤ Real.exp (regularLog K r w t z) := by
  have hh' := sub_pos.mpr (node_lt hd hh hz)
  rw [abs_div,abs_of_pos hh']
  by_cases hx : x = node a d z
  · rw [hx,sub_self,abs_zero,zero_div]; exact (Real.exp_pos _).le
  have hx' := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hc : ‖conj z‖ = 1 := by rw [Complex.norm_conj,hz]
  have h1 := disk_dist (hw'.trans_lt hr') hz
  have h2 := disk_dist (hw'.trans_lt hr') hc
  have hv := damp_bound hr ht.bound
  have h3 := disk_dist (hv.trans_lt hr') hz
  have h4 := disk_dist (hv.trans_lt hr') hc
  have hp := ht.nz
  have hq := hw.nz
  have h5 := contracted_product hd ht hr hr' hz
  have h6 := coordinate_product hd hw hz
  rw [abs_of_pos hh'] at h6
  have hu := Real.log_le_log (by positivity) h5
  have hl := congrArg Real.log h6
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_mul (by positivity) hp.ne',
    Real.log_mul (by norm_num) hx'.ne',Real.log_mul hd.ne' (by positivity),
    Real.log_mul h3.ne' h4.ne'] at hu
  rw [Real.log_mul (by positivity) hq.ne',Real.log_mul (by norm_num) hh'.ne',
    Real.log_mul hd.ne' (by positivity),Real.log_mul h1.ne' h2.ne'] at hl
  have h7 := (abs_le.mp (pairLog_error K hv hr' hz)).2
  have h8 := (abs_le.mp (pairLog_error K hw' hr' hz)).1
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
    Real.log_div hx'.ne' hh'.ne',Real.log_exp,regularLog]
  norm_num only [Nat.cast_ofNat] at hu
  linarith only [h7,h8,hu,hl]

end K3.Mask
end

/-! Discrete cosine moments of the positive weight. All modes up to
K are integrated exactly when M > K+18. The coefficients above
degree 18 vanish. -/
noncomputable section
open Finset
namespace K3.Mask

def polynomialPart (A : ℕ → ℝ) (t : ℂ) :=
  ∑ j ∈ Icc (1:ℕ) 18, A j*(t^j).re

def potential (A : ℕ → ℝ) (β : ℝ) (t : ℂ) :=
  -2*β*Real.log ‖t‖ + polynomialPart A t

def amplitude (A : ℕ → ℝ) (β : ℝ) (z : ℂ) :=
  β + ∑ j ∈ Icc (1:ℕ) 18, (-(j:ℝ)*A j/2)*(z^j).re

def massAt {M : ℕ} [NeZero M] (A : ℕ → ℝ) (β : ℝ) (u : ZMod M) :=
  amplitude A β (unitPoint u)/M

theorem mass_total (A : ℕ → ℝ) (β : ℝ) {M : ℕ} [NeZero M] (hm : 18 < M) :
    (∑ u : ZMod M, massAt A β u) = β := by
  unfold massAt amplitude
  rw [← sum_div,sum_add_distrib,sum_comm,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have he (j) (hj : j ∈ Icc (1:ℕ) 18) :
      (∑ u : ZMod M, (-(j:ℝ)*A j/2)*(unitPoint u^j).re) = 0 := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    rw [← mul_sum,mean_real_power M h₁ (h₂.trans_lt hm),mul_zero]
  rw [sum_eq_zero he,add_zero,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M))]

theorem moment {M : ℕ} [NeZero M] (A : ℕ → ℝ) (β : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hm : 18+k < M) :
    ∑ u : ZMod M, massAt A β u * (unitPoint u^k).re =
      if k ∈ Icc (1:ℕ) 18 then -(k:ℝ)*A k/4 else 0 := by
  unfold massAt
  simp only [div_mul_eq_mul_div (amplitude A β _) (M:ℝ),← sum_div]
  unfold amplitude
  simp only [add_mul,sum_add_distrib,← mul_sum]
  rw [mean_real_power _ hk (by omega),mul_zero,zero_add]
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  have he (j : ℕ) (hj : j ∈ Icc (1:ℕ) 18) :
      (∑ u : ZMod M, -(j:ℝ)*A j/2*((unitPoint u^j).re*(unitPoint u^k).re)) =
      if j=k then -(j:ℝ)*A j/2*(M/2) else 0 := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    rw [← mul_sum,pair_mean M h₁ (by omega),mul_ite,mul_zero]
  rw [sum_congr rfl he,sum_ite_eq']
  have hp : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  split <;> field_simp <;> ring

theorem integrate_pairLog (A : ℕ → ℝ) (β : ℝ) {K M : ℕ} [NeZero M]
    (hk : 18 ≤ K) (hm : 18+K < M) (t : ℂ) :
    (∑ u : ZMod M, massAt A β u * pairLog K t (unitPoint u)) = polynomialPart A t / 2 := by
  simp only [pairLog,mul_sum]
  rw [sum_comm]
  have he (j : ℕ) (hj : j ∈ Icc 1 K) :
      (∑ u : ZMod M, massAt A β u * (-2*(t^j).re/(j:ℝ)*(unitPoint u^j).re)) =
        if j ∈ Icc (1:ℕ) 18 then A j * (t^j).re/2 else 0 := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    simp only [mul_left_comm (massAt _ _ _) (-2*(t^j).re/(j:ℝ)),← mul_sum]
    rw [moment A β h₁ (by omega)]
    have h0 : (j:ℝ) ≠ 0 := by positivity
    split <;> field_simp <;> ring
  rw [sum_congr rfl he,← sum_filter,show (Icc 1 K).filter (fun j => j ∈ Icc (1:ℕ) 18) =
      Icc (1:ℕ) 18 by ext j;simp only [mem_filter,mem_Icc];omega,← sum_div]
  rfl

end K3.Mask
end

/-! Interior of the support interval. The real Chebyshev recurrence
and the real parts of powers agree exactly on the unit circle. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace K3.Mask

def cheb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => 2*x*cheb (n+1) x - cheb n x

def inside (A : ℕ → ℝ) (y : ℝ) := ∑ j ∈ Icc 1 18, A j * cheb j y
def weightPoly (A : ℕ → ℝ) (β y : ℝ) :=
  β + ∑ j ∈ Icc (1:ℕ) 18, (-(j:ℝ)*A j/2)*cheb j y

theorem unit_identity {z : ℂ} (hz : ‖z‖ = 1) :
    2*(z.re:ℂ)*z = 1+z^2 := by
  have h : z*conj z=1 := by rw [Complex.mul_conj',hz];norm_num
  rw [Complex.re_eq_add_conj]
  linear_combination h

theorem real_cheb {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) : (z^n).re = cheb n z.re := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more n hi hj =>
    have hm : z^(n+2) = (↑(2*z.re:ℝ):ℂ)*z^(n+1) - z^n := by
      rw [Complex.ofReal_mul,Complex.ofReal_ofNat,pow_succ,pow_succ]
      linear_combination -z^n * unit_identity hz
    rw [cheb,hm,Complex.sub_re,Complex.re_ofReal_mul,hi,hj]

theorem amplitude_eq (A : ℕ → ℝ) (β : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    amplitude A β z = weightPoly A β z.re := by
  simp only [amplitude,weightPoly,real_cheb hz]

theorem potential_inside (A : ℕ → ℝ) (β : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    potential A β z = inside A z.re := by
  simp [potential,hz,polynomialPart,inside,real_cheb hz]

theorem interior_coordinate {a d y : ℝ} (hy : y ∈ Set.Icc (-1:ℝ) 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z.re = y ∧ Coordinate a d (a+d*y) z := by
  let z := Complex.exp ((↑(Real.arccos y):ℂ)*Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hr : z.re = y := (Complex.exp_ofReal_mul_I_re _).trans (Real.cos_arccos hy.1 hy.2)
  refine ⟨z,hz,hr,by rw [hz];exact one_pos,hz.le,?_⟩
  rw [Complex.ofReal_add,Complex.ofReal_mul,← hr,← unit_identity hz]
  ring

theorem amplitude_pos {A : ℕ → ℝ} {β : ℝ} (h : ∀ y ∈ Set.Icc (-1:ℝ) 1, 0 ≤ weightPoly A β y)
    (z : ℂ) (hz : ‖z‖ = 1) : 0 ≤ amplitude A β z := by
  rw [amplitude_eq _ _ hz]
  exact h _ (abs_le.mp ((Complex.abs_re_le_norm z).trans_eq hz))

end K3.Mask
end

/-! Finite tests for the two exterior intervals in Appendix D.
A contains the coefficients after changing the sign at the left
endpoint. We use the sums of the tails of j A(j). -/
noncomputable section
open Finset
namespace K3.Mask

def edgeTail (B : ℕ → ℝ) (l : ℕ) :=
  ∑ j ∈ Icc (1:ℕ) 18, if l < j then (j:ℝ)*B j else 0

def edgeSum (B : ℕ → ℝ) (u : ℝ) :=
  ∑ l ∈ range 18, edgeTail B l * u^l

def edgeD (B : ℕ → ℝ) := ∑ l ∈ range 18, edgeTail B l

def edgePoly (B : ℕ → ℝ) (u : ℝ) :=
  ∑ j ∈ Icc (1:ℕ) 18, (j:ℝ)*B j*u^j

structure EdgeTest (B : ℕ → ℝ) (β : ℝ) : Prop where
  base : edgeTail B 0 = 2*β
  lower : 0 ≤ edgeTail B 0 + ∑ l ∈ (range 18).erase 0, min (edgeTail B l) 0
  upper : 0 ≤ edgeD B + 2*∑ l ∈ range 18, min (edgeTail B l) 0 * l

theorem edgeTail_zero (B : ℕ → ℝ) :
    edgeTail B 0 = ∑ j ∈ Icc (1:ℕ) 18, (j:ℝ)*B j := by
  exact sum_congr rfl fun _ hj => ite_eq_left (mem_Icc.mp hj).1

theorem edge_swap (B : ℕ → ℝ) (g : ℕ → ℝ) :
    ∑ l ∈ range 18, edgeTail B l * g l =
    ∑ j ∈ Icc (1:ℕ) 18, (j:ℝ)*B j*(∑ l ∈ range j, g l) := by
  simp only [edgeTail,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hu := (mem_Icc.mp hj).2
  have he : (range 18).filter (fun l => l<j) = range j := by
    ext l;simp only [mem_filter,mem_range];omega
  simp only [ite_mul,zero_mul,← sum_filter,he,mul_sum]

theorem edgeD_formula (B : ℕ → ℝ) :
    edgeD B = ∑ j ∈ Icc (1:ℕ) 18, (j:ℝ)^2*B j := by
  have he := edge_swap B (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul,card_range] at he
  rw [edgeD,he]
  exact sum_congr rfl fun _ _ => by ring

theorem edge_relation {B : ℕ → ℝ} {β : ℝ} (h : EdgeTest B β) (u : ℝ) :
    edgePoly B u - 2*β = (u-1)*edgeSum B u := by
  rw [← h.base,edgeTail_zero,edgeSum,edge_swap,mul_comm (u-1),sum_mul,edgePoly,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc ((j:ℝ)*B j),geom_sum_mul]
  ring

theorem term_lower {x : ℝ} (b : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    min b 0 ≤ b*x := by
  rcases le_total b 0 with h|h
  · rw [min_eq_left h];simpa only [mul_one] using mul_le_mul_of_nonpos_left hu h
  · rw [min_eq_right h];exact mul_nonneg h hx

theorem edge_nonneg {B : ℕ → ℝ} {β u : ℝ} (h : EdgeTest B β) (hu : 0 ≤ u) (h1 : u ≤ 1) :
    0 ≤ edgeSum B u := by
  rw [edgeSum,← add_sum_erase _ _ (by simp : 0 ∈ range 18),pow_zero,mul_one]
  exact h.lower.trans (add_le_add_right (sum_le_sum fun l _ =>
    term_lower _ (pow_nonneg hu l) (pow_le_one₀ hu h1)) _)

theorem edge_diff {u : ℝ} (hu : 0 ≤ u) (h1 : u ≤ 1) (l : ℕ) :
    0 ≤ u*(1-u^l) ∧ u*(1-u^l) ≤ (l:ℝ)*(1-u) := by
  have hh := sub_nonneg.mpr (pow_le_one₀ (n:=l) hu h1)
  refine ⟨mul_nonneg hu hh, (mul_le_of_le_one_left hh h1).trans ?_⟩
  rw [← geom_sum_mul_neg u l]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr h1)
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
    (sum_le_sum (s:=range l) (fun i _ => (pow_le_one₀ (n:=i) hu h1)))

theorem edge_slope {B : ℕ → ℝ} {β u : ℝ} (h : EdgeTest B β) (hu : 0 ≤ u) (h1 : u ≤ 1) :
    2*u*edgeSum B u ≤ edgeD B*(1+u) := by
  have h0 := sub_nonneg.mpr h1
  have he (l : ℕ) (_ : l ∈ range 18) :
      min (edgeTail B l) 0 * (l:ℝ)*(1-u) ≤
        u*(edgeTail B l - edgeTail B l*u^l) := by
    have hx := edge_diff hu h1 l
    rw [mul_assoc,show u*(edgeTail B l-edgeTail B l*u^l) =
      edgeTail B l*(u*(1-u^l)) by ring]
    exact (mul_le_mul_of_nonpos_left hx.2 (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hx.1)
  have hh := sum_le_sum he
  rw [← sum_mul,← mul_sum,sum_sub_distrib] at hh
  have ht := mul_nonneg h.upper h0
  unfold edgeD at ht ⊢
  unfold edgeSum
  linarith only [hh,ht]

end K3.Mask
end

/-! A direct calculus check for the two exterior bounds. A tangent
at each endpoint suffices. All input inequalities are finite sums
of coefficients. -/
noncomputable section
open Finset
namespace K3.Mask

def exterior (B : ℕ → ℝ) (β u : ℝ) :=
  -2*β*Real.log u + ∑ j ∈ Icc (1:ℕ) 18, B j*u^j

def abscissa (u : ℝ) := (u+u⁻¹)/2

theorem exterior_derivative {B : ℕ → ℝ} {β u : ℝ} (h : EdgeTest B β) (hu : 0 < u) :
    HasDerivAt (exterior B β) ((u-1)*edgeSum B u/u) u := by
  have hh (j : ℕ) (hj : j ∈ Icc 1 18) :
      HasDerivAt (fun v : ℝ => B j*v^j) ((j:ℝ)*B j*u^j/u) u := by
    have he : (j:ℝ)*B j*u^j/u = B j * (j*u^(j-1)) := by
      obtain ⟨h1,_⟩ := mem_Icc.mp hj
      rw [show u^j = u^(j-1)*u by rw [← pow_succ,Nat.sub_add_cancel h1]]
      field_simp
    rw [he]
    exact (hasDerivAt_pow j u).const_mul _
  have hs := HasDerivAt.fun_sum (u:=Icc 1 18)
    (A:=fun j (v : ℝ) => B j*v^j) (A':=fun j => (j:ℝ)*B j*u^j/u) hh
  have ht := ((Real.hasDerivAt_log hu.ne').const_mul (-2*β)).add hs
  have hv : (∑ i ∈ Icc (1:ℕ) 18, (i:ℝ)*B i*u^i/u) = edgePoly B u/u := by
    simp only [div_eq_mul_inv,← sum_mul,edgePoly]
  rw [hv] at ht
  have he : (u-1)*edgeSum B u/u = -2*β*u⁻¹ + edgePoly B u/u := by
    rw [← edge_relation h];ring
  rw [he]
  exact ht

theorem exterior_antitone {B : ℕ → ℝ} {β : ℝ} (h : EdgeTest B β) :
    AntitoneOn (exterior B β) (Set.Ioc 0 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
    (f':=fun u => (u-1)*edgeSum B u/u) ?_ ?_ ?_
  · exact fun u hu => (exterior_derivative h hu.1).continuousAt.continuousWithinAt
  · exact fun u hu => (exterior_derivative h (interior_subset hu).1).hasDerivWithinAt
  · intro u hu
    have h0 : u ∈ Set.Ioc (0:ℝ) 1 := interior_subset hu
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h0.2)
      (edge_nonneg h h0.1.le h0.2)) h0.1.le

def remainder (B : ℕ → ℝ) (β u : ℝ) :=
  exterior B β u - edgeD B * (abscissa u - 1)

def slopeLoss (B : ℕ → ℝ) (u : ℝ) :=
  (1-u)*(edgeD B*(1+u)-2*u*edgeSum B u)/(2*u^2)

theorem remainder_derivative {B : ℕ → ℝ} {β u : ℝ} (h : EdgeTest B β) (hu : 0 < u) :
    HasDerivAt (remainder B β) (slopeLoss B u) u := by
  have hd : HasDerivAt abscissa ((1 + -(u^2)⁻¹)/2) u :=
    ((hasDerivAt_id' u).add (hasDerivAt_inv hu.ne')).div_const 2
  have he : slopeLoss B u =
      (u-1)*edgeSum B u/u - edgeD B*((1 + -(u^2)⁻¹)/2) := by
    rw [slopeLoss];field_simp;ring
  rw [he]
  exact (exterior_derivative h hu).sub ((hd.sub_const 1).const_mul (edgeD B))

theorem remainder_monotone {B : ℕ → ℝ} {β : ℝ} (h : EdgeTest B β) :
    MonotoneOn (remainder B β) (Set.Ioc 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
    (f':=slopeLoss B) ?_ ?_ ?_
  · exact fun u hu => (remainder_derivative h hu.1).continuousAt.continuousWithinAt
  · exact fun u hu => (remainder_derivative h (interior_subset hu).1).hasDerivWithinAt
  · intro u hu
    have h0 : u ∈ Set.Ioc (0:ℝ) 1 := interior_subset hu
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr h0.2)
      (sub_nonneg.mpr (edge_slope h h0.1.le h0.2))) (by positivity)

theorem tangent {B : ℕ → ℝ} {β u : ℝ} (h : EdgeTest B β) (hu : 0 < u) (h1 : u ≤ 1) :
    exterior B β u ≤ exterior B β 1 + edgeD B*(abscissa u - 1) := by
  have he := remainder_monotone h (show u ∈ Set.Ioc (0:ℝ) 1 from ⟨hu,h1⟩)
    (show (1:ℝ) ∈ Set.Ioc 0 1 from ⟨one_pos,le_rfl⟩) h1
  rw [remainder,remainder,show abscissa 1=1 by norm_num [abscissa],sub_self,mul_zero,sub_zero] at he
  exact sub_le_iff_le_add.mp he

end K3.Mask
end

/-! The real coordinate for the two exterior intervals. The bound at
the threshold uses the reciprocal of the rounded-down parameter
of Appendix D. This gives a lower bound. -/
noncomputable section
open Finset
namespace K3.Mask

def signedCoeffs (A : ℕ → ℝ) (σ : ℝ) (j : ℕ) := A j*σ^j

theorem outer_param {y : ℝ} (hy : 1 < y) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ abscissa u = y := by
  let t := Real.sqrt (y^2-1)
  have h1 : 0 < t := Real.sqrt_pos_of_pos (by nlinarith only [hy])
  have h2 : t^2 = y^2-1 := Real.sq_sqrt (by nlinarith only [hy])
  have h3 : (y-t)*(y+t)=1 := by nlinarith only [h2]
  have h4 : 1 < y+t := by linarith
  have h5 : 0 < y-t := pos_of_mul_pos_left (by rw [h3];norm_num) (by linarith)
  refine ⟨y-t,h5,?_,?_⟩
  · nlinarith only [h4,h3,h5]
  · rw [abscissa,inv_eq_of_mul_eq_one_right h3]
    ring

theorem abscissa_strict {u v : ℝ} (hv : 0 < v) (h : v < u) (hu : u ≤ 1) :
    abscissa u < abscissa v := by
  have hu' := hv.trans h
  have h1 : v*u < 1 := (mul_le_of_le_one_right hv.le hu).trans_lt (h.trans_le hu)
  have he : abscissa v - abscissa u = (u-v)*(1-v*u)/(2*u*v) := by
    unfold abscissa;field_simp;ring
  apply sub_pos.mp
  rw [he]
  exact div_pos (mul_pos (sub_pos.mpr h) (sub_pos.mpr h1)) (by positivity)

theorem outer_coord {u σ : ℝ} (hu : 0 < u) (h1 : u ≤ 1) (hσ : |σ| = 1)
    (a d : ℝ) :
    Coordinate a d (a+σ*d*abscissa u) (↑(σ*u):ℂ) := by
  have he : ‖(↑(σ*u):ℂ)‖ = u := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,hσ,one_mul,abs_of_pos hu]
  refine ⟨by rwa [he],he.le.trans h1,?_⟩
  have hs : σ^2=1 := by rw [← sq_abs,hσ,one_pow]
  have hv : 2*((a+σ*d*abscissa u)-a)*(σ*u) = d*(1+(σ*u)^2) := by
    rw [add_sub_cancel_left,mul_pow,hs,one_mul,abscissa]
    field_simp
    linear_combination d*(u^2+1)*hs
  exact_mod_cast hv

theorem outer_value (A : ℕ → ℝ) (β : ℝ) {u σ : ℝ} (hu : 0 < u) (hσ : |σ| = 1) :
    potential A β (↑(σ*u):ℂ) = exterior (signedCoeffs A σ) β u := by
  rw [potential,Complex.norm_real,Real.norm_eq_abs,abs_mul,hσ,one_mul,abs_of_pos hu,
    polynomialPart,exterior]
  apply congrArg ((-2*β*Real.log u) + ·)
  refine sum_congr rfl fun j _ => ?_
  rw [← Complex.ofReal_pow,Complex.ofReal_re,mul_pow,signedCoeffs,mul_assoc]

theorem endpoint_value (A : ℕ → ℝ) (β : ℝ) {σ : ℝ} (hσ : |σ| = 1) :
    exterior (signedCoeffs A σ) β 1 = inside A σ := by
  have hz : ‖(↑(σ*1):ℂ)‖ = 1 := by simp [hσ]
  rw [← outer_value A β one_pos hσ,potential_inside _ _ hz,Complex.ofReal_re,mul_one]

theorem right_value {A : ℕ → ℝ} {β a d h r : ℝ} (hd : 0 < d) (hh : a+d < h)
    (hr : 0 < r) (hr' : r ≤ 1) (he : a+d*abscissa r ≤ h)
    (ht : EdgeTest (signedCoeffs A 1) β) :
    ∃ w : ℂ, Coordinate a d h w ∧ ‖w‖ < 1 ∧
      exterior (signedCoeffs A 1) β r ≤ potential A β w := by
  have h1 : 1 < (h-a)/d := (lt_div_iff₀ hd).mpr (by linarith)
  obtain ⟨u,hu,h2,h3⟩ := outer_param h1
  have h4 : a+d*abscissa u = h := by rw [h3,mul_div_cancel₀ _ hd.ne'];ring
  have h5 : u ≤ r := by
    by_contra! hx
    have hm := mul_lt_mul_of_pos_left (abscissa_strict hr hx h2.le) hd
    linarith only [h4,hm,he]
  have h6 := outer_coord hu h2.le (show |(1:ℝ)|=1 by norm_num) a d
  rw [one_mul,h4] at h6
  refine ⟨(↑(1*u):ℂ),h6,?_,?_⟩
  · rw [one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu];exact h2
  · rw [outer_value A β hu (by norm_num : |(1:ℝ)|=1)]
    exact exterior_antitone ht ⟨hu,h2.le⟩ ⟨hr,hr'⟩ h5

end K3.Mask
end

/-! For a fixed positive tolerance first take r near one and then
take the Taylor cutoff large. These choices are independent of the
degree parameter n and of x. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace K3.Mask

def dampingLoss (A : ℕ → ℝ) (β r : ℝ) :=
  (∑ j ∈ Icc (1:ℕ) 18, |A j| * |r^j-1|) - 4*β*Real.log r

theorem damp_loss_limit (A : ℕ → ℝ) (β : ℝ) :
    Tendsto (dampingLoss A β) (𝓝[<] 1) (𝓝 0) := by
  have hc : ContinuousAt (dampingLoss A β) 1 := by
    unfold dampingLoss
    fun_prop (disch:=norm_num)
  have hm := hc.continuousWithinAt (s:=Set.Iio 1)
  rw [ContinuousWithinAt,show dampingLoss A β 1 = 0 by simp [dampingLoss]] at hm
  exact hm

theorem choose_truncation (A : ℕ → ℝ) (β : ℝ) {w : ℂ} (hw : ‖w‖ < 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (r : ℝ) (K : ℕ), 0 < r ∧ r < 1 ∧ ‖w‖ ≤ r ∧ 18 ≤ K ∧
      dampingLoss A β r + 8*β*tail K r ≤ ε := by
  have hd := (damp_loss_limit A β).eventually (gt_mem_nhds (half_pos he))
  have hu : ∀ᶠ r : ℝ in 𝓝[<] 1, ‖w‖ < r :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hw)
  have hv : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
  obtain ⟨r,hr,h1,h2⟩ := (hd.and (hu.and hv)).exists
  have h3 := (norm_nonneg _).trans_lt h1
  have ht : Tendsto (fun K => 8*β*tail K r) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tail_limit h3.le h2).const_mul (8*β)
  obtain ⟨K,hk,hk'⟩ := ((eventually_ge_atTop 18).and
    (ht.eventually (gt_mem_nhds (half_pos he)))).exists
  exact ⟨r,K,h3,h2,h1.le,hk,(add_le_add (le_of_lt hr) (le_of_lt hk')).trans_eq
    (add_halves _)⟩

theorem polynomial_damp (A : ℕ → ℝ) {t : ℂ} (ht : ‖t‖ ≤ 1) (r : ℝ) :
    polynomialPart A (damp r t) - polynomialPart A t ≤
      ∑ j ∈ Icc (1:ℕ) 18, |A j| * |r^j-1| := by
  rw [polynomialPart,polynomialPart,← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [damp,mul_pow,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  have he : |(t^j).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) ht)
  have eq : A j*(r^j*(t^j).re) - A j*(t^j).re = A j*(r^j-1)*(t^j).re := by ring
  rw [eq,← abs_mul]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) he

theorem grid_identity (A : ℕ → ℝ) (β r : ℝ) (w t : ℂ) {K M : ℕ} [NeZero M]
    (hk : 18 ≤ K) (hm : 18+K < M) :
    2*(∑ u : ZMod M, massAt A β u * regularLog K r w t (unitPoint u)) =
      potential A β t - potential A β w +
      (polynomialPart A (damp r t) - polynomialPart A t - 4*β*Real.log r) +
      8*β*tail K r := by
  unfold regularLog
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [integrate_pairLog A β hk hm,integrate_pairLog A β hk hm]
  simp only [← sum_mul,mass_total A β (show 18 < M by omega)]
  unfold potential
  ring

theorem grid_upper (A : ℕ → ℝ) (β : ℝ) {r ε : ℝ} {t : ℂ} (ht : ‖t‖ ≤ 1) (w : ℂ)
    {K M : ℕ} [NeZero M] (hk : 18 ≤ K) (hm : 18+K < M)
    (he : dampingLoss A β r + 8*β*tail K r ≤ ε) :
    2*(∑ u : ZMod M, massAt A β u * regularLog K r w t (unitPoint u)) ≤
      potential A β t - potential A β w + ε := by
  rw [grid_identity A β r w t hk hm]
  unfold dampingLoss at he
  linarith only [he,polynomial_damp A ht r]

end K3.Mask
end
