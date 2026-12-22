import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part002

/- Adapted from Goldbach-Proofs (Apache-2.0), HeathBrown1986ArtinThreePrimesPrimitiveRootV2.ArtinExc
by gfhdhytghd, ee556a1fb181d53f86fc05c7c9b04e07a79c3271. Local namespace for this proof. -/

/-!
# A weighted exceptional spectral band

Adapted from logtrusoul’s Dyadic2kLitHighModulusGhClosure.Part002,
revision ff8607e35d06ec684a7780f05b7d294d93a72f90, in particular
`maassBand_spectralSieve` and `exceptionalK_lower` (Apache-2.0).
By evaluating the exceptional Bessel kernel near the reciprocal of the chosen
weight, one obtains this weight raised to the order of the kernel.
-/

noncomputable section
open scoped UpperHalfPlane
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
namespace MRArtin

def excConst : ℝ := 2 / exceptionalMinimum ^ 2 * (2 + 32 * Real.pi)

theorem excConst_pos : 0 < excConst := by
  have := exceptionalMinimum_pos
  unfold excConst
  positivity

theorem exceptionalK_weight_lower {σ W x : ℝ} (hσ : 0 ≤ σ) (hl : σ ≤ 1/3)
    (hW : 1 ≤ W) (hx : 0 < x) (hmax : x ≤ W⁻¹) :
    exceptionalMinimum * W ^ σ ≤ exceptionalK σ x := by
  have hW' := zero_lt_one.trans_le hW
  have hx' := hmax.trans (inv_le_one_of_one_le₀ hW)
  have hcos : 1/2 ≤ Real.cos (Real.pi*σ) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith [mul_le_mul_of_nonneg_left hl Real.pi_pos.le])
  have hs : 1/2 ≤ Real.sqrt (Real.cos (Real.pi*σ)) := by
    have h := Real.sq_sqrt (by linarith : 0 ≤ Real.cos (Real.pi*σ))
    nlinarith [Real.sqrt_nonneg (Real.cos (Real.pi*σ))]
  have hk := realOrderBesselK_lower_rpow hσ (by linarith) le_rfl hx hx'
  have hp : W ^ σ ≤ x ^ (-σ) := by
    rw [Real.rpow_neg hx.le, ← Real.inv_rpow hx.le]
    exact Real.rpow_le_rpow hW'.le ((le_inv_comm₀ hW' hx).mpr hmax) hσ
  have hc := (mul_le_mul_of_nonneg_left hp (by positivity)).trans hk
  rw [one_mul] at hc
  unfold exceptionalK exceptionalMinimum
  refine le_trans (le_of_eq ?_) (mul_le_mul hs hc (by positivity) (Real.sqrt_nonneg _))
  ring

theorem exc_general {P : ℕ} [NeZero P] {ι : Type*} [Fintype ι]
    {g : ι → ℍ → ℂ} {ε : ℤ} {B : ι → ℕ → ℂ} {a : ι → ℝ}
    (hg : maassFamily P g) (he : ε ≠ 0) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1/3)
    (ht : ∀ i, whittakerTable (g i) ε (B i) (exceptionalK (a i)))
    {S : Finset ℕ} {V : ℝ} (hv : 0 < V)
    (hn : ∀ n ∈ S, 0 < n) (hmax : ∀ n ∈ S, (n:ℝ) ≤ 2*V) (b : ℕ → ℂ) :
    amplitudeSq (fun i n => ((max 1 ((P:ℝ) / V)) ^ (a i) : ℝ) * B i n) S b ≤
      excConst * (1 + V/P) * coeffSq S b := by
  let W := max 1 ((P:ℝ) / V)
  have hP : 0 < (P:ℝ) := by exact_mod_cast NeZero.pos P
  have hW : 1 ≤ W := le_max_left _ _
  have hW' := zero_lt_one.trans_le hW
  let u := W⁻¹ / 2
  have hu : 0 < u := by unfold u; positivity
  let m := fun n : ℕ => ε*n
  let c := fun n : ℕ => 2 * Real.pi * n
  let h := u / (4 * Real.pi * V)
  have hm : Function.Injective m := fun _ _ heq => by
    have hp := mul_left_cancel₀ he heq
    exact_mod_cast hp
  have hc (n : ℕ) (hn' : n ∈ S) : 0 < c n := by
    have := hn n hn'
    unfold c
    positivity
  have hh : 0 < h := by unfold h; positivity
  have hhc (n : ℕ) (hn' : n ∈ S) : h ≤ u / c n := by
    apply div_le_div_of_nonneg_left hu.le (hc n hn')
    unfold c
    nlinarith [mul_le_mul_of_nonneg_left (hmax n hn') Real.pi_pos.le]
  let K := fun i x => exceptionalK (a i) x / W ^ (a i)
  have hK : ∀ i, ∀ x ∈ Set.Ioc u (2*u), exceptionalMinimum ≤ K i x :=
    fun i x hx => (le_div_iff₀ (Real.rpow_pos_of_pos hW' (a i))).mpr
      (exceptionalK_weight_lower (ha i).1 (ha i).2 hW (hu.trans hx.1)
        (hx.2.trans_eq (by unfold u;ring)))
  have hq := maass_common_interval (B := fun i n => (W ^ a i : ℝ) * B i n) hg b m hm c hc
    hu hh exceptionalMinimum_pos hhc K hK (fun n hn' i y hy => by
      rw [ht i n (hn n hn') y hy]
      unfold K c
      rw [Complex.ofReal_div]
      have hnz : ((W ^ a i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast
        (Real.rpow_pos_of_pos hW' (a i)).ne'
      field_simp)
  refine hq.trans (mul_le_mul_of_nonneg_right ?_ (coeffSq_nonneg S b))
  have heq : 4 / ((P:ℝ) * h) = 32 * Real.pi * (W * (V/P)) := by
    unfold h u
    field_simp
    ring
  have hwv : W * (V/P) ≤ 1 + V/P := by
    unfold W
    rw [max_mul_of_nonneg _ _ (by positivity), one_mul]
    exact max_le (le_add_of_nonneg_left zero_le_one)
      (by rw [div_mul_div_cancel₀ hv.ne',div_self hP.ne']; exact le_add_of_nonneg_right (by positivity))
  rw [heq,excConst,mul_assoc (2/exceptionalMinimum^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hwv Real.pi_pos.le,show 0 ≤ V/P by positivity]

theorem exc_bound {P : ℕ} [NeZero P] {ι : Type*} [Fintype ι]
    {g : ι → ℍ → ℂ} {ε : ℤ} {B : ι → ℕ → ℂ} {a : ι → ℝ}
    (hg : maassFamily P g) (he : ε ≠ 0) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1/3)
    (ht : ∀ i, whittakerTable (g i) ε (B i) (exceptionalK (a i)))
    {S : Finset ℕ} {V : ℝ} (hS : freqBox S V) (b : ℕ → ℂ) :
    amplitudeSq (fun i n => ((max 1 ((P:ℝ) / V)) ^ (a i) : ℝ) * B i n) S b ≤
      excConst * (1 + V/P) * coeffSq S b := by
  have hv : 0 < V := by linarith [hS.1]
  exact exc_general hg he ha ht hv (fun n hn => by exact_mod_cast hv.trans (hS.2 n hn).1)
    (fun n hn => (hS.2 n hn).2) b

end MRArtin
