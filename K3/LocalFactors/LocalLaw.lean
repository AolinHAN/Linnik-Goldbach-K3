import K3.Correlations.ClassAverages
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Successive averages over prime factors -/

section
/-!
# Conditional variance in Appendix B.2

A node represents the admissible exponents just before a new odd prime is
added. The `p` children are the possible residues of that prime. The proofs
use the partition of the deleted mass and the bound coming from its order.
-/

open Filter
open scoped BigOperators Topology

noncomputable section
namespace K3.Variance

/-- Normalization after including a prime and the deleted proportions at one node. -/
structure Node where
  p : ℕ
  hp : 1 < p
  ord : ℝ
  hord : 0 < ord
  K : ℝ
  D : ℝ
  y : Fin p → ℝ
  nonneg : ∀ j, 0 ≤ y j
  le_order : ∀ j, y j ≤ 1 / ord
  partition : ∑ j, y j = D

namespace Node

variable (v : Node)

def X : ℝ := v.K * v.D * (v.p - 1 : ℝ) / v.p

def child (j : Fin v.p) : ℝ := v.K * (v.D - v.y j)

def cost : ℝ := v.K / ((v.p - 1 : ℝ) * v.ord)

def variance : ℝ := (∑ j, (v.child j - v.X)^2) / v.p

theorem p_gt_one : (1 : ℝ) < v.p := by exact_mod_cast v.hp

theorem p_pos : (0 : ℝ) < v.p := lt_trans zero_lt_one v.p_gt_one

theorem mean_child : (∑ j, v.child j) / v.p = v.X := by
  unfold child X
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, v.partition]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem mean_deviation : ∑ j, (v.child j - v.X) = 0 := by
  rw [Finset.sum_sub_distrib, (div_eq_iff v.p_pos.ne').mp v.mean_child]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem variance_eq : v.variance =
    v.K ^ 2 * ((∑ j, (v.y j - v.D / v.p) ^ 2) / v.p) := by
  unfold variance
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp := v.p_pos.ne'
  unfold child X
  field_simp
  ring

theorem variance_nonneg : 0 ≤ v.variance :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) v.p_pos.le

theorem variance_le : v.variance ≤ v.cost * v.X := by
  have hp := v.p_pos.ne'
  have ho := v.hord.ne'
  have hm := (sub_pos.mpr v.p_gt_one).ne'
  have hsq : ∑ j, v.y j ^ 2 ≤ v.D / v.ord := by
    conv_rhs => rw [← v.partition, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    calc
      v.y j ^ 2 = v.y j * v.y j := sq _
      _ ≤ v.y j * (1 / v.ord) := mul_le_mul_of_nonneg_left (v.le_order j) (v.nonneg j)
      _ = _ := by ring
  have hc : ∑ j, (v.y j - v.D / v.p) ^ 2 ≤ v.D / v.ord := by
    calc
      _ = (∑ j, v.y j ^ 2) - v.D ^ 2 / v.p := by
        simp_rw [sub_sq]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum, v.partition]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
      _ ≤ ∑ j, v.y j ^ 2 := sub_le_self _ (div_nonneg (sq_nonneg _) v.p_pos.le)
      _ ≤ _ := hsq
  rw [v.variance_eq]
  calc
    _ ≤ v.K ^ 2 * (v.D / v.ord / v.p) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc v.p_pos.le) (sq_nonneg _)
    _ = _ := by
      unfold cost X
      field_simp

/-- Conditional orthogonality to every past-measurable displacement. -/
theorem variance_split (a : ℝ) :
    (∑ j, (v.child j - a)^2) / v.p = (v.X - a)^2 + v.variance := by
  have h j : (v.child j - a)^2 = (v.child j - v.X)^2 +
      2 * (v.X - a) * (v.child j - v.X) + (v.X - a)^2 := by ring
  have hp := v.p_pos.ne'
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, v.mean_deviation]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold variance
  field_simp
  ring

end Node

/-- Finite levels of the refinement over a single fixed initial residue class.
No independence of different steps is required. `refine` states the pushforward
identity when each parent is split uniformly over its residue classes. -/
structure Tree where
  seed : ℝ
  seed_nonneg : 0 ≤ seed
  count : ℕ → ℕ
  node : (n : ℕ) → Fin (count n) → Node
  mass : (n : ℕ) → Fin (count n) → ℝ
  mass_nonneg : ∀ n i, 0 ≤ mass n i
  cost : ℕ → ℝ
  same_cost : ∀ n i, (node n i).cost = cost n
  root : ∀ f : ℝ → ℝ, ∑ i, mass 0 i * f (node 0 i).X = f seed
  refine : ∀ n (f : ℝ → ℝ),
    (∑ j, mass (n + 1) j * f (node (n + 1) j).X) =
      ∑ i, mass n i * ((∑ k, f ((node n i).child k)) / (node n i).p)

namespace Tree

variable (t : Tree)

def mean (n : ℕ) : ℝ := ∑ i, t.mass n i * (t.node n i).X

def variance (n : ℕ) : ℝ := ∑ i, t.mass n i * ((t.node n i).X - t.seed)^2

def increment (n : ℕ) : ℝ := ∑ i, t.mass n i * (t.node n i).variance

theorem mean_eq (n : ℕ) : t.mean n = t.seed := by
  induction n with
  | zero => exact t.root (fun x => x)
  | succ n ih =>
    calc
      t.mean (n+1) = ∑ i, t.mass n i *
          ((∑ k, (t.node n i).child k) / (t.node n i).p) :=
        t.refine n (fun x => x)
      _ = t.mean n := by simp only [Node.mean_child, mean]
      _ = _ := ih

theorem variance_zero : t.variance 0 = 0 := by
  exact (t.root (fun x => (x - t.seed)^2)).trans (by simp)

theorem variance_succ (n : ℕ) :
    t.variance (n+1) = t.variance n + t.increment n := by
  calc
    t.variance (n+1) = ∑ i, t.mass n i *
        ((∑ k, ((t.node n i).child k - t.seed)^2) / (t.node n i).p) :=
      t.refine n (fun x => (x - t.seed)^2)
    _ = _ := by simp only [Node.variance_split, mul_add, Finset.sum_add_distrib,
                          variance, increment]

theorem variance_eq_sum (n : ℕ) :
    t.variance n = ∑ k ∈ Finset.range n, t.increment k := by
  induction n with
  | zero => simp [t.variance_zero]
  | succ n ih => rw [t.variance_succ, ih, Finset.sum_range_succ]

theorem increment_le (n : ℕ) : t.increment n ≤ t.cost n * t.seed := by
  calc
    t.increment n ≤ ∑ i, t.mass n i * ((t.node n i).cost * (t.node n i).X) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (t.node n i).variance_le (t.mass_nonneg n i)
    _ = t.cost n * t.mean n := by
      unfold mean
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [t.same_cost, mul_left_comm]
    _ = _ := by rw [t.mean_eq]

theorem variance_le (n : ℕ) :
    t.variance n ≤ (∑ k ∈ Finset.range n, t.cost k) * t.seed := by
  rw [t.variance_eq_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => t.increment_le k

theorem variance_limit {V T : ℝ} (hV : Tendsto t.variance atTop (𝓝 V))
    (hT : Tendsto (fun n => ∑ k ∈ Finset.range n, t.cost k) atTop (𝓝 T)) :
    0 ≤ V ∧ V ≤ T * t.seed := by
  constructor
  · apply ge_of_tendsto hV
    exact Eventually.of_forall fun n =>
      Finset.sum_nonneg fun i _ => mul_nonneg (t.mass_nonneg n i) (sq_nonneg _)
  · exact le_of_tendsto_of_tendsto hV (hT.mul_const t.seed)
      (Eventually.of_forall t.variance_le)

theorem variance_limit_uniform {V T : ℝ} (hV : Tendsto t.variance atTop (𝓝 V))
    (hT : ∀ n, (∑ k ∈ Finset.range n, t.cost k) ≤ T) :
    V ≤ T * t.seed := by
  exact le_of_tendsto hV (Eventually.of_forall fun n =>
    (t.variance_le n).trans (mul_le_mul_of_nonneg_right (hT n) t.seed_nonneg))

end Tree
end K3.Variance
end
end

/-! Actual residue classes realizing the deletion process of Appendix B.
The exponents range over [1,ord] rather than [0,ord). -/
noncomputable section
open Finset
open scoped Classical
namespace K3

def kappa (q : ℕ) : ℝ := (q:ℝ)/(q.totient:ℝ)
def good (q : ℕ) (x : ZMod q) (i : ℕ) : ℝ := if allowed q x i then 1 else 0
def fraction (q : ℕ) (x : ZMod q) := exAvg (period q) (good q x)

theorem density_fraction (q : ℕ) (x : ZMod q) :
    density q x = kappa q * fraction q x := by
  simp only [density,kappa,fraction,exAvg,good,sum_boole]
  ring

theorem kappa_pos (q : ℕ) [NeZero q] : 0 < kappa q := by
  have h := Nat.totient_pos.mpr (NeZero.pos q)
  exact div_pos (by exact_mod_cast NeZero.pos q) (by exact_mod_cast h)

theorem kappa_mul {q p : ℕ} (h : q.Coprime p) :
    kappa (q*p) = kappa q * kappa p := by
  simp only [kappa,Nat.totient_mul h,Nat.cast_mul]
  ring

theorem kappa_prime {p : ℕ} (hp : p.Prime) :
    kappa p = (p:ℝ) / ((p:ℝ)-1) := by
  rw [kappa, Nat.totient_prime hp, Nat.cast_sub hp.one_le,Nat.cast_one]

theorem period_dvd {q m : ℕ} (h : q ∣ m) : period q ∣ period m := by
  let ϕ := ZMod.castHom h (ZMod q)
  have hh : ϕ (2 : ZMod m) = 2 := map_ofNat _ _
  change orderOf (2:ZMod q) ∣ orderOf (2:ZMod m)
  rw [← hh]
  exact orderOf_map_dvd ϕ.toMonoidHom _

theorem good_periodic (q : ℕ) (x : ZMod q) : Function.Periodic (good q x) (period q) := by
  intro i
  unfold good allowed
  rw [period_mod]

theorem avg_crt {q p : ℕ} [NeZero q] [NeZero p] (h : q.Coprime p)
    (f : ZMod (q*p) → ℝ) :
    average (q*p) f = average q (fun x => average p fun y =>
      f ((ZMod.chineseRemainder h).symm (x,y))) := by
  let e := (ZMod.chineseRemainder h).toEquiv
  have hh := Fintype.sum_equiv e
    (fun z => (1 / ((q*p:ℕ):ℝ))*f z)
    (fun z => (1 / ((q*p:ℕ):ℝ))*f (e.symm z)) (fun i => by simp)
  unfold average
  rw [hh,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change 1 / ((q*p:ℕ):ℝ) * f (e.symm (i,j)) = 1 / (q:ℝ) * (1 / (p:ℝ) * f (e.symm (i,j)))
  rw [Nat.cast_mul]
  ring

theorem allowed_crt {q p : ℕ} (h : q.Coprime p) (x : ZMod q) (y : ZMod p) (j : ℕ) :
    allowed (q*p) ((ZMod.chineseRemainder h).symm (x,y)) j ↔
      allowed q x j ∧ allowed p y j := by
  let e := ZMod.chineseRemainder h
  have hs : ∀ z, IsUnit z ↔ IsUnit (e z) :=
    fun z => ⟨fun hz => hz.map e, fun hz => by simpa using hz.map e.symm⟩
  unfold allowed
  rw [hs,map_sub,map_pow,map_ofNat, Prod.isUnit_iff]
  simp [e]

theorem good_crt {q p : ℕ} (h : q.Coprime p) (x : ZMod q) (y : ZMod p) (j : ℕ) :
    good (q*p) ((ZMod.chineseRemainder h).symm (x,y)) j = good q x j * good p y j := by
  simp only [good,allowed_crt]
  by_cases hx : allowed q x j <;> by_cases hy : allowed p y j <;> simp [hx,hy]

theorem rho_good (q : ℕ) (j : ℕ) (x : ZMod q) :
    rho q j x = kappa q * good q x j := by
  unfold rho kappa good
  split <;> simp

theorem rho_crt {q p : ℕ} (h : q.Coprime p) (x : ZMod q) (y : ZMod p) (j : ℕ) :
    rho (q*p) j ((ZMod.chineseRemainder h).symm (x,y)) = rho q j x * rho p j y := by
  rw [rho_good,rho_good,rho_good,good_crt,kappa_mul h]
  ring

theorem allowed_prime {p : ℕ} [hp : Fact p.Prime] (y : ZMod p) (j : ℕ) :
    allowed p y j ↔ y ≠ 2^j := by
  rw [allowed, isUnit_iff_ne_zero, sub_ne_zero]

theorem good_prime {p : ℕ} [Fact p.Prime] (y : ZMod p) (j : ℕ) :
    good p y j = 1 - if y = (2:ZMod p)^j then 1 else 0 := by
  by_cases h : y = 2^j <;> simp [good,allowed_prime,h]

theorem power_inj {p : ℕ} [Fact p.Prime] (ho : Odd p)
    (i j : ℕ) (hi : i ∈ Icc 1 (period p)) (hj : j ∈ Icc 1 (period p))
    (he : (2:ZMod p)^i = 2^j) : i = j := by
  have hu : IsUnit (2:ZMod p) := by
    simpa using (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr ho)
  rw [mem_Icc] at hi hj
  have h1 : (2:ZMod p)^(i-1) * 2 = (2:ZMod p)^(j-1)*2 := by
    rw [← pow_succ,← pow_succ, Nat.sub_add_cancel hi.1, Nat.sub_add_cancel hj.1]
    exact he
  have he' := mul_right_cancel₀ hu.ne_zero h1
  have h2 : i-1 = j-1 := (pow_injOn_Iio_orderOf (x:=(2:ZMod p)))
    (show i-1 < period p by omega) (show j-1 < period p by omega) he'
  omega

def deletion (q p : ℕ) (x : ZMod q) (y : ZMod p) :=
  exAvg (period (q*p)) fun j => if y = (2:ZMod p)^j then good q x j else 0

theorem deletion_nonneg (q p : ℕ) (x : ZMod q) (y : ZMod p) : 0 ≤ deletion q p x y := by
  refine div_nonneg (sum_nonneg fun j _ => ?_) (Nat.cast_nonneg _)
  unfold good
  split_ifs <;> norm_num

theorem deletion_order {q p : ℕ} [NeZero q] [Fact p.Prime] (hq : Odd q) (hp : Odd p)
    (x : ZMod q) (y : ZMod p) : deletion q p x y ≤ 1 / (period p : ℝ) := by
  let f := fun j : ℕ => if y = (2:ZMod p)^j then (1:ℝ) else 0
  have hper : Function.Periodic f (period p) := by
    intro j
    simp only [f,period_mod]
  have hcount : ((Icc 1 (period p)).filter fun j => y = (2:ZMod p)^j).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨hi',hu⟩ := mem_filter.mp hi
    obtain ⟨hj',hv⟩ := mem_filter.mp hj
    exact power_inj hp i j hi' hj' (hu.symm.trans hv)
  have hd : period p ∣ period (q*p) := period_dvd (dvd_mul_left _ _)
  calc
    deletion q p x y ≤ exAvg (period (q*p)) f := by
      refine exAvg_mono fun i _ => ?_
      unfold f good
      split_ifs <;> norm_num
    _ = exAvg (period p) f :=
      exAvg_period_multiple (period_pos _ hp) (period_pos _ (hq.mul hp)) hper hd
    _ ≤ 1 / (period p : ℝ) := by
      unfold exAvg f
      rw [sum_boole]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcount) (Nat.cast_nonneg _)

theorem deletion_sum {q p : ℕ} [NeZero q] [Fact p.Prime] (hq : Odd q) (hp : Odd p)
    (x : ZMod q) : ∑ y : ZMod p, deletion q p x y = fraction q x := by
  unfold deletion fraction exAvg
  rw [← sum_div, sum_comm]
  have h (j : ℕ) :
      (∑ y : ZMod p, if y = (2:ZMod p)^j then good q x j else 0) = good q x j := by
    simp
  simp_rw [h]
  exact exAvg_period_multiple (period_pos _ hq) (period_pos _ (hq.mul hp)) (good_periodic q x)
    (period_dvd (dvd_mul_right _ _))

theorem density_update {q p : ℕ} [NeZero q] [Fact p.Prime] (hq : Odd q) (hp : Odd p)
    (h : q.Coprime p) (x : ZMod q) (y : ZMod p) :
    density (q*p) ((ZMod.chineseRemainder h).symm (x,y)) =
      kappa (q*p) * (fraction q x - deletion q p x y) := by
  rw [density_fraction]
  unfold fraction deletion
  have hper := exAvg_period_multiple (period_pos _ hq) (period_pos _ (hq.mul hp))
    (good_periodic q x) (period_dvd (dvd_mul_right q p))
  rw [← hper, ← exAvg_sub]
  congr 2
  funext i
  rw [good_crt,good_prime y]
  split <;> ring

end K3
end

/-! Appendix B.2. Conditional moments on the new prime above one fixed class. -/
noncomputable section
open Finset
namespace K3

def cost (q p : ℕ) : ℝ := kappa (q*p) / (((p:ℝ)-1)*period p)

def resNode {q p : ℕ} [NeZero q] [hp' : Fact p.Prime] (hq : Odd q)
    (hp : Odd p) (x : ZMod q) : Variance.Node where
  p := p
  hp := hp'.out.one_lt
  ord := period p
  hord := Nat.cast_pos.mpr (period_pos _ hp)
  K := kappa (q*p)
  D := fraction q x
  y := fun j => deletion q p x (ZMod.finEquiv p j)
  nonneg := fun j => deletion_nonneg _ _ _ _
  le_order := fun j => deletion_order hq hp x _
  partition := by
    rw [← deletion_sum hq hp x]
    exact Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ (fun i => rfl)

section OnePrime
variable {q p : ℕ} [NeZero q] [hp' : Fact p.Prime]
    (hq : Odd q) (hp : Odd p) (h : q.Coprime p) (x : ZMod q)

include h in
theorem resNode_X :
    (resNode hq hp x).X = density q x := by
  change kappa (q*p) * fraction q x * ((p:ℝ)-1) / p = _
  rw [kappa_mul h,kappa_prime hp'.out,density_fraction]
  have h0 : (1:ℝ)<p := by exact_mod_cast hp'.out.one_lt
  have h1 : (p:ℝ)-1 ≠ 0 := by linarith
  have h2 : (p:ℝ) ≠ 0 := by linarith
  field_simp

theorem avg_fin (f : ZMod p → ℝ) :
    average p f = (∑ i : Fin p, f (ZMod.finEquiv p i)) / (p:ℝ) := by
  have he : ∑ i : Fin p, f (ZMod.finEquiv p i) = ∑ y, f y :=
    Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ (fun i => rfl)
  rw [average,← mul_sum,he]
  ring

include hq hp in
theorem ref_mean :
    average p (fun y => density (q*p) ((ZMod.chineseRemainder h).symm (x,y))) =
      density q x := by
  rw [avg_fin, ← resNode_X hq hp h x]
  simp_rw [density_update hq hp h]
  exact (resNode hq hp x).mean_child

include hq hp in
theorem ref_variance (a : ℝ) :
    average p (fun y => (density (q*p) ((ZMod.chineseRemainder h).symm (x,y)) - a)^2)
     ≤ (density q x - a)^2 + cost q p * density q x := by
  rw [avg_fin, ← resNode_X hq hp h x]
  simp_rw [density_update hq hp h]
  exact ((resNode hq hp x).variance_split a).le.trans
    (add_le_add le_rfl (resNode hq hp x).variance_le)

include hq hp in
theorem ref_square :
    average p (fun y => density (q*p) ((ZMod.chineseRemainder h).symm (x,y)) ^ 2) ≤
        density q x ^2 + cost q p * density q x := by
  simpa only [sub_zero] using ref_variance hq hp h x 0

end OnePrime

/-- A residue class functional on the fixed base q can be pulled back to every
squarefree multiple m by reducing mod q. -/
def pull {q m : ℕ} (h : q ∣ m) (x : ZMod m) : ZMod q := ZMod.castHom h (ZMod q) x

theorem pull_self (q : ℕ) [NeZero q] (x : ZMod q) : pull (dvd_refl q) x = x := by
  unfold pull
  rw [← ZMod.natCast_zmod_val x,map_natCast]

theorem pull_nat {q m : ℕ} (h : q ∣ m) (x : ℕ) : pull h (x : ZMod m) = (x:ZMod q) :=
  map_natCast _ _

theorem pull_comp {q m n : ℕ} [NeZero n] (hm : q ∣ m) (hn : m ∣ n) (x : ZMod n) :
    pull (hm.trans hn) x = pull hm (pull hn x) := by
  rw [← ZMod.natCast_zmod_val x,pull_nat,pull_nat,pull_nat]

theorem crt_eq_cast {m p : ℕ} [NeZero m] [NeZero p] (h : m.Coprime p) (x : ZMod m)
    (y : ZMod p) : pull (dvd_mul_right m p) ((ZMod.chineseRemainder h).symm (x,y)) = x := by
  have he : ∀ z : ZMod (m*p), pull (dvd_mul_right m p) z = (ZMod.chineseRemainder h z).1 := by
    intro z
    rw [← ZMod.natCast_zmod_val z, pull_nat,map_natCast]
    simp
  rw [he,RingEquiv.apply_symm_apply]

theorem pull_crt {q m p : ℕ} [NeZero m] [NeZero p] (hm : q ∣ m) (h : m.Coprime p)
    (x : ZMod m) (y : ZMod p) :
    pull (hm.trans (dvd_mul_right m p)) ((ZMod.chineseRemainder h).symm (x,y)) =
      pull hm x := by
  rw [pull_comp hm (dvd_mul_right m p),crt_eq_cast]

def moments1 {q m : ℕ} [NeZero m] (hm : q ∣ m) (w : ZMod q → ℝ) :=
  average m (fun x => w (pull hm x) * density m x)

def moments2 {q m : ℕ} [NeZero m] (hm : q ∣ m) (w : ZMod q → ℝ) :=
  average m (fun x => w (pull hm x) * density m x ^2)

theorem moments1_self (q : ℕ) [NeZero q] (w : ZMod q → ℝ) :
    moments1 (dvd_refl q) w = average q (fun x => w x * density q x) := by
  simp only [moments1,pull_self]

theorem moments2_self (q : ℕ) [NeZero q] (w : ZMod q → ℝ) :
    moments2 (dvd_refl q) w = average q (fun x => w x * density q x ^2) := by
  simp only [moments2,pull_self]

theorem moments1_step {q m p : ℕ} [NeZero m] [Fact p.Prime]
    (hm : q ∣ m) (h : m.Coprime p) (ho : Odd m) (hp : Odd p) (w : ZMod q → ℝ) :
    moments1 (hm.trans (dvd_mul_right m p)) w = moments1 hm w := by
  rw [moments1,avg_crt h,moments1]
  apply congrArg (average m)
  funext x
  simp only [pull_crt hm h, avg_smul,ref_mean ho hp h]

theorem moments2_step {q m p : ℕ} [NeZero m] [Fact p.Prime]
    (hm : q ∣ m) (h : m.Coprime p) (ho : Odd m) (hp : Odd p) (w : ZMod q → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    moments2 (hm.trans (dvd_mul_right m p)) w ≤ moments2 hm w + cost m p * moments1 hm w := by
  rw [moments2,avg_crt h,moments2,moments1,← avg_smul,← avg_add]
  apply avg_mono
  intro x
  simp only [pull_crt hm h, avg_smul]
  exact (mul_le_mul_of_nonneg_left (ref_square ho hp h x) (hw _)).trans_eq (by ring)

end K3
end

/-! The finite tree of §2.1 and Appendix B. None of the limits is in q₀.
The only numerical quantity used in the uniform second moment is the
sum of the order costs on the interval (50000,Y]. -/
noncomputable section
open Finset
open scoped Classical
namespace K3

instance primorialOdd_ne (u : ℕ) : NeZero (primorialOdd u) :=
  ⟨(primorialOdd_pos u).ne'⟩

theorem primorial_dvd {u v : ℕ} (h : u ≤ v) : primorialOdd u ∣ primorialOdd v := by
  unfold primorialOdd
  apply prod_dvd_prod_of_subset
  intro p hp
  simp only [mem_filter,mem_Icc] at hp ⊢
  exact ⟨⟨hp.1.1,hp.1.2.trans h⟩,hp.2⟩

theorem primorial_next (n : ℕ) (h : 2 ≤ n) :
    primorialOdd (n+1) = primorialOdd n * if (n+1).Prime then n+1 else 1 := by
  have hs : Icc 3 (n+1) = insert (n+1) (Icc 3 n) := by
    ext p
    simp only [mem_Icc,mem_insert]
    omega
  unfold primorialOdd
  simp only [prod_filter,hs]
  rw [prod_insert (show n+1 ∉ Icc 3 n by simp),mul_comm]

theorem new_coprime (n : ℕ) (hp : (n+1).Prime) : (primorialOdd n).Coprime (n+1) := by
  unfold primorialOdd
  refine Nat.Coprime.prod_left fun i hi => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hi).1
  apply Nat.Coprime.symm
  rw [hp.coprime_iff_not_dvd]
  exact fun hd => by have := Nat.le_of_dvd (by omega : 0 < i) hd; omega

def ordCost (p : ℕ) : ℝ :=
  if p.Prime then kappa (primorialOdd p) / (((p:ℝ) - 1) * period p) else 0

def costSum (b u : ℕ) : ℝ := ∑ p ∈ Ioc b u, ordCost p

def OrderBound (b : ℕ) : Prop := ∀ Y ≥ b, costSum b Y ≤ 0.00078

theorem step_cost (n : ℕ) (hn : 2 ≤ n) (hp : (n+1).Prime) :
    ordCost (n+1) = cost (primorialOdd n) (n+1) := by
  simp only [ordCost,hp,ite_true,primorial_next n hn,cost]

theorem condition_moments {b Y : ℕ} (hb : 2 ≤ b) (hY : b ≤ Y)
    (w : ZMod (primorialOdd b) → ℝ) (hw : ∀ x, 0 ≤ w x) :
    moments1 (primorial_dvd hY) w = moments1 (dvd_refl (primorialOdd b)) w ∧
    moments2 (primorial_dvd hY) w ≤ moments2 (dvd_refl (primorialOdd b)) w +
      costSum b Y * moments1 (dvd_refl (primorialOdd b)) w := by
  induction Y, hY using Nat.le_induction with
  | base =>
    simp [costSum]
  | succ n hbn ih =>
    have hn := hb.trans hbn
    rw [costSum, sum_Ioc_succ_top hbn]
    by_cases hp : (n+1).Prime
    · have hap := hp.odd_of_ne_two (by omega)
      let _ : Fact (n+1).Prime := ⟨hp⟩
      have he : primorialOdd (n+1) = primorialOdd n * (n+1) := by
        rw [primorial_next n hn,ite_eq_left hp]
      have h1 := moments1_step (primorial_dvd hbn) (new_coprime n hp) (primorialOdd_odd n) hap w
      have h2 := moments2_step (primorial_dvd hbn) (new_coprime n hp) (primorialOdd_odd n) hap w hw
      rw [step_cost n hn hp]
      have hchange {q r : ℕ} [NeZero q] [NeZero r] (eq : q=r)
          (a : primorialOdd b ∣ q) (a' : primorialOdd b ∣ r) :
          moments1 a w = moments1 a' w ∧ moments2 a w = moments2 a' w := by
        subst r
        exact ⟨rfl,rfl⟩
      obtain ⟨he1,he2⟩ := hchange he (primorial_dvd (Nat.le_succ_of_le hbn))
        ((primorial_dvd hbn).trans (dvd_mul_right _ (n+1)))
      rw [he1,he2]
      refine ⟨h1.trans ih.1,h2.trans ?_⟩
      rw [ih.1,add_mul,← add_assoc]
      exact add_le_add ih.2 le_rfl
    · have he : primorialOdd (n+1) = primorialOdd n := by
        rw [primorial_next n hn,ite_eq_right hp,mul_one]
      have hchange {q r : ℕ} [NeZero q] [NeZero r] (eq : q=r)
          (a : primorialOdd b ∣ q) (a' : primorialOdd b ∣ r) :
          moments1 a w = moments1 a' w ∧ moments2 a w = moments2 a' w := by
        subst r
        exact ⟨rfl,rfl⟩
      obtain ⟨he1,he2⟩ := hchange he (primorial_dvd (Nat.le_succ_of_le hbn)) (primorial_dvd hbn)
      have hz : ordCost (n+1) = 0 := by simp [ordCost,hp]
      rw [he1,he2,hz,add_zero]
      exact ih

def lifted (b Y : ℕ) (h : b ≤ Y) (x : ZMod (primorialOdd Y)) : ℝ :=
  w0 (primorialOdd b) (pull (primorial_dvd h) x) * density (primorialOdd Y) x

theorem lifted_mean {b Y : ℕ} (hb : 2 ≤ b) (hY : b ≤ Y) :
    average (primorialOdd Y) (lifted b Y hY) = mean1 (primorialOdd b) := by
  have h := (condition_moments hb hY (w0 (primorialOdd b)) (fun x => by
    have := density_nonneg (primorialOdd b) x
    unfold w0
    positivity)).1
  rw [moments1_self] at h
  exact h

theorem lifted_square {b Y : ℕ} (hb : 2 ≤ b) (hY : b ≤ Y) (hcost : OrderBound b) :
    average (primorialOdd Y) (fun x => lifted b Y hY x ^2) ≤ offDiag (primorialOdd b) := by
  let q := primorialOdd b
  let w := fun x : ZMod q => (w0 q x)^2
  have h := (condition_moments hb hY w (fun _ => sq_nonneg _)).2
  have hn : 0 ≤ moments1 (dvd_refl (primorialOdd b)) w := by
    rw [moments1_self]
    exact sum_nonneg fun i _ => mul_nonneg (by positivity)
      (mul_nonneg (sq_nonneg _) (density_nonneg _ _))
  have hu := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hcost Y hY) hn))
  rw [moments1_self,moments2_self, ← avg_smul, ← avg_add] at hu
  simp only [lifted,mul_pow]
  refine hu.trans_eq ?_
  refine congrArg (average q) ?_
  funext x
  unfold w w0
  ring

theorem lifted_reflection {b Y : ℕ} (hb : 2 ≤ b) (hY : b ≤ Y) (hcost : OrderBound b)
    (c : ZMod (primorialOdd Y)) :
    2*(mean1 (primorialOdd b))^2 - offDiag (primorialOdd b) ≤
      average (primorialOdd Y) (fun x => lifted b Y hY x * lifted b Y hY (c-x)) ∧
    average (primorialOdd Y) (fun x => lifted b Y hY x * lifted b Y hY (c-x))
      ≤ offDiag (primorialOdd b) :=
  average_reflection _ _ _ _ (lifted_mean hb hY) (lifted_square hb hY hcost) c

end K3
end
