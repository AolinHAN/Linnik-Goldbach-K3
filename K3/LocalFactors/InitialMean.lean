import K3.LocalFactors.Grid
import K3.Data.InitialData
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # The initial period and the inverse mean -/

/-! Exact arithmetic for the initial period and the weighted sum
of the 21 occupied rows. No evaluation of a real-valued average
is used in the numerical check. -/
noncomputable section
open Finset
namespace K3.Seed

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def initial : ℕ := 23205
def units : ℕ := 100000000000000

instance : NeZero initial := ⟨by decide⟩

theorem initial_odd : Odd initial := ⟨11602,by decide⟩

theorem initial_period : period initial ∣ 24 := by
  have h : 2^24 ≡ 1 [MOD initial] := by decide +kernel
  rw [period,orderOf_dvd_iff_pow_eq_one]
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

def family : Finset ℕ := {3,5,7,13,17}

theorem initial_eq : initial = ∏ p ∈ family, p := by decide +kernel

theorem initial_dvd : initial ∣ base := by
  rw [initial_eq,base,primorialOdd]
  apply prod_dvd_prod_of_subset
  intro p hp
  simp only [family,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;>
    apply mem_filter.mpr <;> rw [mem_Icc] <;> decide +kernel

def columnTotal (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => columnTotal f n + multiplicity n * f n

theorem column_eq (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, (multiplicity i:ℝ) * f i) = (columnTotal f n:ℝ) := by
  induction n with
  | zero => simp [columnTotal]
  | succ n ih =>
    rw [sum_range_succ,ih,columnTotal,Nat.cast_add,Nat.cast_mul]

theorem multiplicity_total : columnTotal (fun _ => 1) 25 = initial := by decide +kernel

theorem weighted_total : columnTotal upper 25 ≤ initial * 140788461654407 := by decide +kernel

theorem weighted_cap :
    (∑ i ∈ range 25, (multiplicity i:ℝ)*(1/(initial:ℝ)*((upper i:ℝ)/units))) ≤
    1.40788461654407 := by
  have he (i : ℕ) :
      (multiplicity i:ℝ)*(1/(initial:ℝ)*((upper i:ℝ)/units)) =
      (multiplicity i:ℝ)*upper i / ((initial:ℝ)*units) := by ring
  simp only [he,← sum_div,column_eq]
  have hv : (columnTotal upper 25:ℝ) ≤ (initial:ℝ) * 140788461654407 :=
    by exact_mod_cast weighted_total
  apply (div_le_div_of_nonneg_right hv (by positivity : 0 ≤ (initial:ℝ)*units)).trans
  norm_num [initial,units]

end K3.Seed
end

/-! The implication from the finite row tests to (B.3). The first
table concerns the initial residues only. The second consists of
the finite chains of grid ordinates of Appendix B.1. -/
noncomputable section
open Finset
open scoped Classical
namespace K3.Seed

def size (a : ZMod initial) : ℕ := (mask 24 a).card

def group (I : ℕ) := (univ : Finset (ZMod initial)).filter (fun a => size a = I)

structure Profile : Prop where
  counts : ∀ I ≤ 24, (group I).card = multiplicity I
  loads : ∀ a : ZMod initial, Loads (mask 24 a) 24 (cap (size a))

def Rows : Prop :=
  ∀ I ≤ 24, 0 < multiplicity I →
    ∃ v, Chain 256 24 I base (cap I) initial v ∧ v (start 256 I) ≤ (upper I:ℝ)/units

theorem size_le (a : ZMod initial) : size a ≤ 24 := by
  apply (card_filter_le (Icc 1 24) _).trans
  simp

theorem group_positive (h : Profile) (a : ZMod initial) : 0 < multiplicity (size a) := by
  rw [← h.counts _ (size_le a)]
  exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem class_bound (h : Profile) (u : Rows) (a : ZMod initial) :
    fibre initial_dvd a (inverseAt base) ≤ 1/(initial:ℝ)*((upper (size a):ℝ)/units) := by
  obtain ⟨v,hv,hc⟩ := u (size a) (size_le a) (group_positive h a)
  exact (hv.initial (by decide) (by decide) initial_odd initial_period initial_dvd
    a rfl (h.loads a)).trans (mul_le_mul_of_nonneg_left hc (by positivity))

theorem sum_by_size (h : Profile) (f : ℕ → ℝ) :
    (∑ a : ZMod initial, f (size a)) = ∑ i ∈ range 25, (multiplicity i:ℝ)*f i := by
  have ht : ∀ a ∈ (univ:Finset (ZMod initial)), size a ∈ range 25 :=
    fun a _ => mem_range.mpr (Nat.lt_succ_of_le (size_le a))
  rw [← sum_fiberwise_of_maps_to (g:=size) ht]
  apply sum_congr rfl
  intro i hi
  have he : ∑ a ∈ group i, f (size a) = ∑ _a ∈ group i, f i :=
    sum_congr rfl fun a ha => congrArg f (mem_filter.mp ha).2
  exact he.trans (by rw [sum_const,nsmul_eq_mul,h.counts i (Nat.le_of_lt_succ (mem_range.mp hi))])

theorem initial_bound (h : Profile) (u : Rows) :
    average base (inverseAt base) ≤ 1.40788461654407 := by
  rw [← fibre_sum initial_dvd]
  apply (sum_le_sum fun a _ => class_bound h u a).trans
  rw [sum_by_size h (fun i => 1/(initial:ℝ)*((upper i:ℝ)/units))]
  exact weighted_cap

end K3.Seed

namespace K3

-- Keep the primorial symbolic when specializing the row bound.
attribute [local irreducible] base

theorem inverse_of_tables (h : Seed.Profile) (u : Seed.Rows) : InverseBound base :=
  (Seed.initial_bound h u).trans_lt (by norm_num : (1.40788461654407:ℝ) < 1.408)

end K3
end

section
/-! Little-endian encoding of a bounded vector of natural numbers. -/
open Finset
namespace K3.Vector

def pack (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack b f n + f n * b^n

def digit (b i x : ℕ) := x / b^i % b

theorem sum_eq (b : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ range n, f j * b^j = pack b f n := by
  induction n with
  | zero => simp [pack]
  | succ n ih => rw [sum_range_succ,ih,pack]

variable {b n i : ℕ} {f : ℕ → ℕ}

theorem bound (h : ∀ j < n, f j < b) : pack b f n < b^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pow_succ]
    have hh := ih (fun j hj => h j (by omega))
    calc
      _ < b^n + f n * b^n := Nat.add_lt_add_right hh _
      _ = b^n*(f n+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (h n (by omega))

theorem extract (hi : i < n) (h : ∀ j < n, f j < b) : digit b i (pack b f n) = f i := by
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (h i hi)
  induction n, hi using Nat.le_induction with
  | base =>
    have hs : pack b f i < b^i := bound (fun j hj => h j (by omega))
    rw [digit,pack,mul_comm (f i),Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hs,zero_add,Nat.mod_eq_of_lt (h _ (by omega))]
  | succ n hn ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    have he : f (i+1+m)*b^(i+1+m) = b^i*(b*(f (i+1+m)*b^m)) := by
      rw [pow_add,pow_succ]
      ring
    rw [digit,pack,he,Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_mod_self_left]
    exact ih (fun j hj => h j (by omega))

end K3.Vector
end

section
/-! The inner register uses base 32, one digit per modulus. The
outer register uses base 65536, one digit per possible cardinality.
Any failed test would add at least 65536^25 to the result. -/
open Finset K3.Vector
namespace K3.Seed

def mark (j : ℕ) := pack 32 (fun g => if g ∣ j then 1 else 0) 25

def keep (a j : ℕ) := Nat.gcd (a + 1024*initial - 2^j) initial == 1

def scan (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => scan a j + if keep a (j+1) then mark (j+1) else 0

def test (x g : ℕ) := decide (digit 32 g x ≤ cap (digit 32 1 x) g)

def accepted (x : ℕ) := test x 1 && test x 2 && test x 3 && test x 4 &&
  test x 6 && test x 8 && test x 12 && test x 24

def recordSize (x : ℕ) := if accepted x then 65536 ^ digit 32 1 x else (65536:ℕ)^25

def register (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => register a n + recordSize (scan (a+n) 24)

end K3.Seed
end

/-! The inner digits count surviving multiples of each g. Rotation
by a power of two will supply the other congruence classes. -/
noncomputable section
open Finset K3.Vector
open scoped Classical
namespace K3.Seed

theorem keep_iff (a j : ℕ) (hj : j ≤ 24) :
    keep a j = true ↔ allowed initial a j := by
  have he : 2^j ≤ a+1024*initial :=
    (Nat.pow_le_pow_right (by decide) hj).trans
      (le_add_left (by decide : (2:ℕ)^24 ≤ 1024*initial))
  rw [keep,beq_iff_eq,← Nat.coprime_iff_gcd_eq_one,← ZMod.isUnit_iff_coprime,
    Nat.cast_sub he, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero,
    add_zero,Nat.cast_pow,Nat.cast_ofNat]
  rfl

theorem scan_eq (a n : ℕ) (hn : n ≤ 24) :
    scan a n = ∑ j ∈ mask n (a:ZMod initial), mark j := by
  induction n with
  | zero => simp [scan,mask]
  | succ n ih =>
    rw [scan,ih (by omega),mask,mask,sum_filter,sum_filter,sum_Icc_succ_top (by omega)]
    exact congrArg (_ + ·) (if_congr (keep_iff _ _ hn) rfl rfl)

theorem scan_pack (a : ZMod initial) :
    scan a.val 24 = pack 32 (fun g => load (mask 24 a) g 0) 25 := by
  rw [scan_eq _ _ le_rfl,ZMod.natCast_zmod_val,← Vector.sum_eq]
  simp only [mark,← Vector.sum_eq]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [← sum_mul,load,card_filter]
  simp only [Nat.modEq_zero_iff_dvd]

theorem scanned (a : ZMod initial) {g : ℕ} (hg : g ≤ 24) :
    digit 32 g (scan a.val 24) = load (mask 24 a) g 0 := by
  rw [scan_pack]
  apply Vector.extract (by omega)
  intro j _
  exact (card_filter_le _ _).trans_lt ((size_le a).trans_lt (by decide))

theorem size_digit (a : ZMod initial) :
    digit 32 1 (scan a.val 24) = size a := by
  rw [scanned a (by decide)]
  simp [load,Nat.modEq_zero_iff_dvd,size]

theorem divisors (g : ℕ) (hg : g ∣ 24) :
    g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=6 ∨ g=8 ∨ g=12 ∨ g=24 := by
  have := Nat.le_of_dvd (by decide : 0 < 24) hg
  interval_cases g <;> first | decide | exact False.elim (by revert hg;decide)

theorem tested {x : ℕ} (hx : accepted x = true) {g : ℕ} (hg : g ∣ 24) :
    digit 32 g x ≤ cap (digit 32 1 x) g := by
  simp only [accepted,Bool.and_eq_true,test,decide_eq_true_eq] at hx
  rcases divisors g hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> tauto

end K3.Seed
end

/-! Multiplication by a power of two permutes the surviving
positions. It suffices to test just the zero class of each divisor. -/
noncomputable section
open Finset K3.Vector
open scoped Classical
namespace K3.Seed

def turn (k j : ℕ) := wrap 24 (j+k)

theorem turn_mem {a : ZMod initial} (k : ℕ) {j : ℕ} (hj : j ∈ mask 24 a) :
    turn k j ∈ mask 24 (a*2^k) := by
  obtain ⟨hm,h⟩ := mem_filter.mp hj
  have hu : IsUnit (2:ZMod initial) := by
    simpa using (ZMod.isUnit_iff_coprime 2 initial).mpr
      (Nat.coprime_two_left.mpr initial_odd)
  have hp := (mem_Icc.mp hm).1
  exact mem_filter.mpr ⟨wrap_mem (by decide) _,by
    rw [allowed,turn,wrap_power initial_odd initial_period (by omega),
      pow_add,← sub_mul]
    exact h.mul (hu.pow k)⟩

theorem turn_inj (a : ZMod initial) (k : ℕ) :
    Set.InjOn (turn k) ↑(mask 24 a) := by
  intro i hi j hj he
  have h1 := (mem_filter.mp hi).1
  have h2 := (mem_filter.mp hj).1
  have hi' := (mem_Icc.mp h1).1
  have hj' := (mem_Icc.mp h2).1
  have hc := wrap_congr (j:=i+k) (by omega) 24
  rw [show wrap 24 (i+k) = wrap 24 (j+k) from he] at hc
  exact period_unique h1 h2 (Nat.ModEq.add_right_cancel' k
    (hc.symm.trans (wrap_congr (by omega) _)))

theorem turn_size (a : ZMod initial) (k : ℕ) (hk : k ≤ 24) :
    size (a*2^k) = size a := by
  have le (a : ZMod initial) (k : ℕ) : size a ≤ size (a*2^k) :=
    card_le_card_of_injOn _ (fun _ hj => turn_mem k hj) (turn_inj a k)
  apply le_antisymm _ (le a k)
  have h := le (a*2^k) (24-k)
  rwa [mul_assoc,← pow_add,Nat.add_sub_of_le hk,orderOf_dvd_iff_pow_eq_one.mp
    initial_period,mul_one] at h

theorem loads_of_accepted (h : ∀ a : ZMod initial, accepted (scan a.val 24) = true)
    (a : ZMod initial) : Loads (mask 24 a) 24 (cap (size a)) := by
  intro g hg r hr
  have he := Nat.le_of_dvd (by decide : 0 < 24) hg
  let k := g-r
  have hk : k ≤ 24 := (Nat.sub_le _ _).trans he
  have hc := tested (h (a*2^k)) hg
  rw [scanned _ he,size_digit,turn_size _ _ hk] at hc
  apply le_trans _ hc
  apply card_le_card_of_injOn (turn k)
  · intro j hj
    obtain ⟨hj',hm⟩ := mem_filter.mp hj
    have hp := (mem_Icc.mp (mem_filter.mp hj').1).1
    have h1 : j+k ≡ r+k [MOD g] := hm.add_right k
    rw [show r+k=g from Nat.add_sub_of_le hr.le] at h1
    exact mem_filter.mpr ⟨turn_mem k hj', ((wrap_congr (by omega) 24).of_dvd hg).trans
      (h1.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl g)))⟩
  · exact (turn_inj a k).mono (filter_subset _ _)

end K3.Seed
end

section
/-! All 23205 initial residues, in consecutive blocks. -/
open Finset K3.Vector
namespace K3.Seed

set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

theorem block_success (i : ℕ) (hi : i < 17) :
    register (1365*i) 1365 = tally i := by
  interval_cases i <;> decide +kernel

theorem tally_eq : pack 1 tally 17 = pack 65536 multiplicity 25 := by decide +kernel

theorem tally_small : pack 65536 multiplicity 25 < 65536^25 := by decide +kernel

theorem tally_bound (i : ℕ) (hi : i < 25) : multiplicity i < 65536 := by
  interval_cases i <;> decide +kernel

end K3.Seed
end

/-! Decoding the enumeration. The numerical test checks exactly
the cardinalities and upper bounds used by the deletion argument. -/
noncomputable section
open Finset K3.Vector
open scoped Classical
namespace K3.Seed

def contribution (a : ℕ) := recordSize (scan a 24)

theorem register_sum (a n : ℕ) :
    register a n = ∑ j ∈ range n, contribution (a+j) := by
  induction n with
  | zero => simp [register]
  | succ n ih => rw [register,ih,sum_range_succ];rfl

theorem register_blocks (n : ℕ) (h : n ≤ 17) :
    ∑ a ∈ range (1365*n), contribution a = pack 1 tally n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih (by omega),← register_sum,
      block_success n h,pack,one_pow,mul_one]

theorem register_exact :
    ∑ a : ZMod initial, contribution a.val = pack 65536 multiplicity 25 := by
  rw [← tally_eq,← register_blocks 17 le_rfl]
  apply sum_bij (fun a _ => a.val)
  · intro a _
    exact mem_range.mpr (ZMod.val_lt a)
  · exact fun a _ b _ h => ZMod.val_injective _ h
  · intro b hb
    exact ⟨b,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hb)⟩
  · exact fun _ _ => rfl

theorem checks (a : ZMod initial) : accepted (scan a.val 24) = true := by
  have h : contribution a.val ≤ pack 65536 multiplicity 25 := by
    rw [← register_exact]
    exact single_le_sum (f:=fun b : ZMod initial => contribution b.val)
      (fun _ _ => Nat.zero_le _) (mem_univ a)
  by_contra hn
  rw [contribution,recordSize,ite_eq_right hn] at h
  exact Nat.not_le.mpr tally_small h

theorem sizes :
    pack 65536 (fun i => (group i).card) 25 = pack 65536 multiplicity 25 := by
  have hr : ∀ a ∈ (univ : Finset (ZMod initial)), size a ∈ range 25 :=
    fun a _ => mem_range.mpr (Nat.lt_succ_of_le (size_le a))
  rw [← register_exact,← Vector.sum_eq,← sum_fiberwise_of_maps_to (g:=size) hr]
  apply sum_congr rfl
  intro i _
  have h : ∑ a ∈ group i, contribution a.val = ∑ _a ∈ group i, (65536:ℕ)^i := by
    refine sum_congr rfl fun a ha => ?_
    rw [contribution,recordSize,ite_eq_left (checks a),size_digit,(mem_filter.mp ha).2]
  exact (h.trans (by rw [sum_const,smul_eq_mul])).symm

theorem enumeration : Profile := by
  refine ⟨fun i hi => ?_,loads_of_accepted checks⟩
  have hh (j : ℕ) (_ : j < 25) : (group j).card < 65536 := by
    apply (card_filter_le _ _).trans_lt
    rw [card_univ,ZMod.card]
    decide
  exact (Vector.extract (Nat.lt_succ_of_le hi) hh).symm.trans
    ((congrArg (digit 65536 i) sizes).trans
      (Vector.extract (Nat.lt_succ_of_le hi) tally_bound))

end K3.Seed
end
