import K3.LocalFactors.InitialMean
import K3.LocalFactors.PrimeCertificates
import Mathlib.Tactic.Eval

/-! # The integer tests for the backward recursion -/

/-! Interpolation across a group of primes with the same displacement.
The elapsed parameter is the sum of the rounded reciprocal primes. -/
noncomputable section
namespace K3.Grid

def blend (v w : Row) (t : ℝ) : Row := fun j => mix t (v j) (w j)

def charge (z : Row) (l j k : ℕ) :=
  4 * (max k l:ℕ) * lag z l k + correction z l j

def Funds (G l : ℕ) (u b : ℝ) (v w z : Row) : Prop :=
  ∀ j < G, ∀ k, (k=j ∨ k=j+1) → b*charge z l j k ≤ 4*l*u*(w k-v k)

variable {v w z : Row} {t u b : ℝ} {G l p : ℕ}

theorem blend_zero (v w : Row) : blend v w 0 = v := by
  funext j
  simp [blend,mix]

theorem blend_one (v w : Row) : blend v w 1 = w := by
  funext j
  simp [blend,mix]

theorem blend_convex (hv : convex G v) (hw : convex G w) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    convex G (blend v w t) := by
  intro i hi
  unfold blend mix
  linarith only [mul_le_mul_of_nonneg_left (hv i hi) (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left (hw i hi) ht]

theorem lag_blend (v w : Row) (l k : ℕ) (t : ℝ) :
    lag (blend v w t) l k = mix t (lag v l k) (lag w l k) := by
  unfold lag blend mix
  ring

theorem charge_blend (v w : Row) (l j k : ℕ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    charge (blend v w t) l j k ≤ mix t (charge v l j k) (charge w l j k) := by
  have h : correction (blend v w t) l j ≤ mix t (correction v l j) (correction w l j) := by
    unfold correction
    split
    · simp [mix]
    simp only [lag_blend,mix]
    apply max_le
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (le_max_left _ _))
        (mul_nonneg ht (le_max_left _ _))
    · linarith only [mul_le_mul_of_nonneg_left (le_max_right (0:ℝ)
        (lag v l j-lag v l (j+1))) (sub_nonneg.mpr ht'),
        mul_le_mul_of_nonneg_left (le_max_right (0:ℝ)
        (lag w l j-lag w l (j+1))) ht]
  simp only [charge,lag_blend,mix] at *
  linarith only [h]

theorem Funds.blended (hv : Funds G l u b v w v) (hw : Funds G l u b v w w)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Funds G l u b v w (blend v w t) := by
  intro j hj k hk
  apply (mul_le_mul_of_nonneg_left (charge_blend v w l j k ht ht') hb).trans
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left (hv j hj k hk) (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left (hw j hj k hk) ht]

end K3.Grid

namespace K3.Grid

variable {v w : Row} {u b t d : ℝ} {G l p : ℕ}

theorem group_step (hl : 0 < l) (hb : 0 < b) (hd : 0 ≤ d) (hu : u ≤ p*d)
    (ht : 0 ≤ t) (he : t+d ≤ b) (hv : convex G v) (hw : convex G w)
    (hle : ∀ k ≤ G, v k ≤ w k)
    (hf : Funds G l u b v w v) (hg : t=0 ∨ Funds G l u b v w w) :
    Step G p l (blend v w (t/b)) (blend v w ((t+d)/b)) := by
  have ht' : t/b ≤ 1 := (div_le_one hb).mpr (by linarith)
  have hp := div_nonneg ht hb.le
  have hfund : Funds G l u b v w (blend v w (t/b)) := by
    rcases hg with rfl|h
    · rwa [zero_div,blend_zero]
    · exact hf.blended h hb.le hp ht'
  have h (j : ℕ) (hj : j < G) (k : ℕ) (hk : k=j ∨ k=j+1) :
      4*endpoint p l (blend v w (t/b)) k + correction (blend v w (t/b)) l j ≤
        4*p*(l:ℝ)*blend v w ((t+d)/b) k := by
    have h1 := hfund j hj k hk
    have h2 := mul_le_mul_of_nonneg_right hu
      (mul_nonneg (show 0 ≤ (4:ℝ)*l by positivity)
        (sub_nonneg.mpr (hle k (by omega))))
    have h3 : b*(blend v w ((t+d)/b) k - blend v w (t/b) k) = d*(w k-v k) := by
      unfold blend mix
      field_simp
      ring
    apply (mul_le_mul_iff_right₀ hb).mp
    unfold charge at h1
    unfold endpoint
    linarith only [h1,h2,congrArg (fun x => (4:ℝ)*p*l*x) h3]
  exact ⟨hl,blend_convex hv hw (div_nonneg (add_nonneg ht hd) hb.le)
    ((div_le_one hb).mpr he),blend_convex hv hw hp ht',
    fun j hj => h j hj _ (Or.inl rfl), fun j hj => h j hj _ (Or.inr rfl)⟩

end K3.Grid
end

/-! A group of equal-width deletions is checked by its endpoint
rows. The underlying sequence of one-prime steps is unchanged. -/
noncomputable section
open K3.Grid
namespace K3.Seed

def reciprocal (p : ℕ) := (units + (p-1)) / p

def mass : List Entry → ℕ
  | [] => 0
  | e :: es => reciprocal e.1 + mass es

def modulus : List Entry → ℕ
  | [] => 1
  | e :: es => modulus es * e.1

def fits (I l : ℕ) (e : Entry) :=
  let g := Nat.gcd 24 e.2.1
  correct e && decide (256*g*cap I g ≤ l*e.2.1*I)

theorem reciprocal_bound {p : ℕ} (hp : p.Prime) :
    (units:ℝ) ≤ p*(reciprocal p:ℝ) := by
  have h := Nat.mod_lt (units+(p-1)) hp.pos
  have he := Nat.mod_add_div (units+(p-1)) p
  have h' : units ≤ p*((units+(p-1))/p) := by omega
  exact_mod_cast h'

theorem run_aux {I l b : ℕ} {v w : Row} (hl : 0 < l) (hb : 0 < b)
    (hv : convex 256 v) (hw : convex 256 w) (hle : ∀ k ≤ 256, v k ≤ w k)
    (hf : Funds 256 l units b v w v) (ps : List Entry)
    (hps : ps.all (fits I l) = true) (m r : ℕ) (ht : r + mass ps = b)
    (hg : (r=0 ∧ ps.length ≤ 1) ∨ Funds 256 l units b v w w)
    (hsq : Squarefree (m*modulus ps))
    (h : Chain 256 24 I base (cap I) (m*modulus ps) (blend v w ((r:ℝ)/b))) :
    Chain 256 24 I base (cap I) m w := by
  induction ps generalizing m r with
  | nil =>
    rw [mass,add_zero] at ht
    rwa [modulus,mul_one,ht,div_self (by positivity),blend_one] at h
  | cons e es ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hps
    have hc := Bool.and_eq_true _ _ |>.mp hps.1
    obtain ⟨hp,ho,hk⟩ := correct_spec e hc.1
    have hwidth : widthOK 256 24 I (cap I) (period e.1) l := by
      rw [hk]
      unfold widthOK
      exact of_decide_eq_true hc.2
    simp only [modulus,← mul_assoc] at hsq h
    obtain ⟨hcop,hsq',_⟩ := Nat.squarefree_mul_iff.mp hsq
    rw [mass,← add_assoc] at ht
    have ht' : (r:ℝ) + reciprocal e.1 ≤ b := by
      exact_mod_cast (Nat.le.intro ht)
    have hstep := group_step hl (Nat.cast_pos.mpr hb) (Nat.cast_nonneg _)
      (reciprocal_bound hp) (Nat.cast_nonneg r) ht' hv hw hle hf
      (hg.imp_left fun h0 => by exact_mod_cast h0.1)
    have hnext := Chain.step hp ho hcop hwidth hstep h
    rcases es with _|⟨a,es⟩
    · rw [mass,add_zero] at ht
      rwa [modulus,mul_one,← Nat.cast_add,ht,div_self (by positivity),blend_one] at hnext
    · have hlast : Funds 256 l units b v w w :=
        hg.resolve_left (by simp)
      rw [← Nat.cast_add] at hnext
      exact ih hps.2 m _ ht (Or.inr hlast) hsq' hnext

end K3.Seed
end

section
/-! Natural-number endpoint tests. Each abscissa is a mesh index
and each ordinate occupies a 56-bit field. -/
open K3.Grid
namespace K3.Seed

def below (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => below f n && f n

theorem below_ok {f : ℕ → Bool} {n : ℕ} (h : below f n = true) (i : ℕ) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [below,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h'
    · exact h.2
    · exact ih h.1 h'

def height (v j : ℕ) := (v >>> (56*j)) % (2^56)

def shape (v : ℕ) := below (fun j =>
  height v (j+1) ≤ height v j &&
  (j==255 || 2*height v (j+1) ≤ height v j + height v (j+2))) 256

def gap (v l j : ℕ) := height v (j-l) - height v j

def adj (v l j : ℕ) := if j < l then 0 else gap v l j - gap v l (j+1)

def reserve (v l j : ℕ) :=
  max (if j==256 then 0 else adj v l j) (if j==0 then 0 else adj v l (j-1))

def increasing (v w : ℕ) :=
  below (fun j => decide (height v j ≤ height w j)) 257

def payment (l b v w z : ℕ) :=
  below (fun j => decide
    (4*l*units*height v j + b*(4*max j l*gap z l j + reserve z l j) ≤
      4*l*units*height w j)) 257

noncomputable def curve (v : ℕ) : Row := fun j => (height v j : ℝ)/units

variable {v w z l b j k : ℕ}

theorem units_pos : 0 < (units:ℝ) := by norm_num [units]

theorem shape_mono (h : shape v = true) {m n : ℕ} (hm : m ≤ n) (hn : n ≤ 256) :
    height v n ≤ height v m := by
  induction n,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    have ht := (Bool.and_eq_true _ _).mp (below_ok h n hn)
    exact (of_decide_eq_true ht.1).trans (ih (by omega))

theorem shape_convex (h : shape v = true) : convex 256 (curve v) := by
  intro j hj
  have ht := (Bool.and_eq_true _ _).mp (below_ok h j (by omega))
  have h1 : 2*height v (j+1) ≤ height v j + height v (j+2) := by
    have hn : j ≠ 255 := by omega
    simpa only [beq_iff_eq,hn,Bool.or_eq_true,false_or,decide_eq_true_eq] using ht.2
  rw [curve,curve,curve,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h1) units_pos.le

theorem increasing_spec (h : increasing v w = true) (j : ℕ) (hj : j ≤ 256) :
    curve v j ≤ curve w j := by
  have ht : height v j ≤ height w j := of_decide_eq_true (below_ok h j (by omega))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) units_pos.le

theorem lag_eq (h : shape z = true) (hj : j ≤ 256) :
    lag (curve z) l j = (gap z l j:ℝ)/units := by
  rw [lag,curve,curve,gap,Nat.cast_sub (shape_mono h (Nat.sub_le _ _) hj),sub_div]

theorem reserve_ge (hj : j < 256) (hk : k=j ∨ k=j+1) :
    adj z l j ≤ reserve z l k := by
  rcases hk with rfl|rfl
  · apply le_trans _ (le_max_left _ _)
    simp [show k ≠ 256 by omega]
  · apply le_trans _ (le_max_right _ _)
    simp

theorem correction_le (h : shape z = true) (hj : j < 256) (hk : k=j ∨ k=j+1) :
    Grid.correction (curve z) l j ≤ (reserve z l k : ℝ)/units := by
  apply le_trans _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr (reserve_ge hj hk)) units_pos.le)
  rw [Grid.correction,adj]
  split
  · simp
  rw [lag_eq h hj.le,lag_eq h hj,← sub_div]
  exact max_le (div_nonneg (Nat.cast_nonneg _) units_pos.le)
    (div_le_div_of_nonneg_right (by
      have : gap z l j ≤ gap z l j - gap z l (j+1) + gap z l (j+1) := by omega
      exact sub_le_iff_le_add.mpr (by exact_mod_cast this)) units_pos.le)

end K3.Seed

namespace K3.Seed

variable {v w z l b : ℕ}

theorem payment_spec (hz : shape z = true) (h : payment l b v w z = true) :
    Funds 256 l units b (curve v) (curve w) (curve z) := by
  intro j hj k hk
  have h1 : 4*l*units*height v k + b*(4*max k l*gap z l k + reserve z l k) ≤
      4*l*units*height w k := of_decide_eq_true (below_ok h k (by omega))
  have h2 : 4*(l:ℝ)*units*height v k + b*(4*(max k l:ℕ)*gap z l k + reserve z l k) ≤
      4*(l:ℝ)*units*height w k := by exact_mod_cast h1
  rw [charge,lag_eq hz (by omega)]
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (correction_le hz hj hk)) (Nat.cast_nonneg b)).trans
  unfold curve
  rw [← mul_div_assoc,← add_div,← mul_div_assoc,← sub_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ units_pos.le
  linarith only [h2]

def endTest (I v : ℕ) :=
  below (fun j => decide
    (units*units*24*256 ≤ height v j * (3465*(units/100000)*24*256+9639*(units/1000)*I*j))) 257

theorem end_spec {I : ℕ} (hv : shape v = true) (h : endTest I v = true)
    (hκ : 9.639 ≤ kappa base) : Terminal 256 0.03465 (finalSlope 256 24 I base) (curve v) := by
  have hp : 0 < kappa base := kappa_pos _
  refine ⟨by norm_num,by unfold finalSlope;positivity,shape_convex hv,?_⟩
  intro j hj
  have ht : units*units*24*256 ≤ height v j *
      (3465*(units/100000)*24*256+9639*(units/1000)*I*j) :=
    of_decide_eq_true (below_ok h j (by omega))
  have h' : (61440000000000000000000000000000:ℝ) ≤
      height v j * (21288960000000000+963900000000000*(I:ℝ)*j) := by
    norm_num [units] at ht
    exact_mod_cast ht
  rw [curve,finalSlope]
  push_cast
  norm_num [units]
  linarith only [h',mul_le_mul_of_nonneg_right hκ
    (by positivity : 0 ≤ (height v j:ℝ)*I*j)]

end K3.Seed
end

section
/-! The certificate is traversed in reverse order of insertion.
A witness consists of the initial polygon and a list of groups.
Each group records the common width, the next polygon and its primes. -/
open K3.Grid
namespace K3.Seed

abbrev Batch := ℕ × ℕ × List Entry
abbrev Witness := ℕ × List Batch

def approve (I v : ℕ) (s : Batch) :=
  let (l,w,ps) := s
  let b := mass ps
  0 < l && 0 < b && ps.all (fits I l) && shape w && increasing v w &&
    payment l b v w v && (ps.length ≤ 1 || payment l b v w w)

def batches : List Batch → ℕ
  | [] => 1
  | s::ss => batches ss * modulus s.2.2

def advance (I v : ℕ) : List Batch → Bool
  | [] => decide (height v 256 ≤ upper I)
  | s::ss => approve I v s && advance I s.2.1 ss

def rowTest (I : ℕ) (a : Witness) :=
  initial * batches a.2 == baseValue && shape a.1 && endTest I a.1 && advance I a.1 a.2

noncomputable section
variable {I m v : ℕ}

theorem approve_spec {s : Batch} (hv : shape v = true) (ha : approve I v s = true)
    (hsq : Squarefree (m * modulus s.2.2))
    (h : Chain 256 24 I base (cap I) (m * modulus s.2.2) (curve v)) :
    shape s.2.1 = true ∧ Chain 256 24 I base (cap I) m (curve s.2.1) := by
  obtain ⟨l,w,ps⟩ := s
  simp only [approve,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ha
  obtain ⟨⟨⟨⟨⟨⟨hl,hb⟩,hp⟩,hw⟩,hi⟩,hf⟩,hg⟩ := ha
  refine ⟨hw,run_aux hl hb (shape_convex hv) (shape_convex hw) (increasing_spec hi)
    (payment_spec hv hf) ps hp m 0 (zero_add _) ?_ hsq ?_⟩
  · exact hg.imp (fun h => ⟨rfl,h⟩) (payment_spec hw)
  · simpa only [Nat.cast_zero,zero_div,blend_zero] using h

theorem advance_spec (ss : List Batch) (hv : shape v = true) (ha : advance I v ss = true)
    (hsq : Squarefree (initial * batches ss))
    (h : Chain 256 24 I base (cap I) (initial * batches ss) (curve v)) :
    ∃ z, Chain 256 24 I base (cap I) initial z ∧ z 256 ≤ (upper I:ℝ)/units := by
  induction ss generalizing v with
  | nil =>
    rw [batches,mul_one] at h
    have hh : height v 256 ≤ upper I := of_decide_eq_true ha
    exact ⟨curve v,h,div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) units_pos.le⟩
  | cons s ss ih =>
    rw [advance,Bool.and_eq_true] at ha
    rw [batches,← mul_assoc] at hsq h
    obtain ⟨hw,ht⟩ := approve_spec hv ha.1 hsq h
    exact ih hw ha.2 (Nat.squarefree_mul_iff.mp hsq).2.1 ht

theorem rowTest_spec (a : Witness) (hi : 0 < I) (ha : rowTest I a = true) :
    ∃ z, Chain 256 24 I base (cap I) initial z ∧ z (start 256 I) ≤ (upper I:ℝ)/units := by
  simp only [rowTest,Bool.and_eq_true,beq_iff_eq] at ha
  obtain ⟨⟨⟨hm,hv⟩,he⟩,hr⟩ := ha
  rw [value_exact,exact_base.1] at hm
  have h0 : Chain 256 24 I base (cap I) base (curve a.1) := .last (end_spec hv he kappa_lower)
  rw [start,ite_eq_right hi.ne']
  apply advance_spec a.2 hv hr
  · rw [hm]
    exact squarefree_primorial _
  · rw [hm]
    exact h0

end
end K3.Seed
end

section
/-! Construction of candidate prime data. The test for each entry
is independent of the method used to find it. -/
namespace K3.Seed

def makeEntry (p : ℕ) : Entry :=
  let k := (p-1).primeFactorsList.foldl
    (fun e q => if e % q == 0 && exactPower p (e / q) then e / q else e) (p-1)
  (p,k,k.primeFactorsList)

def sieveList (n : ℕ) : List Entry :=
  ((List.range (n+1)).filter fun p => 2 < p && smallPrime p && initial % p != 0).map makeEntry

end K3.Seed
end
