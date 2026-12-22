import K3.Sieve.LinearSieve
import K3.Reduction
import Mathlib.Analysis.Calculus.MeanValue

/-! Upper polynomials for the two delay equations in Appendix D.
Coefficients are listed in ascending order in x = j + 1 - s. -/
noncomputable section
namespace K3.Pair.Chart

def value : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => a + x * value p x

def times (k : ℤ) (p : List ℤ) := p.map (k * ·)

def add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a+b) :: add p q

def indices (k : ℕ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (k * a) :: indices (k+1) p

def diff (p : List ℤ) := indices 1 p.tail

theorem value_times (k : ℤ) (p : List ℤ) (x : ℝ) :
    value (times k p) x = k * value p x := by
  unfold times
  induction p with
  | nil => simp [value]
  | cons a p ih =>
    rw [List.map_cons,value,ih,value,Int.cast_mul]
    ring

theorem value_add (p q : List ℤ) (x : ℝ) :
    value (add p q) x = value p x + value q x := by
  induction p generalizing q with
  | nil => simp [add,value]
  | cons a p ih =>
    cases q with
    | nil => simp [add,value]
    | cons b q =>
      rw [add,value,ih,value,value,Int.cast_add]
      ring

theorem value_one (p : List ℤ) : value p 1 = p.sum := by
  induction p with
  | nil => simp [value]
  | cons a p ih => rw [value,one_mul,ih,List.sum_cons,Int.cast_add]

theorem value_zero (p : List ℤ) : value p 0 = p.headD 0 := by
  cases p <;> simp [value]

theorem indices_succ (p : List ℤ) (k : ℕ) (x : ℝ) :
    value (indices (k+1) p) x = value p x + value (indices k p) x := by
  induction p generalizing k with
  | nil => simp [indices,value]
  | cons a p ih =>
    simp only [indices,value]
    rw [ih (k+1)]
    push_cast
    ring

theorem value_deriv (p : List ℤ) (x : ℝ) :
    HasDerivAt (value p) (value (diff p) x) x := by
  induction p with
  | nil => simpa [value,diff,indices] using hasDerivAt_const x (0:ℝ)
  | cons a p ih =>
    have h : value (indices 1 p) x = value p x + x*value (diff p) x := by
      rw [indices_succ p 0]
      cases p <;> simp [diff,value,indices]
    have hv : value (a :: p) = fun t => (a:ℝ) + t * value p t := by ext; rw [value]
    rw [hv,show diff (a::p) = indices 1 p from rfl,h]
    simpa only [one_mul] using ((hasDerivAt_id' x).fun_mul ih).const_add (a:ℝ)

/-- Nonnegative partial sums of the coefficients. -/
def check : ℤ → List ℤ → Bool
  | _, [] => true
  | k, a :: p => decide (0 ≤ k+a) && check (k+a) p

theorem check_bound {p : List ℤ} {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    {k : ℤ} (hk : 0 ≤ k) (h : check k p) : 0 ≤ (k:ℝ) + value p x := by
  induction p generalizing k with
  | nil => simpa [value] using (Int.cast_nonneg hk : (0:ℝ) ≤ k)
  | cons a p ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
    have hb := mul_nonneg hx (ih h.1 h.2)
    have ha := mul_nonneg (sub_nonneg.mpr hx') (Int.cast_nonneg (R:=ℝ) h.1)
    rw [value]
    push_cast at ha hb
    linarith only [ha,hb]

def step (j : ℕ) (p q : List ℤ) :=
  check 0 (add (0::diff p) (add (times (-(j:ℤ)) (diff p)) (times (-1) q)))

theorem step_bound {j : ℕ} {p q : List ℤ} {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (h : step j p q) : value q x ≤ -((j:ℝ)-x)*value (diff p) x := by
  have hs := check_bound hx hx' (by decide : (0:ℤ) ≤ 0) h
  rw [value_add,value,value_add,value_times,value_times] at hs
  push_cast at hs
  linarith only [hs]

end K3.Pair.Chart

namespace K3.Pair.Chart

def scale : ℝ := 1000000000000
def target (b : Bool) (s : ℝ) := scale/2 * (s * profile b s)
def Good (j : ℕ) (b : Bool) (p : List ℤ) : Prop :=
  ∀ s : ℝ, (j:ℝ) ≤ s → s ≤ (j:ℝ)+1 → target b s ≤ value p (j+1-s)

theorem target_cont (b : Bool) : Continuous (target b) :=
  continuous_const.mul (continuous_id.mul (profile_cont _))

theorem target_deriv {s : ℝ} (hs : 2 < s) (b : Bool) :
    HasDerivAt (target b) (scale/2 * profile (!b) (s-1)) s :=
  (profile_derivative b hs).const_mul _

theorem lift {j : ℕ} {b : Bool} {p q : List ℤ}
    (hj : 2 ≤ j) (h : step j p q)
    (ht : target b j ≤ p.sum)
    (hprev : ∀ t : ℝ, ↑j-1 ≤ t → t ≤ j → target (!b) t ≤ value q (j-t)) :
    Good j b p := by
  let G := fun s : ℝ => value p (j+1-s)-target b s
  let A := fun s : ℝ => -(value (diff p) (j+1-s)) - scale/2 * profile (!b) (s-1)
  have hc : Continuous G :=
    ((show Continuous (value p) from continuous_iff_continuousAt.mpr
      (fun x => (value_deriv p x).continuousAt)).comp (continuous_const.sub continuous_id)).sub
        (target_cont b)
  have h2 : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hd (s : ℝ) (hs : s ∈ Set.Ioo (j:ℝ) (j+1)) : HasDerivAt G (A s) s := by
    have ht' := (value_deriv p (j+1-s)).comp s ((hasDerivAt_id' s).const_sub (j+1:ℝ))
    simpa only [Function.comp_def,mul_neg,mul_one] using
      ht'.fun_sub (target_deriv (h2.trans_lt hs.1) b)
  have hm : MonotoneOn G (Set.Icc (j:ℝ) (j+1)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=A) (convex_Icc ..) hc.continuousOn
    · rw [interior_Icc]
      exact fun s hs => (hd s hs).hasDerivWithinAt
    rw [interior_Icc]
    intro s hs
    have h0 : 0 < s-1 := by linarith [hs.1]
    have h1 := hprev (s-1) (by linarith [hs.1]) (by linarith [hs.2])
    rw [show (j:ℝ)-(s-1) = j+1-s by ring] at h1
    have h3 := step_bound (x:=(j:ℝ)+1-s) (by linarith [hs.2]) (by linarith [hs.1]) h
    unfold A
    unfold target at h1
    apply (mul_nonneg_iff_of_pos_left h0).mp
    linarith only [h1,h3]
  intro s hs hs'
  have h0 : 0 ≤ G j := by
    unfold G
    rw [add_sub_cancel_left,value_one,sub_nonneg]
    exact ht
  exact sub_nonneg.mp (h0.trans (hm ⟨le_rfl, by linarith⟩ ⟨hs,hs'⟩ hs))

def scaled (x y : ℤ) : List ℤ → ℤ
  | [] => 0
  | c::p => c*y^(p.length+1)+x*scaled x y p

theorem scaled_value (x y : ℤ) (p : List ℤ) (hy : 0 < y) :
    (scaled x y p:ℝ) = value p ((x:ℝ)/y) * (y:ℝ)^p.length := by
  have h : (y:ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  induction p with
  | nil => simp [scaled,value]
  | cons a p ih =>
    rw [scaled,value,List.length_cons]
    push_cast
    rw [ih,pow_succ]
    field_simp

end K3.Pair.Chart
