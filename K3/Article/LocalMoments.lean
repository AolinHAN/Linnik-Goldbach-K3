import K3.LocalFactors.LocalLaw

/-! # The fiberwise form of Lemma 1

Use the normalized indicator of a single residue as the test function
in the conditional first- and second-moment identities. -/

noncomputable section
open Finset
open scoped Classical
namespace K3.LocalMoments

variable {q m Y b : ℕ}

def liftMean [NeZero m] (h : q ∣ m) (f : ZMod q → ℝ) :=
  average m fun z => f (pull h z)

theorem uniform (hb : 2 ≤ b) (hY : b ≤ Y) (f : ZMod (primorialOdd b) → ℝ) :
    liftMean (primorial_dvd hY) f = average (primorialOdd b) f := by
  induction Y, hY using Nat.le_induction with
  | base => simp only [liftMean,pull_self]
  | succ n hbn ih =>
    have hn := hb.trans hbn
    have change_mod {r t : ℕ} [NeZero r] [NeZero t] (he : r=t)
        (hr : primorialOdd b ∣ r) (ht : primorialOdd b ∣ t) :
        liftMean hr f = liftMean ht f := by
      subst t
      rfl
    by_cases hp : (n+1).Prime
    · have he : primorialOdd (n+1) = primorialOdd n * (n+1) := by
        rw [primorial_next n hn,ite_eq_left hp]
      rw [change_mod he _ ((primorial_dvd hbn).trans (dvd_mul_right _ _)),
        liftMean,avg_crt (new_coprime n hp)]
      simp only [pull_crt (primorial_dvd hbn) (new_coprime n hp),avg_const]
      exact ih
    · have he : primorialOdd (n+1) = primorialOdd n := by
        rw [primorial_next n hn,ite_eq_right hp,mul_one]
      rw [change_mod he _ (primorial_dvd hbn)]
      exact ih

def atom (a x : ZMod q) : ℝ := if x=a then q else 0

theorem point [NeZero q] (a : ZMod q) (g : ZMod q → ℝ) :
    average q (fun x => atom a x * g x) = g a := by
  rw [average,sum_eq_single a]
  · simp [atom,NeZero.ne q]
  · intro x _ h
    simp [atom,h]
  · simp

theorem mass [NeZero q] (a : ZMod q) : average q (atom a) = 1 := by
  simpa only [mul_one] using point a (fun _ => 1)

def variance [NeZero m] (hm : q ∣ m) (a : ZMod q) : ℝ :=
  (q:ℝ)/m * ∑ x : ZMod m with pull hm x = a, (density m x - density q a)^2

theorem identity [NeZero m] (hm : q ∣ m) (a : ZMod q) :
    variance hm a =
      moments2 hm (atom a) - 2*density q a*moments1 hm (atom a) +
        density q a^2*liftMean hm (atom a) := by
  rw [moments2,moments1,liftMean,← avg_smul,← avg_smul,← avg_sub,← avg_add]
  rw [variance,sum_filter,mul_sum,average]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : pull hm x = a
  · simp only [atom,h,ite_true]; ring
  · simp [atom,h]

theorem bound (hb : 2 ≤ b) (hY : b ≤ Y) (hc : OrderBound b)
    (a : ZMod (primorialOdd b)) :
    variance (primorial_dvd hY) a ≤ 0.00078 * density (primorialOdd b) a := by
  have ha : ∀ x, 0 ≤ atom a x := fun x => by unfold atom; split <;> positivity
  obtain ⟨h1,h2⟩ := condition_moments hb hY (atom a) ha
  rw [moments1_self,point] at h1
  rw [moments1_self,point,moments2_self,point] at h2
  rw [identity,uniform hb hY,mass,h1]
  linarith only [h2,mul_le_mul_of_nonneg_right (hc Y hY) (density_nonneg _ a)]

end K3.LocalMoments
end
