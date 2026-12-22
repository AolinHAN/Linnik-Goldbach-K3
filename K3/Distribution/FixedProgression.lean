import K3.Distribution.RestrictedShell
import K3.Distribution.ResidueVariance
import K3.Distribution.BandParameters
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrCenter

/-! # Resolving mn in one reduced class

The short variable is split into classes c. Restrict the long
coefficient by cm ≡ a. Only the short coefficient occurs in the
zero-frequency variance, and it is treated by the CRT inequality. -/

noncomputable section
open Finset Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight keep keep_ne)
open scoped Classical
namespace K3.Pair.Factors

variable {N H M U D c J R A K p k : ℕ} {w : ℝ} {x : MR.Shell} {B α : Weight}

def classes (D : ℕ) := (range D).filter fun c => c.Coprime D
def shortClass (D c : ℕ) := keep fun n => n%D = c%D
def longClass (x : MR.Shell) (c : ℕ) := keep fun m => x.inClass (c*m)

lemma classes_card (D : ℕ) : (classes D).card ≤ D :=
  (card_filter_le ..).trans_eq (card_range D)

lemma keep_abs (P : ℕ → Prop) (F : Weight) (n : ℕ) : |keep P F n| ≤ |F n| := by
  change |if P n then F n else 0| ≤ _
  split
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

theorem class_rect (h : MR.Rect H M U x B α) (c : ℕ) :
    MR.Rect H M U x (longClass x c B) (shortClass x.modulus c α) := by
  have hp := h.phys
  refine ⟨⟨hp.short,hp.order,hp.lower,hp.upper,hp.half,?_,?_,?_,?_,?_,?_⟩,
    h.ml,h.nlo,h.nhi,?_,?_⟩
  · exact fun m hm => hp.left m (keep_ne hm).2
  · exact fun n hn => hp.right n (keep_ne hn).2
  · exact fun n m hn hm => hp.inside n m (keep_ne hn).2 (keep_ne hm).2
  · exact fun n hn => hp.rough n (keep_ne hn).2
  · exact fun m => (keep_abs _ _ _).trans (hp.longWeight m)
  · exact fun n => (keep_abs _ _ _).trans (hp.shortWeight n)
  · exact fun n hn => h.short n (keep_ne hn).2
  · exact fun n => (keep_abs _ _ _).trans (h.bound n)

lemma split_term (hp : 0 < x.modulus) (ha : x.residue.Coprime x.modulus) (n m : ℕ) :
    (if x.inClass (n*m) then α n * B m else 0) =
      ∑ c ∈ classes x.modulus, shortClass x.modulus c α n * longClass x c B m := by
  have hm : x.inClass ((n % x.modulus)*m) ↔ x.inClass (n*m) := by
    simp only [MR.Shell.inClass,Nat.mod_mul_mod]
  have hv (c) (hc : c ∈ classes x.modulus) :
      shortClass x.modulus c α n * longClass x c B m =
      if n % x.modulus = c then (if x.inClass (c*m) then α n * B m else 0) else 0 := by
    have he := Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hc).1)
    simp only [shortClass,longClass,keep, ArithmeticFunction.coe_mk,he]
    split_ifs <;> simp
  rw [sum_congr rfl hv,sum_ite_eq,hm]
  by_cases h : x.inClass (n*m)
  · have hprod : (n*m).Coprime x.modulus := by
      have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        (show n*m ≡ x.residue [MOD x.modulus] from h)
      rwa [← ZMod.isUnit_iff_coprime,e,ZMod.isUnit_iff_coprime]
    have hi : n%x.modulus ∈ classes x.modulus := by
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),?_⟩
      rw [Nat.Coprime,←Nat.gcd_rec,Nat.gcd_comm]
      exact (Nat.coprime_mul_iff_left.mp hprod).1
    rw [ite_eq_left hi]
  · simp [h]

theorem split_at_fixed_class (hp : 0 < x.modulus) (ha : x.residue.Coprime x.modulus)
    (H : ℕ) (α B : Weight) :
    MR.action H x (α * B) = ∑ c ∈ classes x.modulus,
      MR.rawAction H x (shortClass x.modulus c α * longClass x c B) := by
  have e (v) : keep x.inClass (α*B) v = ∑ c ∈ classes x.modulus,
      (shortClass x.modulus c α * longClass x c B) v := by
    change (if x.inClass v then (α*B) v else 0) = _
    simp only [ArithmeticFunction.mul_apply]
    rw [sum_comm]
    by_cases hv : x.inClass v
    · rw [ite_eq_left hv]
      refine sum_congr rfl fun z hz => ?_
      rw [← split_term hp ha, (Nat.mem_divisorsAntidiagonal.mp hz).1, ite_eq_left hv]
    · rw [ite_eq_right hv]
      symm
      refine sum_eq_zero fun z hz => ?_
      rw [← split_term hp ha, (Nat.mem_divisorsAntidiagonal.mp hz).1, ite_eq_right hv]
  simp only [MR.action,MR.rawAction,MR.centered,e,sum_mul,mul_sum]
  rw [sum_comm (s:=classes x.modulus)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem class_variance [R6Large H] (hp : 0 < x.modulus) (hs : (x.modulus:ℝ) ≤ power H r6η)
    (hc : c ∈ classes x.modulus) (hb : JointTenth.Variance.Budget 1 p H U α)
    (fit : MR.Params r6η H M U J R A K) {X : Bag}
    (hx : ∀ q ∈ X, q ∈ Ico J (2*J) ∧ q.Coprime x.modulus) :
    MR.Center.BandVariance H U J R p (shortClass x.modulus c α) X := by
  intro r hr
  obtain ⟨h₁,_,h₂⟩ := r4_zero_r_range hr
  have he : (fun n => (shortClass x.modulus c α n:ℂ)) =
      Distribution.select x.modulus c (fun n => (α n:ℂ)) := by
    funext n
    by_cases e : n % x.modulus = c % x.modulus <;> simp [shortClass,Distribution.select,keep,e]
  rw [he]
  apply Distribution.restricted_bdh hp (mem_filter.mp hc).2 hb fit.fit.qp
    (fit_width fit.fit hs) h₁ (h₂.trans fit.scale.cap)
  intro q hq
  have hu := mem_Ico.mp (hx q hq).1
  exact ⟨hu.1,by omega,(hx q hq).2⟩

end K3.Pair.Factors
end
