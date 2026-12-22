import K3.Distribution.ModulusSupport
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrDefs

/-! # Transport of (A.1)–(A.3) to a dyadic interval

There is one level cap and one fixed progression. In particular the
coefficients need only satisfy the norm test of the paper, and are not
required to have a common convolution factorization at every scale. -/

noncomputable section
open Finset Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical
namespace K3.Pair.Factors

variable {H N Q a h k : ℕ} {w : ℝ} {x : MR.Shell}

/-- The data retained when the main variable is localized to a dyadic interval. -/
structure Admissible (w : ℝ) (k H : ℕ) (x : MR.Shell) : Prop where
  positive : 0 < x.modulus
  progress : x.residue.Coprime x.modulus
  parity : Even x.L
  small : (x.modulus:ℝ) ≤ power H r6η
  joint : x.D * x.modulus ≤ power H 0.598
  supported : ∀ d, x.lam d ≠ 0 → d.Coprime x.modulus
  factor : ∃ N : ℕ, Close N H ∧ 1 ≤ logn N ∧
    ∀ (t : ℝ), medium t → ∀ (g : ℕ → ℝ) (C : ℝ), 0 ≤ C →
      BoxEstimate N (x.modulus*x.L) (power N w) t C (fun d => g d) →
      |∑ d ∈ MR.mods H x, x.lam d * g d| ≤ logn N^k * (cap N 12 * C)

/-- A positive integer representing the negative shift for all needed moduli. -/
def negativeShift (H h : ℕ) := (H^10).factorial * (h+1) - h

theorem negativeShift_spec (H h : ℕ) :
    0 < negativeShift H h ∧
    ∀ d, 0 < d → d ≤ H^10 → d ∣ negativeShift H h + h := by
  have ht := Nat.le_mul_of_pos_left (h+1) (Nat.factorial_pos (H^10))
  unfold negativeShift
  refine ⟨by omega, fun d hd he => ?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  exact dvd_mul_of_dvd_left (Nat.dvd_factorial hd he) _

theorem negativeShift_mod (H h d : ℕ) (hd : 0 < d) (he : d ≤ H^10) :
    (negativeShift H h:ℤ) ≡ -(h:ℤ) [ZMOD (d:ℤ)] := by
  rw [Int.modEq_iff_dvd, show -(h:ℤ)-negativeShift H h = -((↑(negativeShift H h+h:ℕ)):ℤ)
    by push_cast; ring, dvd_neg, Int.natCast_dvd_natCast]
  exact (negativeShift_spec H h).2 _ hd he

theorem negativeShift_unit (H h d : ℕ) (hd : 0 < d) (he : d ≤ H^10) :
    (negativeShift H h).Coprime d ↔ h.Coprime d := by
  have e := (ZMod.intCast_eq_intCast_iff _ _ d).mpr (negativeShift_mod H h d hd he)
  push_cast at e
  rw [← ZMod.isUnit_iff_coprime,← ZMod.isUnit_iff_coprime,e]
  exact ⟨fun g => by simpa using g.neg,fun g => g.neg⟩

theorem neg_class {d n : ℕ} (hd : 0 < d) (hh : d ≤ H^10) :
    n % d = negativeShift H h % d ↔ d ∣ n+h := by
  have h0 := Nat.modEq_zero_iff_dvd.mpr ((negativeShift_spec H h).2 d hd hh)
  exact ⟨fun (e : n ≡ negativeShift H h [MOD d]) =>
    Nat.modEq_zero_iff_dvd.mp ((e.add_right h).trans h0),
    fun e => Nat.ModEq.add_right_cancel (Nat.ModEq.refl h)
      ((Nat.modEq_zero_iff_dvd.mpr e).trans h0.symm)⟩

def makeShell (H N Q a h l u : ℕ) (scalarPart : ℂ →ₗ[ℝ] ℝ) (X : Bag) (b : Test) : MR.Shell :=
  ⟨-(h:ℤ),negativeShift H h,l,u,level N,realWeights N (Q*h) scalarPart X b,Q,a⟩

@[simp] theorem shell_L (H N Q a h l u : ℕ) (scalarPart : ℂ →ₗ[ℝ] ℝ) (X : Bag) (b : Test) :
    (makeShell H N Q a h l u scalarPart X b).L = h := by simp [MR.Shell.L,makeShell]

theorem Close.joint_level (hc : Close N H) (hs : (Q:ℝ) ≤ power H r6η) :
    level N * Q ≤ power H 0.598 := by
  have hh := Nat.zero_lt_of_lt hc.large
  have hl : level N ≤ power H (1.0000001 * 0.5979) := by
    rw [power,Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hc.upper (by norm_num)
  exact (mul_le_mul hl hs (by positivity) (power_nonneg _ _)).trans
    ((power_mul hh _ _).le.trans (power_mono hh (by norm_num [r6η])))

theorem Close.shift (hc : Close N H) (hr : PrimeRange N Q a h)
    (ht : lowPoint N ≤ H) (hl : 1 ≤ logn N) : h ≤ H := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  exact hr.small.trans ((div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (pow_pos (zero_lt_one.trans_le hl) 10) (pow_le_pow_right₀ hl (by decide : 10 ≤ 20))).trans ht)

variable {X : Bag} {b : Test} {l u : ℕ} {scalarPart : ℂ →ₗ[ℝ] ℝ}

theorem make_site (hc : Close N H) (hr : PrimeRange N Q a h) (ht : lowPoint N ≤ H)
    (hl : 1 ≤ logn N) (hq : 0 < Q) (hs : (Q:ℝ) ≤ power H r6η)
    (hH : 8 ≤ H) (h₁ : H/4 ≤ l) (h₂ : u ≤ H/2) (h₃ : l < u)
    (hx : Within (Q*h) 0 (power N 0.60) X) (hb : ∀ d ∈ X, ‖b d‖ ≤ cap N 3)
    (hpart : ∀ z, |scalarPart z| ≤ ‖z‖) : MR.Site r6η H (makeShell H N Q a h l u scalarPart X b) := by
  have hn := Nat.zero_lt_of_lt hc.big
  have hh := hc.shift hr ht hl
  have hcap : level N ≤ power H 0.598 :=
    (le_mul_of_one_le_right (power_nonneg _ _) (by exact_mod_cast hq : (1:ℝ) ≤ Q)).trans
      (hc.joint_level hs)
  have hrep := negativeShift_mod H h
  refine ⟨r6_ηpos,by norm_num [r6η],hH,h₁,h₂,h₃,?_,?_,?_,(negativeShift_spec H h).1,
    hrep,?_,Real.one_le_rpow (by exact_mod_cast hn) (by norm_num), hcap,
    hcap.trans ((power_mono (N:=H) (by omega) (by norm_num : (0.598:ℝ) ≤ 1)).trans_eq (power_one H)),?_⟩
  · exact neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr hr.pos.ne')
  · rw [shell_L]
    exact (Nat.cast_le.mpr hh).trans ((power_one H).ge.trans
      (power_mono (by omega) (by norm_num [r6η])))
  · rw [MR.Shell.W,shell_L,sq]
    exact Nat.mul_le_mul (by omega) hh
  · intro d hd he
    rw [shell_L]
    exact negativeShift_unit H h d hd he
  · intro d
    refine ⟨realWeights_bound hl hb hpart d, fun hd => ?_⟩
    by_contra hz
    have e := realWeights_ne (show realWeights N (Q*h) scalarPart X b d ≠ 0 from hz)
    exact hd.elim (hx d e.1).1.ne' (not_lt_of_ge e.2.2.1)

theorem supported_in_mods (hc : Close N H) {d : ℕ} (hd : supportedClass N (Q*h) X d) :
    d ∈ MR.mods H (makeShell H N Q a h l u scalarPart X b) := by
  rw [MR.mods,shell_L]
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (power_nonneg H 0.499)).mpr
    (hc.lower_switch.trans_le hd.2.1), Nat.le_floor hd.2.2.1⟩,
    (Nat.coprime_mul_iff_right.mp hd.2.2.2).2⟩

theorem make_admissible (hc : Close N H) (hr : PrimeRange N Q a h)
    (hl : 1 ≤ logn N) (hq : 0 < Q) (hs : (Q:ℝ) ≤ power H r6η)
    (hx : Within (Q*h) 0 (power N 0.60) X) (hv : Factored N (Q*h) w k (series X b))
    (hpart : ∀ z, |scalarPart z| ≤ ‖z‖) : Admissible w k H (makeShell H N Q a h l u scalarPart X b) := by
  refine ⟨hq,hr.first,by rw [shell_L];exact hr.even,hs,hc.joint_level hs,?_,N,hc,hl,?_⟩
  · intro d hd
    exact (Nat.coprime_mul_iff_right.mp (realWeights_ne
      (show realWeights N (Q*h) scalarPart X b d ≠ 0 from hd)).2.2.2).1
  intro t ht g C hC he
  rw [shell_L] at he
  have hn := Nat.zero_lt_of_lt hc.big
  change |∑ d ∈ MR.mods H (makeShell H N Q a h l u scalarPart X b), realWeights N (Q*h) scalarPart X b d * g d| ≤ _
  rw [project_sum hv hx hn scalarPart _ (fun _ => supported_in_mods hc),abs_div,abs_of_pos
      (zero_lt_one.trans_le (cap_le hl 3))]
  exact (div_le_self (abs_nonneg _) (cap_le hl 3)).trans ((hpart _).trans
    (hv.box_bound hn hl ht hC he))

end K3.Pair.Factors
end
