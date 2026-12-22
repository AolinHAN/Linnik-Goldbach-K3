import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part005

/-! # Completion with a fixed prime class

An interval estimate at modulus dQ applies twice. Averaging the second
target over all units modulo d recovers the correct centering, even on
products having a common factor with the modulus. -/

noncomputable section
open Finset Goldbach.Dyadic2k.HighModulus
open scoped Classical
namespace K3.Distribution

variable {d Q a J : ℕ}

private theorem unit_class {x y q : ℕ} (he : x ≡ y [MOD q]) (hy : y.Coprime q) :
    x.Coprime q := by
  rw [← ZMod.isUnit_iff_coprime, (ZMod.natCast_eq_natCast_iff _ _ _).mpr he]
  exact (ZMod.isUnit_iff_coprime _ _).mpr hy

theorem unit_sum (d : ℕ) [NeZero d] (n : ℕ) :
    ∑ u : (ZMod d)ˣ, (if (n:ZMod d) = u then (1:ℝ) else 0) =
      if n.Coprime d then 1 else 0 := by
  by_cases h : n.Coprime d
  · rw [ite_eq_left h, ← ZMod.coe_unitOfCoprime n h]
    simp only [Units.val_inj, sum_ite_eq, mem_univ, ite_true]
  · have hne (u : (ZMod d)ˣ) : (n:ZMod d) ≠ ↑u := by
      intro hu
      exact h ((ZMod.isUnit_iff_coprime _ _).mp (hu.symm ▸ u.isUnit))
    simp [hne,h]

private def target (h : d.Coprime Q) (a : ℕ) (u : (ZMod d)ˣ) :=
  (Nat.chineseRemainder h (u : ZMod d).val a).val

private theorem target_coprime [NeZero d] (h : d.Coprime Q) (ha : a.Coprime Q)
    (u : (ZMod d)ˣ) : (target h a u).Coprime (d*Q) := by
  obtain ⟨h₁,h₂⟩ := (Nat.chineseRemainder h (u : ZMod d).val a).property
  have hu : (u : ZMod d).val.Coprime d := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact u.isUnit
  exact Nat.coprime_mul_iff_right.mpr ⟨unit_class h₁ hu, unit_class h₂ ha⟩

private theorem hit [NeZero d] (h : d.Coprime Q) (a n : ℕ) (u : (ZMod d)ˣ) :
    n % (d*Q) = target h a u % (d*Q) ↔ n % Q = a % Q ∧ (n:ZMod d) = u := by
  obtain ⟨h₁,h₂⟩ := (Nat.chineseRemainder h (u : ZMod d).val a).property
  change n ≡ target h a u [MOD d*Q] ↔ n ≡ a [MOD Q] ∧ _
  rw [← Nat.modEq_and_modEq_iff_modEq_mul h, and_comm]
  exact and_congr ⟨fun e => e.trans h₂, fun e => e.trans h₂.symm⟩
    ⟨fun e => ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (e.trans h₁)).trans
      (ZMod.natCast_zmod_val _), fun e =>
        ((ZMod.natCast_eq_natCast_iff _ _ _).mp (e.trans (ZMod.natCast_zmod_val _).symm)).trans h₁.symm⟩

private theorem joint_identity [NeZero d] (h : d.Coprime Q) (a n : ℕ) (hj : J.Coprime d) :
    (if n%Q = a%Q then hbKernel J d n else 0) =
      hbKernel (target h a (ZMod.unitOfCoprime J hj)) (d*Q) n -
      (∑ u : (ZMod d)ˣ, hbKernel (target h a u) (d*Q) n) / (d.totient:ℝ) := by
  have hp : (d.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  have hv : (∑ u : (ZMod d)ˣ, if n % (d*Q) = target h a u % (d*Q) then (1:ℝ) else 0) =
      if n%Q = a%Q then (if n.Coprime d then 1 else 0) else 0 := by
    simp only [hit,ite_and]
    rw [← unit_sum d n]
    split <;> simp
  simp only [hbKernel,sum_sub_distrib,hv,sum_const,card_univ,ZMod.card_units_eq_totient,
    nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hp]
  have he : (n:ZMod d) = (ZMod.unitOfCoprime J hj : ZMod d) ↔ n%d = J%d := by
    rw [ZMod.coe_unitOfCoprime]; exact ZMod.natCast_eq_natCast_iff n J d
  simp only [hit,he,ite_and]
  split_ifs <;> ring

theorem joint_modulus (hd : 0 < d) (h : d.Coprime Q) (ha : a.Coprime Q)
    (hj : J.Coprime d) (I : Finset ℕ) (w : ℕ → ℝ) (B : ℝ)
    (hb : ∀ b : ℕ, b.Coprime (d*Q) → |∑ n ∈ I, w n * hbKernel b (d*Q) n| ≤ B) :
    |∑ n ∈ I, (if n%Q = a%Q then w n else 0) * hbKernel J d n| ≤ 2*B := by
  let : NeZero d := ⟨hd.ne'⟩
  let F (u : (ZMod d)ˣ) := ∑ n ∈ I, w n * hbKernel (target h a u) (d*Q) n
  have hu (u : (ZMod d)ˣ) : |F u| ≤ B := hb _ (target_coprime h ha u)
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hm : |(∑ u, F u)/(d.totient:ℝ)| ≤ B := by
    rw [abs_div,abs_of_pos hφ,div_le_iff₀' hφ]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun u _ => hu u)).trans_eq ?_)
    rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
  have eq (n : ℕ) : (if n%Q = a%Q then w n else 0) * hbKernel J d n =
      w n * (if n%Q = a%Q then hbKernel J d n else 0) := by split <;> simp
  simp_rw [eq,joint_identity h a _ hj,mul_sub,← mul_div_assoc,mul_sum]
  rw [sum_sub_distrib,←sum_div,sum_comm (s:=I) (t:=univ),two_mul]
  exact (abs_sub ..).trans (add_le_add (hu _) hm)

end K3.Distribution
end
