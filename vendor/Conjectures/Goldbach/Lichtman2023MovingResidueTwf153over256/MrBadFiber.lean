import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPartDefs

/-!
Sharp pair fibers for a signed shift and an arbitrary modulus subset.
The divisor argument adapts RoughSemiprimeJointTenth/MovingResidue.lean
and logtrusoul's Dyadic2kLitHighModulusGhClosure/Part018.lean in
goldbach-proofs (Apache-2.0).
-/
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (Weight)
open scoped Classical
namespace MR.Sharp
variable {ε : ℝ} {H M N Q R A K b m n v r s : ℕ} {x : Shell}
    {B α : Weight} {S : Finset ℕ} {w : Rows}

def shift (x : Shell) (z : ℕ) : ℕ := ((z : ℤ) - x.a).natAbs
def U (H : ℕ) (x : Shell) (m n : ℕ) : ℝ :=
  Real.log H * ((shift x (m*n)).divisors.card : ℝ)^2

theorem U_nonneg (H : ℕ) (x : Shell) (m n : ℕ) : 0 ≤ U H x m n :=
  mul_nonneg (Real.log_natCast_nonneg H) (sq_nonneg _)

theorem shift_pos (hr : Rect H M N x B α) (m : ℕ)
    (hn : n ∈ r5BadNs N α) : 0 < shift x (m*n) := by
  have hu : x.L.Coprime n :=
    Nat.Coprime.of_dvd_left (dvd_mul_left x.L 2) (hr.short n (mem_filter.mp hn).2)
  have h₁ := (mem_Ioc.mp (mem_filter.mp hn).1).1
  have h₂ := hr.phys.short
  have hne : m*n ≠ x.L := by
    intro he
    have hdn : n ∣ x.L := ⟨m, he.symm.trans (Nat.mul_comm _ _)⟩
    have hnd : n ∣ 1 := hu.gcd_eq_one ▸ Nat.dvd_gcd hdn (dvd_refl n)
    have := Nat.eq_one_of_dvd_one hnd
    omega
  unfold shift
  refine Int.natAbs_pos.mpr (sub_ne_zero.mpr fun he => hne ?_)
  simpa only [Shell.L, Int.natAbs_natCast] using congrArg Int.natAbs he

theorem shift_le (hx : Site ε H x) (hH : 12 ≤ H) (hr : Rect H M N x B α)
    (hm : m ∈ r5MS M) (hn : n ∈ r5BadNs N α) : shift x (m*n) ≤ H^2 := by
  have hu := (mem_Ioc.mp (jt_bad_product hr.phys hm hn)).2
  have hg : 2 * x.a.natAbs ≤ H^2 := hx.gate
  have ht : 12*H ≤ H^2 := by simpa only [pow_two] using Nat.mul_le_mul_right H hH
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_natCast]
  omega

theorem shift_dvd (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w) (hb : b ∈ S)
    (hr' : r ∈ r4Rs H R) (he : m*n ≡ x.J [MOD b*r]) : b*r ∣ shift x (m*n) := by
  obtain ⟨hbl,hbu⟩ := mem_Ico.mp (hw.band b hb)
  have hbp := hp.scale.qpos.trans_le hbl
  have hbh := (hp.scale.ranges hr.phys).2
  have hble : b ≤ H := by omega
  obtain ⟨hrp,_,hru⟩ := r4_zero_r_range hr'
  have hbr : b*r ≤ H^10 := (Nat.mul_le_mul hble (hru.trans hp.scale.cap)).trans
    (by rw [← pow_two]; exact Nat.pow_le_pow_right (by have := hx.big; omega) (by decide))
  have h := (Int.natCast_modEq_iff.mpr he).trans (hx.rep _ (Nat.mul_pos hbp hrp) hbr)
  simpa only [shift, Int.natAbs_natCast] using
    Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp h.symm)

private def mass (x : Shell) (α : Weight) (ell : Right) (b m n r : ℕ) : ℝ :=
  ‖r4ZeroTerm ell (fun i => (α i:ℂ)) 1 (n,r) * r5S x.J b m (n,r)‖

private theorem mass_nonneg (x : Shell) (α : Weight) (ell : Right) (b m n r : ℕ) :
    0 ≤ mass x α ell b m n r := norm_nonneg _

private theorem live {ell : Right} (h : mass x α ell b m n r ≠ 0) :
    ell 1 r ≠ 0 ∧ m*n ≡ x.J [MOD b*r] := by
  constructor
  · intro hz
    exact h (by simp [mass,r4ZeroTerm,hz])
  · by_contra he
    change ¬ m*n % (b*r) = x.J % (b*r) at he
    exact h (by simp [mass,r5S,he])

private theorem sum_mass (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w) (hb : b ∈ S)
    (m : ℕ) (hn : n ∈ r5BadNs N α) :
    ∑ r ∈ r4Rs H R, mass x α (w b) b m n r ≤ U H x m n := by
  let t := shift x (m*n)
  have ht : t ≠ 0 := (shift_pos hr m hn).ne'
  have hl := Real.log_natCast_nonneg H
  let L := (r4Rs H R).filter fun r => mass x α (w b) b m n r ≠ 0
  have hs : L ⊆ t.divisors := by
    intro r hr'
    obtain ⟨hr',hl⟩ := mem_filter.mp hr'
    exact Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans
      (shift_dvd hx hr hp hw hb hr' (live hl).2),ht⟩
  have he : ∑ r ∈ r4Rs H R, mass x α (w b) b m n r =
      ∑ r ∈ L, mass x α (w b) b m n r := by
    unfold L
    rw [sum_filter]
    exact sum_congr rfl fun r _ => by split <;> simp_all only [ne_eq,not_not]
  rw [he]
  refine le_trans (b := ∑ _ ∈ L, Real.log H * (t.divisors.card:ℝ)) ?_ ?_
  · refine sum_le_sum fun r hr' => ?_
    have hd := Nat.dvd_of_mem_divisors (hs hr')
    obtain ⟨hr',hz⟩ := mem_filter.mp hr'
    have hme : m*n % (b*r) = x.J % (b*r) := (live hz).2
    have hr₀ : (r:ℂ) ≠ 0 := by exact_mod_cast (r4_zero_r_range hr').1.ne'
    simp only [mass, r5S, hme, ite_true, r4ZeroTerm, div_mul_cancel₀ _ hr₀,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hr.bound n) ((hw.size b hb r hr').trans
      (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd ht hd)))) (norm_nonneg _) hl
  · rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)).trans_eq ?_
    change _ = Real.log H * (t.divisors.card:ℝ)^2
    ring


private theorem rearrange (I Y T : Finset ℕ) (D : ℕ → ℕ × ℕ → ℕ × ℕ → ℝ) :
    (∑ u ∈ I ×ˢ Y, ∑ v ∈ I ×ˢ Y, ∑ m ∈ T, D m u v) =
      ∑ m ∈ T, ∑ n ∈ I, ∑ v ∈ I, ∑ r ∈ Y, ∑ s ∈ Y, D m (n,r) (v,s) := by
  simp_rw [sum_comm (s := I ×ˢ Y) (t := T)]
  simp only [sum_product]
  exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_comm

variable {F : ℕ → ℕ → ℂ} {mask : ℕ × ℕ → ℕ × ℕ → Prop} [DecidableRel mask]
    {P : ℕ → ℕ → ℕ → Prop}

def Supports (H M N R b : ℕ) (x : Shell) (α : Weight) (ell : Right)
    (F : ℕ → ℕ → ℂ) (mask : ℕ × ℕ → ℕ × ℕ → Prop) (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ m ∈ r5MS M, ∀ n ∈ r5BadNs N α, ∀ v ∈ r5BadNs N α,
    ∀ r ∈ r4Rs H R, ∀ s ∈ r4Rs H R,
    ell 1 r ≠ 0 → ell 1 s ≠ 0 → m*n ≡ x.J [MOD b*r] → m*v ≡ x.J [MOD b*s] →
    F n m ≠ 0 → mask (n,r) (v,s) → P m n v

private def pairCost (x : Shell) (b : ℕ) (α : Weight) (ell : Right)
    (P : ℕ → ℕ → ℕ → Prop) (m : ℕ) (u z : ℕ × ℕ) : ℝ :=
  if P m u.1 z.1 then mass x α ell b m u.1 u.2 * mass x α ell b m z.1 z.2 else 0

private theorem pairCost_nonneg (x : Shell) (b : ℕ) (α : Weight) (ell : Right)
    (P : ℕ → ℕ → ℕ → Prop) (m : ℕ) (u z : ℕ × ℕ) :
    0 ≤ pairCost x b α ell P m u z := by
  unfold pairCost
  split
  · exact mul_nonneg (mass_nonneg ..) (mass_nonneg ..)
  · exact le_rfl

private theorem term_le {ell : Right}
    (hF : ∀ n ∈ Ioc N (2*N), ∀ m ∈ r5MS M, ‖F n m‖ ≤ 1)
    (hP : Supports H M N R b x α ell F mask P)
    (hn : n ∈ r5BadNs N α) (hv : v ∈ r5BadNs N α)
    (hr : r ∈ r4Rs H R) (hs : s ∈ r4Rs H R) :
    ‖r4ZeroTerm ell (fun i => (α i:ℂ)) 1 (n,r) *
      star (r4ZeroTerm ell (fun i => (α i:ℂ)) 1 (v,s)) *
      (if mask (n,r) (v,s) then
        ∑ m ∈ r5MS M, F n m * (r5S x.J b m (n,r) * star (r5S x.J b m (v,s))) else 0)‖ ≤
      ∑ m ∈ r5MS M, pairCost x b α ell P m (n,r) (v,s) := by
  split
  case isFalse =>
    rw [mul_zero,norm_zero]
    exact sum_nonneg fun m _ => pairCost_nonneg ..
  rename_i hmask
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  have he (a c f u z : ℂ) :
      ‖a * star c * (f * (u * star z))‖ = ‖f‖ * (‖a*u‖ * ‖c*z‖) := by
    simp only [norm_mul,norm_star]
    ring
  rw [he]
  change ‖F n m‖ * (mass x α ell b m n r * mass x α ell b m v s) ≤ _
  by_cases hf : F n m = 0
  · rw [hf,norm_zero,zero_mul]
    exact pairCost_nonneg ..
  by_cases hz : mass x α ell b m n r = 0
  · rw [hz,zero_mul,mul_zero]
    exact pairCost_nonneg ..
  by_cases hy : mass x α ell b m v s = 0
  · rw [hy,mul_zero,mul_zero]
    exact pairCost_nonneg ..
  have h := hP m hm n hn v hv r hr s hs (live hz).1 (live hy).1
    (live hz).2 (live hy).2 hf hmask
  unfold pairCost
  rw [ite_eq_left h]
  exact mul_le_of_le_one_left (mul_nonneg (mass_nonneg ..) (mass_nonneg ..))
    (hF n (mem_filter.mp hn).1 m hm)

theorem fiber_of_support (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w) (hb : b ∈ S)
    (hF : ∀ n ∈ Ioc N (2*N), ∀ m ∈ r5MS M, ‖F n m‖ ≤ 1)
    (hP : Supports H M N R b x α (w b) F mask P) :
    ‖r5Pairs H N R b 1 1 α (w b) (fun u v => if mask u v then
      ∑ m ∈ r5MS M, F u.1 m * (r5S x.J b m u * star (r5S x.J b m v)) else 0)‖ ≤
    ∑ m ∈ r5MS M, ∑ n ∈ r5BadNs N α, ∑ v ∈ r5BadNs N α,
      if P m n v then U H x m n * U H x m v else 0 := by
  let I := r5BadNs N α
  let Y := r4Rs H R
  let Z := r5BadCoords H N R b 1 1 α
  let D := pairCost x b α (w b) P
  have hs : Z ⊆ I ×ˢ Y := by
    intro u hu
    obtain ⟨hu,ha⟩ := mem_filter.mp hu
    obtain ⟨hn,hy⟩ := mem_product.mp (mem_filter.mp hu).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hn,ha⟩,hy⟩
  have hd (u z : ℕ × ℕ) : 0 ≤ ∑ m ∈ r5MS M, D m u z :=
    sum_nonneg fun _ _ => pairCost_nonneg ..
  rw [r5_bad_coords]
  simp only [Nat.mod_one,ite_true]
  refine le_trans (b := ∑ u ∈ Z, ∑ z ∈ Z, ∑ m ∈ r5MS M, D m u z) ?_ ?_
  · refine (norm_sum_le _ _).trans (sum_le_sum fun u hu =>
      (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_))
    obtain ⟨hn,hy⟩ := mem_product.mp (hs hu)
    obtain ⟨hv,hs'⟩ := mem_product.mp (hs hz)
    exact term_le hF hP hn hv hy hs'
  refine le_trans (b := ∑ u ∈ I ×ˢ Y, ∑ z ∈ I ×ˢ Y, ∑ m ∈ r5MS M, D m u z) ?_ ?_
  · refine le_trans (sum_le_sum fun u _ =>
      sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => hd u z)) ?_
    exact sum_le_sum_of_subset_of_nonneg hs (fun u _ _ => sum_nonneg fun z _ => hd u z)
  rw [rearrange]
  refine sum_le_sum fun m _ => sum_le_sum fun n hn => sum_le_sum fun v hv => ?_
  by_cases h : P m n v
  · simp only [D,pairCost,ite_eq_left h]
    rw [← sum_mul_sum]
    exact mul_le_mul (sum_mass hx hr hp hw hb m hn) (sum_mass hx hr hp hw hb m hv)
      (sum_nonneg fun _ _ => mass_nonneg ..) (U_nonneg ..)
  · simp only [D,pairCost,ite_eq_right h,sum_const_zero,le_refl]

theorem fiber (hx : Site ε H x) (hr : Rect H M N x B α)
    (hp : Params ε H M N Q R A K) (hw : Family H Q R x S w) (hb : b ∈ S)
    (F : ℕ → ℕ → ℂ) (hF : ∀ n ∈ Ioc N (2*N), ∀ m ∈ r5MS M, ‖F n m‖ ≤ 1)
    (mask : ℕ × ℕ → ℕ × ℕ → Prop) [DecidableRel mask] :
    ‖r5Pairs H N R b 1 1 α (w b) (fun u v => if mask u v then
      ∑ m ∈ r5MS M, F u.1 m * (r5S x.J b m u * star (r5S x.J b m v)) else 0)‖ ≤
    ∑ m ∈ r5MS M, ∑ n ∈ r5BadNs N α, ∑ v ∈ r5BadNs N α,
      if F n m ≠ 0 ∧ b ∣ shift x (m*n) ∧ b ∣ shift x (m*v) ∧ v ≡ n [MOD b] then
        U H x m n * U H x m v else 0 := by
  refine (fiber_of_support hx hr hp hw hb hF (mask := mask) (P := fun m n v =>
    F n m ≠ 0 ∧ b ∣ shift x (m*n) ∧ b ∣ shift x (m*v) ∧ v ≡ n [MOD b]) ?_).trans_eq ?_
  · intro m _ n _ v _ r hr' s hs _ _ hn hv hf _
    exact ⟨hf,(dvd_mul_right _ _).trans (shift_dvd hx hr hp hw hb hr' hn),
      (dvd_mul_right _ _).trans (shift_dvd hx hr hp hw hb hs hv),
      r5_bad_cancel (hw.unit b hb) (hn.of_dvd (dvd_mul_right _ _))
        (hv.of_dvd (dvd_mul_right _ _))⟩

  · refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun v _ => ?_
    split <;> rfl

end MR.Sharp
end
