import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrWindowDefs

/-!
Adapted from Goldbach-Proofs, Apache-2.0, BB.MoveSigned, BB.MomentBranch and
Dyadic2kLitHighModulusGhClosure.Part015 (original dispersion estimates
by logtrusoul, revision 64cc7901a8629e7d3865e45143b165b6924d9e6c).
Keep the second physical modulus unsplit, and let the Schwartz window
depend on the first short coordinate. The modulus set need not be odd.
-/

open Goldbach.Dyadic2k.HighModulus Finset
open scoped Classical FourierTransform SchwartzMap
noncomputable section

namespace MR.Rates.Pairs

variable {H M N Q R J : ℕ} {S : Finset ℕ} {α : ℕ → ℝ} {ell : Right} {G : Windows}

private def raw (J M q : ℕ) (G : Windows) : Kernel := fun x y =>
  (∑ m ∈ r5MS M, G x.1 ((m:ℝ)/M) * (r5S J q m x * star (r5S J q m y))) -
    (if x.1 % q = y.1 % q then 𝓕 (G x.1 : ℝ → ℂ) 0 * M / (q:ℂ) else 0)

private def pointTerm (J M : ℕ) (G : Windows) (α : ℕ → ℝ) (ell : Right) (z : R5JPoint) :=
  r4ZeroTerm ell (fun n => (α n:ℂ)) 1 z.2.1 *
    star (r4ZeroTerm ell (fun n => (α n:ℂ)) 1 z.2.2) * raw J M z.1 G z.2.1 z.2.2

private lemma points (H J M N R : ℕ) (S : Finset ℕ) (α : ℕ → ℝ) (ell : Right) (G : Windows) :
    (∑ q ∈ S, r5Pairs H N R q 1 1 α ell (winJJ J M q G)) =
      ∑ z ∈ r5JPoints H N R 1 1 S, pointTerm J M G α ell z := by
  simp only [r5JPoints, sum_filter, sum_product]
  refine sum_congr rfl fun q _ => ?_
  rw [r5Pairs]
  have h (F : ℕ × ℕ → ℂ) : (∑ x ∈ r4ZeroCoords H N R q 1 1, F x) =
      ∑ x ∈ Ioc N (2*N) ×ˢ r4Rs H R, if x ∈ r4ZeroCoords H N R q 1 1 then F x else 0 := by
    rw [← sum_filter]
    congr 1
    ext x
    simp [r4ZeroCoords]
  simp_rw [h]
  simp only [sum_product, winJJ, pointTerm, raw]
  refine sum_congr rfl fun n _ => sum_congr rfl fun r _ => ?_
  split
  · rename_i hx
    refine sum_congr rfl fun b _ => sum_congr rfl fun w _ => ?_
    split_ifs <;> first | rfl | tauto | simp only [mul_zero]
  · rename_i hx
    simp [hx]

private lemma raw_unfold (u : R5Pair) (r : ℕ) (hr : 0 < r) (hw : 0 < u.w) :
    raw J M (u.q*1) G (u.n,r) (u.b,u.w*1) =
      (r:ℂ) * ((u.w*1:ℕ):ℂ) *
        (r5Sharp J 1 1 one_pos (r5MS M) (G u.n) M (u.outer 1 1) (r,1) -
          if u.n ≡ u.b [MOD u.q*1] then r5Zero 1 (G u.n) M (u.outer 1 1) (r,1)
          else 0) := by
  rw [raw, mul_sub]
  congr 1
  · rw [r5Sharp, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [r5_S_eq J 1 u.q 1 m one_pos, r5_S_eq J 1 u.q 1 m one_pos, star_mul, star_natCast]
    simp only [R5Pair.outer]
    ring
  · simp only [Nat.ModEq,r5Zero,R5Pair.outer]
    by_cases hm : u.n % (u.q*1) = u.b % (u.q*1)
    swap
    · simp only [hm,↓reduceIte,mul_zero]
    simp only [hm,↓reduceIte]
    have h1 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have h2 : ((u.w*1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hw one_pos).ne'
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [div_mul_eq_div_div,div_mul_eq_div_div]
    field_simp

private lemma raw_zero (u : R5Pair) (r : ℕ) (hq : J.Coprime u.q)
    (hm : ¬u.n ≡ u.b [MOD u.q]) :
    raw J M u.q G (u.n,r) (u.b,u.w) = 0 := by
  rw [raw, ite_eq_right (show ¬u.n % u.q = u.b % u.q from hm), sub_zero]
  refine sum_eq_zero fun m _ => ?_
  by_cases hn : m*u.n ≡ J [MOD u.q*r]
  · have hb : ¬m*u.b ≡ J [MOD u.q*u.w] := fun hb => hm (r5_sharp_compatible hq hn hb)
    simp [r5S, show ¬m*u.b % (u.q*u.w) = J % (u.q*u.w) from hb]
  · simp [r5S, show ¬m*u.n % (u.q*r) = J % (u.q*r) from hn]

def delta (J M : ℕ) (G : Windows) (p : R3Outer) (r : ℕ) : ℂ :=
  if (p.n*p.w).Coprime r then
    r5Sharp J 1 1 one_pos (r5MS M) (G p.n) M p (r,1) -
    r5Zero 1 (G p.n) M p (r,1)
  else 0

private lemma point_eq (u : R5Pair) (r : ℕ) (hr : 0 < r) (hw : 0 < u.w)
    (hm : u.n ≡ u.b [MOD u.q*1]) (hc : (u.n*u.w).Coprime r) :
    pointTerm J M G α ell (r5Forget (u,(r,1))) =
      r5PhysA true 1 α ell u * (ell 1 r * delta J M G (u.outer 1 1) r) := by
  have h1 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h2 : (u.w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have h := raw_unfold (J := J) (M := M) (G := G) u r hr hw
  rw [ite_eq_left hm] at h
  simp only [mul_one] at h
  simp only [pointTerm,r5Forget,r4ZeroTerm,mul_one,h,star_div₀,star_mul,star_natCast,
    r5PhysA,ite_true]
  rw [delta, ite_eq_left (show ((u.outer 1 1).n*(u.outer 1 1).w).Coprime r from hc)]
  field_simp
  rfl

def branch (H N R : ℕ) (S : Finset ℕ) (t : ℤ) :=
  r5Branch 1 1 (r5PhysS true H N R 1 1 S) t

def residual (H J M N R : ℕ) (S : Finset ℕ) (α : ℕ → ℝ) (ell : Right) (G : Windows)
    (t : ℤ) :=
  ∑ p ∈ branch H N R S t, r5PhysA true 1 α ell p.original *
    ∑ r ∈ r4Rs H R, ell 1 r * delta J M G p r

theorem signed (h : ∀ q ∈ S, J.Coprime q) :
    (∑ q ∈ S, r5Pairs H N R q 1 1 α ell (winJJ J M q G)) =
      residual H J M N R S α ell G 1 + residual H J M N R S α ell G (-1) := by
  let f (_ : ℤ) (p : R3Outer) := r5PhysA true 1 α ell p.original *
    ∑ r ∈ r4Rs H R, ell 1 r * delta J M G p r
  rw [points, r5_phys_reindex true]
  refine Eq.trans ?_ (r5_branch_split 1 1 (r5PhysS true H N R 1 1 S) f)
  rw [r5Good, sum_filter]
  refine sum_congr rfl fun u hu => ?_
  have hw := r5_w_odd ((r5_physS_iff _).mp hu).1.2.2.2
  by_cases hm : u.n ≡ u.b [MOD u.q*1]
  · rw [ite_eq_left hm]
    simp only [r5Mask,r5PhysP,sum_filter,sum_product,r5W,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,sum_singleton,R3Outer.v,f,mul_sum]
    refine sum_congr rfl fun r hr => ?_
    by_cases hc : (u.n*u.w).Coprime r
    · simp [R5Pair.outer]
      rw [ite_eq_left hc]
      exact point_eq u r (r4_zero_r_range hr).1 hw.pos hm hc
    · simp [R5Pair.outer,hc,delta]
  · rw [ite_eq_right hm]
    refine sum_eq_zero fun r hr => ?_
    have hr2 := (mem_product.mp (mem_filter.mp (mem_filter.mp hr).1).1).2
    have he : r.2 = 1 := mem_singleton.mp hr2
    have hq := h u.q ((r5_physS_iff _).mp hu).1.1
    rw [mul_one] at hm
    simp [pointTerm,r5Forget,he,raw_zero u r.1 hq hm]

variable {p : R3Outer} {t : ℤ}

theorem coords (hp : p ∈ branch H N R S t) :
    p.q ∈ S ∧ p.n ∈ Ioc N (2*N) ∧ p.b ∈ Ioc N (2*N) ∧ p.w ∈ r4Rs H R := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  exact ((r5_physS_iff _).mp (mem_filter.mp (mem_filter.mp hu).1).1).1

theorem admissible (hn : 0 < N) (hq : 0 < Q) (hs : ∀ q ∈ S, q ∈ Ico Q (2*Q))
    (ht : t = 1 ∨ t = -1) (hp : p ∈ branch H N R S t) :
    R3Admissible 1 1 t (Icc 1 (N/Q)) (Ico Q (2*Q))
      (Ioc N (2*N)) (Icc R (2*R)) p := by
  have ho : ∀ u ∈ r5PhysS true H N R 1 1 S, R5Original 1 1 (2*N) (Ico Q (2*Q))
      (Ioc N (2*N)) (Icc R (2*R)) u := by
    intro u hu
    obtain ⟨⟨h₁,h₂,h₃,h₄⟩,haux,_,_,_,_,_,hmod,hc,hcw⟩ := (r5_physS_iff _).mp hu
    have hw := r4_zero_r_range (show u.w ∈ r4Rs H R from h₄)
    exact ⟨hs _ h₁,h₂,mem_Icc.mpr hw.2,hq.trans_le (mem_Ico.mp (hs _ h₁)).1,
      Nat.lt_of_le_of_lt hn (mem_Ioc.mp h₂).1,hw.1,
      (mem_Ioc.mp h₂).2,(mem_Ioc.mp h₃).2,hc,hcw.symm,haux,hmod⟩
  have hf (u) (hu : u ∈ r5PhysS true H N R 1 1 S) : 2*N ≤ u.q*1*1*(2*N) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (ho u hu).posq one_pos) one_pos)
  have hr := r5_branch_admissible one_pos one_pos ho hf t p hp
  refine ⟨mem_Icc.mpr ⟨hr.posf,?_⟩,hr.hq,hr.hn,hr.hw,hr.posf,hr.posn,hr.posw,hr.cop,
    hr.copw,hr.eq⟩
  have heq := congrArg Int.natAbs hr.eq
  have ht' : t.natAbs = 1 := by rcases ht with rfl | rfl <;> rfl
  simp only [Int.natAbs_mul,Int.natAbs_natCast,ht',one_mul] at heq
  have h₁ := mem_Ioc.mp hr.hn
  have h₂ := mem_Ioc.mp (coords hp).2.2.1
  rw [Nat.le_div_iff_mul_le hq,mul_comm]
  exact (Nat.mul_le_mul_right p.f (mem_Ico.mp hr.hq).1).trans (by rw [← heq]; omega)

theorem box {A u : ℕ} (hp : p ∈ branch H N R S t) (ha : 0 < A)
    (hu : u ∈ Icc A (2*A)) :
    p.b*u ∈ Ioc (N*A) (4*(N*A)) ∧ p.n*p.w ∈ Icc (N*R) (4*(N*R)) := by
  obtain ⟨_,hn,hb,hw⟩ := coords hp
  obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
  obtain ⟨hb₁,hb₂⟩ := mem_Ioc.mp hb
  obtain ⟨_,hw₁,hw₂⟩ := r4_zero_r_range hw
  obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
  exact ⟨mem_Ioc.mpr ⟨(Nat.mul_lt_mul_of_pos_right hb₁ ha).trans_le
    (Nat.mul_le_mul_left _ hu₁),(Nat.mul_le_mul hb₂ hu₂).trans_eq (by ring)⟩,
    mem_Icc.mpr ⟨Nat.mul_le_mul hn₁.le hw₁,(Nat.mul_le_mul hn₂ hw₂).trans_eq (by ring)⟩⟩

end MR.Rates.Pairs
end
