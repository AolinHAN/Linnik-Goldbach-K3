import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part051


/- Source module R4SpecLift

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

abbrev DualPoint := (ℤ × ℤ) × (ℤ × ℤ)

def projected {q : ℕ} [NeZero q] (M A A' : ℕ) (p : ℤ × ℤ) (u : (ZMod q)ˣ) : Prop :=
  p.1 ≡ (A : ℤ) * (u : ZMod q).val [ZMOD (M : ℤ)] ∧
  p.2 ≡ (A' : ℤ) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q).val [ZMOD (M : ℤ)]

def lifts (q M N A A' : ℕ) [NeZero q] (p : DualPoint) : Finset (ZMod q)ˣ := by
  classical
  exact univ.filter fun u => projected M A A' p.1 u ∧ projected N A A' p.2 u

theorem projected_mul {q M A A' : ℕ} [NeZero q] (hd : M ∣ q)
    {p : ℤ × ℤ} {u : (ZMod q)ˣ} (hp : projected M A A' p u) :
    p.1 * p.2 ≡ (A:ℤ)*A' [ZMOD (M:ℤ)] := by
  have h : ((u : ZMod q).val : ℤ) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) ≡ 1
      [ZMOD (q : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simpa only [Int.cast_mul,Int.cast_one,Int.cast_natCast,ZMod.natCast_zmod_val] using
      (show (u : ZMod q) * (↑u⁻¹ : ZMod q) = 1 from u.val_inv)
  refine (hp.1.mul hp.2).trans ?_
  convert (h.of_dvd (Int.natCast_dvd_natCast.mpr hd)).mul_left ((A:ℤ)*A') using 1 <;> ring

theorem lcm_levels (d L R : ℕ) : d*L*R = L.gcd R * (d*L).lcm (d*R) := by
  rw [Nat.lcm_mul_left,← mul_assoc, mul_comm (L.gcd R) d, mul_assoc d (L.gcd R), Nat.gcd_mul_lcm]
  ring

theorem lift_card {q M N z : ℕ} [NeZero q] (hq : q = z * M.lcm N) (A A' : ℕ) (p : DualPoint) :
    (lifts q M N A A' p).card ≤ q.gcd (z*A) := by
  classical
  rcases (lifts q M N A A' p).eq_empty_or_nonempty with he | ⟨v,hv⟩
  · simp [he]
  let B := z*A
  have hsame (m n : ℕ)
      (hm : (A:ℤ)*m ≡ (A:ℤ)*n [ZMOD (M:ℤ)]) (hn : (A:ℤ)*m ≡ (A:ℤ)*n [ZMOD (N:ℤ)]) :
      (B:ZMod q)*m = (B:ZMod q)*n := by
    have hl : (A:ℤ)*m ≡ (A:ℤ)*n [ZMOD ((M.lcm N:ℕ):ℤ)] := by
      simpa only [Int.lcm,Int.natAbs_natCast] using Int.modEq_and_modEq_iff_modEq_lcm.mp ⟨hm,hn⟩
    have hq' : ((B*m:ℕ):ℤ) ≡ ((B*n:ℕ):ℤ) [ZMOD (q:ℤ)] := by
      rw [hq]
      simpa only [B,Nat.cast_mul,mul_assoc] using hl.mul_left' (c := (z:ℤ))
    simpa only [Int.cast_natCast,Int.cast_mul,Nat.cast_mul] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr hq'
  have eq (u : (ZMod q)ˣ) (hu : u ∈ lifts q M N A A' p) :
      (B : ZMod q) * (u : ZMod q) = (B : ZMod q) * (v : ZMod q) := by
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hu).2
    obtain ⟨h₃,h₄⟩ := (mem_filter.mp hv).2
    simpa only [ZMod.natCast_zmod_val] using
      hsame _ _ (h₁.1.symm.trans h₃.1) (h₂.1.symm.trans h₄.1)
  let d := q.gcd B
  have hq₀ : 0 < q := NeZero.pos _
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hq₀
  have hdiv : d ∣ q := Nat.gcd_dvd_left _ _
  have hp : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq₀ hdiv) hd
  change _ ≤ d
  rw [← card_range d]
  apply card_le_card_of_injOn (fun u : (ZMod q)ˣ => (u : ZMod q).val / (q / d))
  · intro u _
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.mul_comm, Nat.div_mul_cancel hdiv]
    exact (u : ZMod q).val_lt
  · intro u hu w hw hquot
    change (u : ZMod q).val / (q / d) = (w : ZMod q).val / (q / d) at hquot
    have hc : B * (u : ZMod q).val ≡ B * (w : ZMod q).val [MOD q] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using (eq u hu).trans (eq w hw).symm
    have hr : (u : ZMod q).val % (q / d) = (w : ZMod q).val % (q / d) :=
      hc.cancel_left_div_gcd hq₀
    have he : (u : ZMod q).val = (w : ZMod q).val := by
      rw [← Nat.mod_add_div (u : ZMod q).val (q / d), hr, hquot, Nat.mod_add_div]
    exact Units.ext (ZMod.val_injective q he)

 
 
theorem projection_nz {L M q f : ℕ} [NeZero q] (hL : L ∣ M) (hM : M ∣ q) (ho : Odd L)
    (hf : 0 < f) (hs : f < L) (j : ℕ) (u : (ZMod q)ˣ) {x : ℤ}
    (hx : x ≡ (((2^j*f:ℕ):ℤ)) * (u : ZMod q).val [ZMOD (M:ℤ)]) : x ≠ 0 := by
  rintro rfl
  have hd := Int.modEq_iff_dvd.mp hx
  rw [sub_zero] at hd
  have h : L ∣ 2^j*f*(u : ZMod q).val := hL.trans (by exact_mod_cast hd)
  have hc := (ZMod.val_coe_unit_coprime u).symm.of_dvd_left (hL.trans hM)
  have hsf := (Nat.coprime_two_right.mpr ho).pow_right j
  exact hs.not_ge (Nat.le_of_dvd hf (hsf.dvd_of_dvd_mul_left (hc.dvd_of_dvd_mul_right h)))

theorem projected_nz {L M q f f' : ℕ} [NeZero q] (hL : L ∣ M) (hM : M ∣ q) (ho : Odd L)
    (hf : 0 < f) (hs : f < L) (hf' : 0 < f') (hs' : f' < L)
    (j : ℕ) {u : (ZMod q)ˣ} {p : ℤ × ℤ} (h : projected M (2^j*f) (2^j*f') p u) :
    p.1*p.2 ≠ 0 :=
  mul_ne_zero (projection_nz hL hM ho hf hs j u h.1)
    (projection_nz hL hM ho hf' hs' j u⁻¹ h.2)

theorem tangent_pair {r s x a b W : ℤ} (hr : 0 < r)
    (ha : |r*a-s*x| ≤ r*W) (hb : |r*b-s*x| ≤ r*W) :
    |a-b| ≤ 2*W := by
  apply le_of_mul_le_mul_left _ hr
  rw [← abs_of_pos hr, ← abs_mul,abs_of_pos hr,
    show r*(a-b) = (r*a-s*x)-(r*b-s*x) by ring]
  exact (abs_sub _ _).trans (by linarith)

theorem count_lifts (S : Finset DualPoint) {q M N z A A' : ℕ} [NeZero q]
    (hq : q = z * M.lcm N) (hM : 0 < M) (hN : 0 < N)
    (ha : ∀ {p u}, projected (q := q) M A A' p u → p.1*p.2 ≠ 0)
    (hb : ∀ {p u}, projected (q := q) N A A' p u → p.1*p.2 ≠ 0)
    {J K W r s : ℤ} {D : ℕ} (hJ : 0 ≤ J) (hK : 0 ≤ K) (hW : 0 ≤ W) (hr : 0 < r)
    (hbox : ∀ p ∈ S, |p.1.1| ≤ J ∧ |p.1.2| ≤ J ∧ |p.2.1| ≤ K ∧ |p.2.2| ≤ K)
    (htan : ∀ p ∈ S, |r*p.2.1-s*p.1.1| ≤ r*W ∧ |r*p.2.2-s*p.1.2| ≤ r*W)
    (htau : ∀ p ∈ S, (p.1.1*p.1.2).natAbs.divisors.card ≤ D ∧
      (p.2.1*p.2.2).natAbs.divisors.card ≤ D) :
    (∑ p ∈ S, (lifts q M N A A' p).card) ≤
      ((((2*J*(2*J)/(M:ℤ)).toNat+1)*(2*D)) * (((2*K*(2*W)/(N:ℤ)).toNat+1)*(2*D))) *
        q.gcd (z*A) := by
  classical
  let F := S.filter fun p => (lifts q M N A A' p).Nonempty
  have hf (p : DualPoint) (hp : p ∈ F) := (mem_filter.mp hp).1
  have hm : M ∣ q := hq ▸ (Nat.dvd_lcm_left M N).trans (dvd_mul_left _ _)
  have hn : N ∣ q := hq ▸ (Nat.dvd_lcm_right M N).trans (dvd_mul_left _ _)
  have hc := double_hyperbola_card F (M := M) (N := N) (by exact_mod_cast hM) (by exact_mod_cast hN)
    (A := (A:ℤ)*A') (B := (A:ℤ)*A')
    (by intro p hp; obtain ⟨u,hu⟩ := (mem_filter.mp hp).2; exact ha (mem_filter.mp hu).2.1)
    (by intro p hp; obtain ⟨u,hu⟩ := (mem_filter.mp hp).2; exact hb (mem_filter.mp hu).2.2)
    hJ hK (by positivity : 0 ≤ 2*W)
    (by
      intro p hp
      obtain ⟨u,hu⟩ := (mem_filter.mp hp).2
      obtain ⟨hx,hy⟩ := (mem_filter.mp hu).2
      exact ⟨projected_mul hm hx,projected_mul hn hy⟩)
    (fun p hp => hbox p (hf p hp))
    (by
      intro p hp p' hp' he
      have h := htan p (hf p hp)
      rw [he] at h
      have h' := htan p' (hf p' hp')
      exact ⟨tangent_pair hr h.1 h'.1,tangent_pair hr h.2 h'.2⟩)
    (fun p hp => htau p (hf p hp))
  have he : (∑ p ∈ S, (lifts q M N A A' p).card) = ∑ p ∈ F, (lifts q M N A A' p).card := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp hn
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (fun h => hn (mem_filter.mpr ⟨hp,h⟩)))
  rw [he]
  refine (sum_le_sum (fun p _ => lift_card hq A A' p)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hc

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

/- Source module R4SpecDyadic

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

theorem gcd_block {P n : ℕ} (hn : 0 < n) (X : ℕ) :
    (∑ d ∈ Ioc X (2*X), (P*d).gcd n) ≤ 2*X*n.divisors.card*n.gcd P := by
  have hi : Ioc X (2*X) ⊆ Ioc 0 (2*X) := fun d hd =>
    mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hd).1,(mem_Ioc.mp hd).2⟩
  refine le_trans (sum_le_sum_of_subset hi) (le_trans ?_
    (WideZero.abl_sum_common_divisors_le P (2*X) n hn))
  refine sum_le_sum fun d _ => ?_
  have hg : (P*d).gcd n ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hn.ne'⟩
  exact le_trans (by rw [ite_eq_left (Nat.gcd_dvd_left (P*d) n)])
    (single_le_sum (s := n.divisors) (f := fun l => if l ∣ P*d then l else 0)
      (fun _ _ => Nat.zero_le _) hg)

theorem gcd_block_shift {P z f : ℕ} (ho : Odd P) (hz : 0 < z) (hf : 0 < f) (X j : ℕ) :
    (∑ d ∈ Ioc X (2*X), (P*d).gcd (z*(2^j*f))) ≤
      2*X*(z*(2^j*f)).divisors.card*(z*(f.gcd P)) := by
  refine (gcd_block (by positivity) X).trans (Nat.mul_le_mul_left _ ?_)
  let G := (z*(2^j*f)).gcd P
  have hc : G.Coprime (2^j) :=
    ((Nat.coprime_two_right.mpr ho).of_dvd_left (Nat.gcd_dvd_right _ _)).pow_right _
  have hd : G ∣ z*f*2^j := by
    rw [show z*f*2^j = z*(2^j*f) by ring]
    exact Nat.gcd_dvd_left _ _
  have hp := Nat.gcd_pos_of_pos_left P hf
  apply Nat.le_of_dvd (by positivity)
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (hc.dvd_of_dvd_mul_right hd)
    ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _))

def liftCount (S : Finset DualPoint) (q M N A A' : ℕ) : ℕ :=
  if h : q ≠ 0 then
    letI : NeZero q := ⟨h⟩
    ∑ p ∈ S, (lifts q M N A A' p).card
  else 0

private theorem quotient_le {a u v : ℕ} (hu : 0 < u) (huv : u ≤ v) :
    ((a:ℤ)/(v:ℤ)).toNat ≤ a/u := by
  rw [← Int.natCast_ediv,Int.toNat_natCast]
  exact Nat.div_le_div_left huv hu

 
 
theorem dyadic_lifts (S : ℕ → Finset DualPoint)
    {P g L R X f f' : ℕ} (hP : P = g*L*R) (ho : Odd P)
    (hg : 0 < g) (hL : 0 < L) (hR : 0 < R) (hX : 0 < X) (hf : 0 < f)
    (hl : f < L) (hr : f < R) (hf' : 0 < f') (hl' : f' < L) (hr'₂ : f' < R) (j : ℕ) {J K W D : ℕ} {r s : ℤ} (hr' : 0 < r)
    (hbox : ∀ d ∈ Ioc X (2*X), ∀ p ∈ S d, |p.1.1| ≤ J ∧ |p.1.2| ≤ J ∧
      |p.2.1| ≤ K ∧ |p.2.2| ≤ K)
    (htan : ∀ d ∈ Ioc X (2*X), ∀ p ∈ S d,
      |r*p.2.1-s*p.1.1| ≤ r*W ∧ |r*p.2.2-s*p.1.2| ≤ r*W)
    (htau : ∀ d ∈ Ioc X (2*X), ∀ p ∈ S d, (p.1.1*p.1.2).natAbs.divisors.card ≤ D ∧
      (p.2.1*p.2.2).natAbs.divisors.card ≤ D) :
    (∑ d ∈ Ioc X (2*X), liftCount (S d) (P*d) (g*d*L) (g*d*R) (2^j*f) (2^j*f')) ≤
      (((2*J*(2*J)/(g*X*L)+1)*(2*D)) * ((2*K*(2*W)/(g*X*R)+1)*(2*D))) *
        (2*X*(L.gcd R*(2^j*f)).divisors.card*(L.gcd R*(f.gcd P))) := by
  have hz : 0 < L.gcd R := Nat.gcd_pos_of_pos_left _ hL
  have h₁ : Odd L := ho.of_dvd_nat (hP ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have h₂ : Odd R := ho.of_dvd_nat (hP ▸ dvd_mul_left _ _)
  refine le_trans ?_ (Nat.mul_le_mul_left _ (gcd_block_shift ho hz hf X j))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hdX := (mem_Ioc.mp hd).1.le
  have hd₀ := hX.trans_le hdX
  have hpd : 0 < P*d := by rw [hP]; positivity
  have : NeZero (P*d) := ⟨hpd.ne'⟩
  have hq : P*d = L.gcd R * (g*d*L).lcm (g*d*R) := by
    rw [← lcm_levels,hP];ring
  have hd₁ : g*d*L ∣ P*d := ⟨R,by rw [hP];ring⟩
  have hd₂ : g*d*R ∣ P*d := ⟨L,by rw [hP];ring⟩
  have h := count_lifts (S d) hq (by positivity) (by positivity)
    (projected_nz (dvd_mul_left _ _) hd₁ h₁ hf hl hf' hl' j)
    (projected_nz (dvd_mul_left _ _) hd₂ h₂ hf hr hf' hr'₂ j)
    (Nat.cast_nonneg J) (Nat.cast_nonneg K) (Nat.cast_nonneg W) hr' (hbox d hd) (htan d hd) (htau d hd)
  have hx := quotient_le (a := 2*J*(2*J)) (by positivity : 0 < g*X*L)
    (by gcongr : g*X*L ≤ g*d*L)
  have hy := quotient_le (a := 2*K*(2*W)) (by positivity : 0 < g*X*R)
    (by gcongr : g*X*R ≤ g*d*R)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hx hy h
  rw [liftCount,dite_eq_left hpd.ne']
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hx _))
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hy _))))

 
 
theorem cofactor_pair_average (R : ℕ → ℕ → ℕ) {P X z j T B : ℕ} (hP : 0 < P)
    (hT : ∀ f ∈ Ioc X (2*X), (z*(2^j*f)).divisors.card ≤ T)
    (hR : ∀ f ∈ Ioc X (2*X), ∀ f' ∈ Ioc X (2*X),
      R f f' ≤ B * (z*(2^j*f)).divisors.card * (z*(f.gcd P))) :
    (∑ f ∈ Ioc X (2*X), ∑ f' ∈ Ioc X (2*X), R f f') ≤
      X * (B*T*z) * (2*X*P.divisors.card) := by
  have hsum : (∑ f ∈ Ioc X (2*X), f.gcd P) ≤ 2*X*P.divisors.card := by
    simpa using (gcd_block (P := 1) hP X)
  refine le_trans ?_ (Nat.mul_le_mul_left _ hsum)
  rw [mul_sum]
  refine sum_le_sum fun f hf => ?_
  refine (sum_le_sum (fun f' hf' => hR f hf f' hf')).trans ?_
  rw [sum_const,smul_eq_mul,Nat.card_Ioc,show 2*X-X=X by omega]
  refine le_trans (Nat.mul_le_mul_left X (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left B (hT f hf)))) ?_
  exact le_of_eq (by ring)

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

/- Source module R15PeakCount

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal
noncomputable section

 
 
theorem pair_card (S : Finset (ℤ × ℤ)) {M B D : ℕ} {A : ℤ}
    (hM : 0 < M)
    (hn : ∀ p ∈ S, p.1*p.2 ≠ 0)
    (hm : ∀ p ∈ S, p.1*p.2 ≡ A [ZMOD (M:ℤ)])
    (hw : ∀ p ∈ S, |(p.1:ℝ)*p.2 - A| ≤ M*(B:ℝ))
    (ht : ∀ p ∈ S, (p.1*p.2).natAbs.divisors.card ≤ D) :
    S.card ≤ (2*B+1)*(2*D) := by
  have h : (2*(B:ℤ)*M / (M:ℤ)).toNat = 2*B := by
    rw [Int.mul_ediv_cancel _ (by omega : (M:ℤ) ≠ 0)]
    omega
  rw [← h]
  refine hyperbola_card S (A:=A) (M:=M) (N:=2*(B:ℤ)*M) (by omega) (by positivity)
    hn hm ?_ ht
  intro p hp q hq
  have e : |(p.1:ℝ)*p.2 - q.1*(q.2:ℝ)| ≤ 2*(B:ℝ)*M := by
    obtain ⟨a,b⟩ := abs_le.mp (hw p hp)
    obtain ⟨c,d⟩ := abs_le.mp (hw q hq)
    rw [abs_le]
    constructor <;> linarith
  exact_mod_cast e

 
 
theorem peak_count (S : Finset DualPoint) {q M N z A A' B C D : ℕ} [NeZero q]
    (hq : q = z * M.lcm N) (hM : 0 < M) (hN : 0 < N)
    (ha : ∀ {p u}, projected (q:=q) M A A' p u → p.1*p.2 ≠ 0)
    (hb : ∀ {p u}, projected (q:=q) N A A' p u → p.1*p.2 ≠ 0)
    (hw : ∀ p ∈ S, |(p.1.1:ℝ)*p.1.2 - (A:ℝ)*A'| ≤ M*(B:ℝ) ∧
                   |(p.2.1:ℝ)*p.2.2 - (A:ℝ)*A'| ≤ N*(C:ℝ))
    (ht : ∀ p ∈ S, (p.1.1*p.1.2).natAbs.divisors.card ≤ D ∧
                   (p.2.1*p.2.2).natAbs.divisors.card ≤ D) :
    (∑ p ∈ S, (lifts q M N A A' p).card) ≤
      ((2*B+1)*(2*D))*((2*C+1)*(2*D))*q.gcd (z*A) := by
  classical
  let T := S.filter fun p => (lifts q M N A A' p).Nonempty
  have hm : M ∣ q := hq ▸ (Nat.dvd_lcm_left M N).trans (dvd_mul_left _ _)
  have hn : N ∣ q := hq ▸ (Nat.dvd_lcm_right M N).trans (dvd_mul_left _ _)
  have hf (p : DualPoint) (hp : p ∈ T) : p ∈ S ∧ ∃ u : (ZMod q)ˣ,
      projected M A A' p.1 u ∧ projected N A A' p.2 u := by
    obtain ⟨h,u,hu⟩ := mem_filter.mp hp
    exact ⟨h,u,(mem_filter.mp hu).2⟩
  have h₁ : (T.image Prod.fst).card ≤ (2*B+1)*(2*D) := by
    apply pair_card _ (A:=(A:ℤ)*A') hM
    all_goals
      intro p hp
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
      obtain ⟨h,u,h₁,h₂⟩ := hf r hr
    · exact ha h₁
    · exact projected_mul hm h₁
    · push_cast; exact (hw r h).1
    · exact (ht r h).1
  have h₂ : (T.image Prod.snd).card ≤ (2*C+1)*(2*D) := by
    apply pair_card _ (A:=(A:ℤ)*A') hN
    all_goals
      intro p hp
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
      obtain ⟨h,u,h₁,h₂⟩ := hf r hr
    · exact hb h₂
    · exact projected_mul hn h₂
    · push_cast; exact (hw r h).2
    · exact (ht r h).2
  have hcard : T.card ≤ ((2*B+1)*(2*D))*((2*C+1)*(2*D)) := by
    refine (card_le_card (show T ⊆ T.image Prod.fst ×ˢ T.image Prod.snd from
      fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩)).trans ?_
    rw [card_product]
    exact Nat.mul_le_mul h₁ h₂
  calc
    _ = ∑ p ∈ T, (lifts q M N A A' p).card := by
      symm
      exact sum_subset (filter_subset _ _) fun p hp hp' =>
        card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (fun h => hp' (mem_filter.mpr ⟨hp,h⟩)))
    _ ≤ ∑ _ ∈ T, q.gcd (z*A) := sum_le_sum fun p _ => lift_card hq _ _ _
    _ ≤ _ := by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ hcard

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15PeakMesh

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal
noncomputable section

open R15Gram
def mesh (D : ℝ) (j : ℕ) := (2:ℝ)^j / D

theorem peak_mesh {D : ℝ} {l : ℕ} (hd : 1 ≤ D) (hl : D ≤ (2:ℝ)^l) (θ : ℝ) :
    ∃ j ∈ range (l+1), |θ - (round θ:ℝ)| ≤ mesh D j ∧ peak D θ ≤ 2/(2:ℝ)^j := by
  have hh : D*|θ-(round θ:ℝ)| ≤ (2:ℝ)^l := by
    exact (mul_le_of_le_one_right (by linarith) ((abs_sub_round θ).trans (by norm_num))).trans hl
  let P (j : ℕ) := D*|θ-(round θ:ℝ)| ≤ (2:ℝ)^j
  have he : ∃ j, P j := ⟨l,hh⟩
  have hd' : 0 < D := by linarith
  refine ⟨Nat.find he,mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' he hh)),
    (le_div_iff₀' hd').mpr (Nat.find_spec he),?_⟩
  have hm : (2:ℝ)^(Nat.find he) ≤ 2*max 1 (D*|θ-(round θ:ℝ)|) := by
    cases hx : Nat.find he with
    | zero => simpa using (show (1:ℝ) ≤ 2*max 1 (D*|θ-(round θ:ℝ)|) by
        linarith [le_max_left (1:ℝ) (D*|θ-(round θ:ℝ)|)])
    | succ n =>
      have hh' : (2:ℝ)^n < D*|θ-(round θ:ℝ)| := not_le.mp
        (Nat.find_min he (show n < Nat.find he by omega))
      rw [pow_succ]
      linarith [le_max_right (1:ℝ) (D*|θ-(round θ:ℝ)|)]
  rw [peak,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hm

def contact (M A u : ℕ) (D : ℝ) (j : ℕ) (X : ℝ) (r : ℤ) : Prop :=
  r ≡ (A:ℤ) * u [ZMOD (M:ℤ)] ∧ |(r:ℝ) - A*X| ≤ M * mesh D j

theorem contact_of_angle {q M L : ℕ} [NeZero q] (hM : 0 < M) (hL : 0 < L)
    (hq : q = M*L) (A : ℕ) (u : (ZMod q)ˣ) (D : ℝ) (j : ℕ) (x : ℝ)
    (h : let θ := (A:ℝ)*L*(x-shift q u)
         |θ - (round θ:ℝ)| ≤ mesh D j) :
    ∃ r, contact M A (u:ZMod q).val D j (q*x) r := by
  let θ := (A:ℝ)*L*(x-shift q u)
  refine ⟨(A:ℤ)*(u:ZMod q).val + M*round θ,?_,?_⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨-round θ,by ring⟩
  · push_cast
    have hg : (q:ℝ) = (M:ℝ)*L := by exact_mod_cast hq
    have he : (A:ℝ)*(u:ZMod q).val + M*(round θ:ℝ) - A*(q*x) = -(M*(θ-(round θ:ℝ))) := by
      have he' : (M:ℝ)*θ = A*(q*x) - A*(u:ZMod q).val := by
        unfold θ shift
        rw [hg]
        field_simp
      linear_combination he'
    rw [he,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15PeakReturn

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal
noncomputable section

open R15Gram

structure Return (X T Y W K : ℝ) : Prop where
  K1 : 1 ≤ K
  prod : X*T+Y*W = 1
  hx : |X| ≤ K
  ht : |T| ≤ K
  hy : 0 ≤ Y
  hw : 0 ≤ W
  by' : Y ≤ K
  bw : W ≤ K

theorem return_of_band {a b x y q K : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hk : 1 ≤ K) (hb : b ≤ K^2*a) (hy : y ∈ Set.Icc a b)
    (hw : y / (q^2*(x^2+y^2)) ∈ Set.Icc a b) :
    Return (q*x) (q*(x / (q^2*(x^2+y^2)))) (q*y) (q*(y / (q^2*(x^2+y^2)))) K := by
  let R := q^2*(x^2+y^2)
  have h := return_identity (x:=x) hq.ne' (ha.trans_le hy.1)
  have ht : (q*x)*(q*(y/R)) = (q*(x/R))*(q*y) := by ring
  have h₁ : q*y ≤ K^2*(q*(y/R)) := by
    rw [mul_left_comm (K^2)]
    exact mul_le_mul_of_nonneg_left ((hy.2.trans hb).trans
      (mul_le_mul_of_nonneg_left hw.1 (sq_nonneg K))) hq.le
  have h₂ : q*(y/R) ≤ K^2*(q*y) := by
    rw [mul_left_comm (K^2)]
    exact mul_le_mul_of_nonneg_left ((hw.2.trans hb).trans
      (mul_le_mul_of_nonneg_left hy.1 (sq_nonneg K))) hq.le
  have Y := mul_pos hq (ha.trans_le hy.1)
  have W := mul_pos hq (ha.trans_le hw.1)
  obtain ⟨hx,ht,hY,hW⟩ := return_bounds (zero_lt_one.trans_le hk) Y W h ht h₁ h₂
  exact ⟨hk,h,hx,ht,Y.le,W.le,hY,hW⟩

variable {X T Y W A B C K E F δ r s : ℝ}
set_option maxHeartbeats 600000 in
theorem Return.short (h : Return X T Y W K)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hac : A ≤ C) (hbc : B ≤ C)
    (he : 1 ≤ E) (hf : 1 ≤ F) (hd : 0 ≤ δ) (hd' : δ ≤ K*C)
    (hy : A*Y ≤ K*δ) (hr : |r-A*X| ≤ δ*E) (hs : |s-B*T| ≤ δ*F) :
    |r*s-A*B| ≤ 4*K^2*C*δ*E*F := by
  have hK := h.K1
  have hC := ha.trans hac
  have he' := zero_le_one.trans he
  have hf' := zero_le_one.trans hf
  have hk := zero_le_one.trans hK
  have hu : |A*X| ≤ C*K := by
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_mul hac h.hx (abs_nonneg _) hC
  have hv : |B*T| ≤ C*K := by
    rw [abs_mul,abs_of_nonneg hb]
    exact mul_le_mul hbc h.ht (abs_nonneg _) hC
  have hw : |A*Y*(B*W)| ≤ (K*δ)*(C*K) := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg ha h.hy) (mul_nonneg hb h.hw))]
    exact mul_le_mul hy (mul_le_mul hbc h.bw h.hw hC) (mul_nonneg hb h.hw) (by positivity)
  have hx : r*s-A*B = (r-A*X)*(s-B*T)+(r-A*X)*(B*T)+(A*X)*(s-B*T) - A*Y*(B*W) := by
    linear_combination A*B*h.prod
  let L := K^2*C*δ*E*F
  have hs₁ : C*K ≤ K^2*C := by nlinarith [mul_le_mul_of_nonneg_right (show K ≤ K^2 by nlinarith) hC]
  have hd₂ : δ ≤ K^2*C := hd'.trans (by rw [mul_comm K C];exact hs₁)
  have h₁ : |(r-A*X)*(s-B*T)| ≤ L := by
    rw [abs_mul]
    refine (mul_le_mul hr hs (abs_nonneg _) (by positivity)).trans ?_
    unfold L
    calc
      _ ≤ (K^2*C*E)*(δ*F) := by gcongr
      _ = _ := by ring
  have h₂ : |(r-A*X)*(B*T)| ≤ L := by
    rw [abs_mul]
    refine (mul_le_mul hr hv (abs_nonneg _) (by positivity)).trans ?_
    calc
      _ ≤ δ*E*(K^2*C)*F := le_trans (by gcongr : δ*E*(C*K) ≤ δ*E*(K^2*C))
        (le_mul_of_one_le_right (by positivity) hf)
      _ = L := by unfold L;ring
  have h₃ : |(A*X)*(s-B*T)| ≤ L := by
    rw [abs_mul]
    refine (mul_le_mul hu hs (abs_nonneg _) (by positivity)).trans ?_
    calc
      _ ≤ K^2*C*(δ*F)*E := le_trans (by gcongr : C*K*(δ*F) ≤ K^2*C*(δ*F))
        (le_mul_of_one_le_right (by positivity) he)
      _ = L := by unfold L;ring
  have h₄ : |A*Y*(B*W)| ≤ L := by
    refine hw.trans ?_
    calc
      _ ≤ K*δ*(C*K)*(E*F) := le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le he hf)
      _ = L := by unfold L;ring
  rw [hx]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) h₄).trans ?_)
  refine (add_le_add (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃) le_rfl).trans ?_
  unfold L
  exact le_of_eq (by ring)

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15PeakPairs

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal
noncomputable section

open R15Gram

def pairRange (A B M V : ℕ) := (A*B+M*V:ℕ)

def pairs (A B M V : ℕ) : Finset (ℤ × ℤ) :=
  let R := (pairRange A B M V:ℤ)
  ((Icc (-R) R) ×ˢ (Icc (-R) R)).filter fun p =>
    p.1*p.2 ≠ 0 ∧ p.1*p.2 ≡ (A:ℤ)*B [ZMOD (M:ℤ)] ∧
      |p.1*p.2 - (A:ℤ)*B| ≤ (M:ℤ)*V

theorem mem_pairs {A B M V : ℕ} {p : ℤ × ℤ} :
    p ∈ pairs A B M V ↔ p.1*p.2 ≠ 0 ∧ p.1*p.2 ≡ (A:ℤ)*B [ZMOD (M:ℤ)] ∧
      |p.1*p.2 - (A:ℤ)*B| ≤ (M:ℤ)*V := by
  unfold pairs
  dsimp only
  rw [mem_filter,and_iff_right_iff_imp]
  rintro ⟨hne,_,h⟩
  have hp : |p.1*p.2| ≤ (pairRange A B M V:ℤ) := by
    unfold pairRange
    push_cast
    have ha := abs_le.mp h
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ (A:ℤ)*B by positivity]
  have hx : 1 ≤ |p.1| := Int.one_le_abs (left_ne_zero_of_mul hne)
  have hy : 1 ≤ |p.2| := Int.one_le_abs (right_ne_zero_of_mul hne)
  rw [abs_mul] at hp
  exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp
    ((le_mul_of_one_le_right (abs_nonneg _) hy).trans hp)),mem_Icc.mpr (abs_le.mp
    ((le_mul_of_one_le_left (abs_nonneg _) hx).trans hp))⟩

theorem pairs_card {A B M V D : ℕ} (hM : 0 < M)
    (ht : ∀ n : ℕ, 0 < n → n ≤ pairRange A B M V → n.divisors.card ≤ D) :
    (pairs A B M V).card ≤ (2*V+1)*(2*D) := by
  refine pair_card _ (A:=(A:ℤ)*B) hM (fun _ hp => (mem_pairs.mp hp).1)
    (fun _ hp => (mem_pairs.mp hp).2.1) (fun p hp => ?_) (fun p hp => ?_)
  · exact_mod_cast (mem_pairs.mp hp).2.2
  · obtain ⟨hne,_,h⟩ := mem_pairs.mp hp
    apply ht _ (Int.natAbs_pos.mpr hne)
    have hh : |p.1*p.2| ≤ (pairRange A B M V:ℤ) := by
      unfold pairRange
      push_cast
      obtain ⟨ha,hb⟩ := abs_le.mp h
      rw [abs_le]
      constructor <;> linarith [show 0 ≤ (A:ℤ)*B by positivity]
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh

def fee (K C D : ℝ) (i j : ℕ) := ⌈4*K^2*C/D*(2:ℝ)^i*2^j⌉₊

structure Scale (q M L A B l : ℕ) [NeZero q] (a b K C D : ℝ) : Prop where
  mul : q = M*L
  large : 0 < L
  modpos : 0 < M
  apos : 0 < A
  bpos : 0 < B
  aC : (A:ℝ) ≤ C
  bC : (B:ℝ) ≤ C
  d1 : 1 ≤ D
  d2 : D ≤ (2:ℝ)^l
  k1 : 1 ≤ K
  m : (M:ℝ)/D ≤ K*C
  size : (A:ℝ)*L*b*D ≤ K
  nz : ∀ {p u}, projected (q:=q) M A B p u → p.1*p.2 ≠ 0
  lo : 0 < a
  hi : a ≤ b
  ratio : b ≤ K^2*a

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15PeakHit

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal
noncomputable section
open R15Gram
variable {q M L A B l : ℕ} [NeZero q] {a b K C D : ℝ}

def angle (A L q : ℕ) (u : (ZMod q)ˣ) (x : ℝ) :=
  (A:ℝ)*L*(x-shift q u)

def halfWidth (D : ℝ) (A L i : ℕ) := mesh D i / (A*L:ℝ)
def middle (A q : ℕ) (r : ℤ) := (r:ℝ)/(A*q:ℝ)

namespace Scale
variable (h : Scale q M L A B l a b K C D)
include h

theorem center {i : ℕ} {x : ℝ} {r : ℤ} (hr : |(r:ℝ)-A*(q*x)| ≤ M*mesh D i) :
    |x-middle A q r| ≤ halfWidth D A L i := by
  have hq := h.mul
  have hp : 0 < (A:ℝ) := Nat.cast_pos.mpr h.apos
  have ht : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr h.large
  rw [middle,← mul_le_mul_iff_left₀ (mul_pos hp ht),← abs_of_pos (mul_pos hp ht),← abs_mul,
    abs_of_pos (mul_pos hp ht),sub_mul,div_mul_cancel₀ _ (by positivity)]
  rw [abs_sub_comm,show x*(A*q:ℝ)=A*(q*x) by ring]
  refine hr.trans (le_of_eq ?_)
  have hh : (q:ℝ) = (M:ℝ)*L := by exact_mod_cast hq
  rw [halfWidth,hh]
  field_simp

theorem attach {x x' y y' : ℝ} (ht : Return (q*x) (q*x') (q*y) (q*y') K) (hy : y ≤ b)
    {i j : ℕ} {r s : ℤ} {u : (ZMod q)ˣ}
    (hr : contact M A (u:ZMod q).val D i (q*x) r)
    (hs : contact M B ((u⁻¹:(ZMod q)ˣ):ZMod q).val D j (q*x') s) :
    (r,s) ∈ pairs A B M (fee K C D i j) := by
  have hd := zero_lt_one.trans_le h.d1
  have hm : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.modpos.ne'
  have hq : (q:ℝ) = (M:ℝ)*L := by exact_mod_cast h.mul
  have hy' : (A:ℝ)*(q*y) ≤ K*(M/D) := by
    rw [hq,← mul_div_assoc,le_div_iff₀ hd]
    calc
      _ = (A*L*y*D)*M := by ring
      _ ≤ K*M := mul_le_mul_of_nonneg_right
        (le_trans (by gcongr : (A:ℝ)*L*y*D ≤ A*L*b*D) h.size) (by positivity)
  have he (k : ℕ) : (M:ℝ)*mesh D k = M/D*(2:ℝ)^k := by unfold mesh;ring
  have hb := ht.short (Nat.cast_nonneg A) (Nat.cast_nonneg B) h.aC h.bC
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=i))
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j))
    (by positivity) h.m hy' (hr.2.trans_eq (he i)) (hs.2.trans_eq (he j))
  have hp : projected M A B (r,s) u := ⟨hr.1,hs.1⟩
  refine mem_pairs.mpr ⟨h.nz hp,projected_mul (show M ∣ q from ⟨L,h.mul⟩) hp,?_⟩
  have hfee : 4*K^2*C/D*(2:ℝ)^i*2^j ≤ fee K C D i j := Nat.le_ceil _
  have hw : |(r:ℝ)*s-(A:ℝ)*B| ≤ M*(fee K C D i j:ℝ) := by
    refine hb.trans ?_
    convert mul_le_mul_of_nonneg_left hfee (Nat.cast_nonneg M) using 1
    ring
  exact_mod_cast hw

theorem hit {x x' y y' : ℝ} (ht : Return (q*x) (q*x') (q*y) (q*y') K) (hy : y ≤ b)
    (u : (ZMod q)ˣ) :
    ∃ i ∈ range (l+1), ∃ j ∈ range (l+1), ∃ p ∈ pairs A B M (fee K C D i j),
      projected M A B p u ∧ |x-middle A q p.1| ≤ halfWidth D A L i ∧
      peak D (angle A L q u x) ≤ 2/(2:ℝ)^i ∧
      peak D (angle B L q u⁻¹ x') ≤ 2/(2:ℝ)^j := by
  obtain ⟨i,hi,hi',hpi⟩ := peak_mesh h.d1 h.d2 (angle A L q u x)
  obtain ⟨j,hj,hj',hpj⟩ := peak_mesh h.d1 h.d2 (angle B L q u⁻¹ x')
  obtain ⟨r,hr⟩ := contact_of_angle h.modpos h.large h.mul A u D i x hi'
  obtain ⟨s,hs⟩ := contact_of_angle h.modpos h.large h.mul B u⁻¹ D j x' hj'
  exact ⟨i,hi,j,hj,(r,s),h.attach ht hy hr hs,⟨hr.1,hs.1⟩,h.center hr.2,hpi,hpj⟩
end Scale
end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15PeakCover

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal
noncomputable section
open R15Gram
variable {q M L A B l : ℕ} [NeZero q] {a b K C D : ℝ}

open MeasureTheory

 
 
def Cover {I : Type} [Fintype I] (P : I → ℝ → ℝ → Prop) (c : ℝ) : Prop :=
  ∃ f : I → ℝ → ℝ, (∀ i, Integrable (f i)) ∧ (∀ i x, 0 ≤ f i x) ∧
    (∑ i, ∫ x, f i x) ≤ c ∧ ∀ i x y, P i x y → y ≤ f i x

namespace Cover
variable {I J : Type} [Fintype I] {P Q : I → ℝ → ℝ → Prop} {v w : ℝ}

theorem mono (h : Cover P v) (hp : ∀ i x y, Q i x y → P i x y) (hv : v ≤ w) : Cover Q w := by
  obtain ⟨f,hf,hn,hv',hP⟩ := h
  exact ⟨f,hf,hn,hv'.trans hv,fun i x y hy => hP i x y (hp i x y hy)⟩

theorem cost (h : Cover P v) (hv : v ≤ w) : Cover P w := h.mono (fun _ _ _ h => h) hv

theorem charge (h : Cover P v) {f : I → ℝ → ℝ} (hf : ∀ i, Integrable (f i))
    (hp : ∀ i x, 0 < f i x → P i x (f i x)) :
    (∑ i, ∫ x, f i x) ≤ v := by
  obtain ⟨g,hg,hn,hc,hP⟩ := h
  refine le_trans (sum_le_sum fun i _ => integral_mono (hf i) (hg i) fun x => ?_) hc
  rcases le_or_gt (f i x) 0 with hh|hh
  · exact hh.trans (hn _ _)
  exact hP _ _ _ (hp i x hh)

theorem collect {S : Finset J} {c : J → ℝ} {R : J → I → ℝ → ℝ → Prop}
    (h : ∀ j ∈ S, Cover (R j) (c j))
    (hp : ∀ i x y, P i x y → ∃ j ∈ S, R j i x y) :
    Cover P (∑ j ∈ S, c j) := by
  classical
  unfold Cover at h
  choose! f hf hn hc hP using h
  refine ⟨fun i x => ∑ j ∈ S, f j i x,fun i => integrable_finsetSum _ fun j hj => hf j hj i,
    fun i x => sum_nonneg fun j hj => hn j hj i x,?_,?_⟩
  · simp_rw [fun i => integral_finsetSum S (fun j hj => hf j hj i)]
    rw [sum_comm]
    exact sum_le_sum hc
  · intro i x y hy
    obtain ⟨j,hj,he⟩ := hp i x y hy
    exact (hP j hj i x y he).trans (single_le_sum (fun k hk => hn k hk i x) hj)

theorem strip (U : Finset I) (d r H : ℝ) (hd : 0 ≤ d) (hH : 0 ≤ H)
    (hp : ∀ i x y, P i x y → i ∈ U ∧ |x-r| ≤ d ∧ y ≤ H) :
    Cover P (U.card * (2*d*H)) := by
  classical
  let J := Set.Icc (r-d) (r+d)
  let g : ℝ → ℝ := J.indicator (fun _ => H)
  have hi : Integrable g := (integrableOn_const (s:=J) (μ:=volume)
    (C:=H) (by simp [J])).integrable_indicator measurableSet_Icc
  have he : (∫ x, g x) = 2*d*H := by
    unfold g J
    rw [integral_indicator measurableSet_Icc,setIntegral_const,
      smul_eq_mul,Real.volume_real_Icc_of_le (by linarith)]
    ring
  refine ⟨fun i => if i ∈ U then g else 0,fun i => ?_,fun i x => ?_,?_,?_⟩
  · dsimp only
    split
    · exact hi
    · simp
  · dsimp only
    split
    · exact Set.indicator_nonneg (fun _ _ => hH) _
    · exact le_rfl
  · simp_rw [apply_ite (fun f : ℝ → ℝ => ∫ x, f x),he]
    simp
  · intro i x y hy
    obtain ⟨hu,hx,hh⟩ := hp i x y hy
    have hj : x ∈ J := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp hx
      exact ⟨by linarith,by linarith⟩
    dsimp only
    rw [ite_eq_left hu,show g x = H from Set.indicator_of_mem hj _]
    exact hh
end Cover
end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15PeakPay

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal
noncomputable section
open R15Gram
variable {q M L A B l : ℕ} [NeZero q] {a b K C D : ℝ}

open MeasureTheory

abbrev Idx := ℕ × ℕ
def grids (l : ℕ) := range (l+1) ×ˢ range (l+1)
def grow (j : Idx) := (2:ℝ)^j.1 * 2^j.2
def spots (A B M : ℕ) (K C D : ℝ) (j : Idx) :=
  pairs A B M (fee K C D j.1 j.2)
def countCost (K C D : ℝ) (τ : ℕ) := (8*K^2*C/D+3)*(2*τ)
def divisorBudget (A B M l : ℕ) (K C D : ℝ) (τ : ℕ) : Prop :=
  ∀ j ∈ grids l, ∀ n : ℕ, 0 < n → n ≤ pairRange A B M (fee K C D j.1 j.2) →
    n.divisors.card ≤ τ

theorem grow_one (j : Idx) : 1 ≤ grow j := by
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))

theorem spots_card {τ : ℕ} (hm : 0 < M) (ht : divisorBudget A B M l K C D τ)
    (hc : 0 ≤ C) (hd : 0 < D) {j : Idx} (hj : j ∈ grids l) :
    ((spots A B M K C D j).card:ℝ) ≤ countCost K C D τ * grow j := by
  have hc' := Nat.cast_le (α:=ℝ) |>.mpr (pairs_card hm (ht j hj))
  refine hc'.trans ?_
  push_cast
  rw [countCost,mul_right_comm _ (2*(τ:ℝ))]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hg := grow_one j
  have hle : (fee K C D j.1 j.2:ℝ) < 4*K^2*C/D*2^j.1*2^j.2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  unfold grow at *
  simp only [div_eq_mul_inv] at hle ⊢
  linarith

def edge (D : ℝ) (A L : ℕ) (j : Idx) := halfWidth D A L j.1
def tip (A q : ℕ) (p : ℤ × ℤ) := middle A q p.1

theorem Cover.grid {I : Type} [Fintype I] {J : Type}
    (S : Finset J) (U : J → Finset I) (d H G : ℝ) (r : J → ℝ) (hd : 0 ≤ d) (hh : 0 ≤ H)
    (hg : ∀ p ∈ S, ((U p).card:ℝ) ≤ G)
    {P : I → ℝ → ℝ → Prop}
    (hp : ∀ i x y, P i x y → ∃ p ∈ S, i ∈ U p ∧ |x-r p| ≤ d ∧ y ≤ H) :
    Cover P (S.card * G * (2*d*H)) := by
  have hh' := Cover.collect (P:=P) (R:=fun p i x y => i ∈ U p ∧ |x-r p| ≤ d ∧ y ≤ H)
    (S:=S) (c:=fun p => (U p).card * (2*d*H))
    (fun p _ => Cover.strip (U p) d (r p) H hd hh (fun _ _ _ h => h)) hp
  exact hh'.cost (calc
    _ ≤ ∑ _ ∈ S, G*(2*d*H) := sum_le_sum fun p h =>
      mul_le_mul_of_nonneg_right (hg p h) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring)

def basicCost (D : ℝ) (A L : ℕ) := 1 / (D*A*L)

theorem edge_mul {H : ℝ} (i : Idx) :
    grow i * (2*edge D A L i * (H/(2:ℝ)^i.1/grow i)) = 2 * basicCost D A L * H := by
  unfold grow edge halfWidth mesh basicCost
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem Cover.batch {I : Type} [Fintype I] {J : Type} {S : Finset J} {P : I → ℝ → ℝ → Prop}
    {R : J → I → ℝ → ℝ → Prop} {v : ℝ} (h : ∀ j ∈ S, Cover (R j) v)
    (hp : ∀ i x y, P i x y → ∃ j ∈ S, R j i x y) :
    Cover P (S.card*v) := by
  simpa only [sum_const,nsmul_eq_mul] using Cover.collect (c:=fun _ => v) h hp

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15PeakGrid

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal
noncomputable section
open R15Gram
variable {q M L A B l : ℕ} [NeZero q] {a b K C D : ℝ}

open MeasureTheory
variable {N R z τ : ℕ} {H : ℝ}

def gridCost (K C D H : ℝ) (q z A L τ : ℕ) : ℝ :=
  countCost K C D τ * countCost K C D τ * q.gcd (z*A) * (2 * basicCost D A L * H)

def boxCost (D H : ℝ) (q M N L A B : ℕ) [NeZero q] (K C : ℝ) (i j : Idx)
    (u : (ZMod q)ˣ) (x v : ℝ) : Prop :=
  ∃ p ∈ spots A B M K C D i ×ˢ spots A B N K C D j, u ∈ lifts q M N A B p ∧
    |x-tip A q p.1| ≤ edge D A L i ∧ v ≤ H/(2:ℝ)^i.1/grow i/grow j

theorem box_cover (hs : Scale q M L A B l a b K C D) (ht : Scale q N R A B l a b K C D)
    (hq : q = z * M.lcm N) (hτ : divisorBudget A B M l K C D τ)
    (hτ' : divisorBudget A B N l K C D τ) (hh : 0 ≤ H)
    {i j : Idx} (hi : i ∈ grids l) (hj : j ∈ grids l) :
    Cover (boxCost D H q M N L A B K C i j) (gridCost K C D H q z A L τ) := by
  let S := spots A B M K C D i ×ˢ spots A B N K C D j
  have hd := zero_lt_one.trans_le hs.d1
  have hc := (Nat.cast_nonneg A).trans hs.aC
  have hr : 0 ≤ edge D A L i := by unfold edge halfWidth mesh; positivity
  have hv : 0 ≤ H/(2:ℝ)^i.1/grow i/grow j := by unfold grow; positivity
  have h := Cover.grid (P:=boxCost D H q M N L A B K C i j) S (lifts q M N A B) _ _
    (q.gcd (z*A)) (fun p => tip A q p.1) hr hv (fun p _ => Nat.cast_le.mpr (lift_card hq _ _ _))
    (fun _ _ _ e => e)
  apply h.cost
  unfold S
  rw [card_product,Nat.cast_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (spots_card hs.modpos hτ hc hd hi) (spots_card ht.modpos hτ' hc hd hj)
      (by positivity) (by unfold countCost grow;positivity)) (by positivity)) (by positivity)) ?_
  unfold gridCost
  rw [← edge_mul (i:=i)]
  have hp := zero_lt_one.trans_le (grow_one j)
  apply le_of_eq
  field_simp
  <;> ring

def Both (q M N L A B l : ℕ) [NeZero q] (K C D H : ℝ) (u : (ZMod q)ˣ) (x v : ℝ) :=
  ∃ i ∈ grids l, ∃ j ∈ grids l, boxCost D H q M N L A B K C i j u x v

def totalCost (K C D H : ℝ) (q z A L l τ : ℕ) :=
  ((grids l).card:ℝ)*((grids l).card*gridCost K C D H q z A L τ)

theorem both_cover (hs : Scale q M L A B l a b K C D) (ht : Scale q N R A B l a b K C D)
    (hq : q = z * M.lcm N) (hτ : divisorBudget A B M l K C D τ)
    (hτ' : divisorBudget A B N l K C D τ) (hh : 0 ≤ H) :
    Cover (Both q M N L A B l K C D H) (totalCost K C D H q z A L l τ) := by
  exact Cover.batch (S:=grids l) (R:=fun i u x v =>
    ∃ j ∈ grids l, boxCost D H q M N L A B K C i j u x v)
    (fun i hi => Cover.batch (S:=grids l) (R:=fun j => boxCost D H q M N L A B K C i j)
      (fun _ hj => box_cover hs ht hq hτ hτ' hh hi hj) (fun _ _ _ e => e)) (fun _ _ _ e => e)

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15PeakMixed

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal
noncomputable section
open R15Gram
variable {q M L A B l : ℕ} [NeZero q] {a b K C D : ℝ}

open MeasureTheory
variable {N R z τ : ℕ} {H : ℝ}

def doublePeak (q L R A : ℕ) (D : ℝ) (u : (ZMod q)ˣ) (x : ℝ) :=
  peak D (angle A L q u x)^2 * peak D (angle A R q u x)

theorem doublePeak_pos (q L R A : ℕ) (D : ℝ) (u : (ZMod q)ˣ) (x : ℝ) :
    0 < doublePeak q L R A D u x :=
  mul_pos (pow_pos (peak_pos _ _) _) (peak_pos _ _)

set_option maxHeartbeats 600000 in
theorem both_hit (hs : Scale q M L A B l a b K C D) (ht : Scale q N R A B l a b K C D)
    {x x' y y' : ℝ} (h : Return (q*x) (q*x') (q*y) (q*y') K) (hy : y ≤ b)
    (u : (ZMod q)ˣ) (hh : 0 ≤ H) {v : ℝ}
    (hv : v ≤ H * doublePeak q L R A D u x * doublePeak q L R B D u⁻¹ x') :
    Both q M N L A B l K C D (64*H) u x v := by
  classical
  obtain ⟨i,hi,j,hj,p,hp,hp',he,h₁,h₂⟩ := hs.hit h hy u
  obtain ⟨m,hm,n,hn,r,hr,hr',_,h₃,h₄⟩ := ht.hit h hy u
  have hh' : u ∈ lifts q M N A B (p,r) := mem_filter.mpr ⟨mem_univ _,hp',hr'⟩
  refine ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,(m,n),mem_product.mpr ⟨hm,hn⟩,
    (p,r),mem_product.mpr ⟨hp,hr⟩,hh',he,hv.trans ?_⟩
  have h₅ := peak_pos D (angle A L q u x)
  have h₆ := peak_pos D (angle A R q u x)
  have h₇ := peak_pos D (angle B L q u⁻¹ x')
  have h₈ := peak_pos D (angle B R q u⁻¹ x')
  unfold doublePeak grow
  calc
    _ ≤ H*((2/(2:ℝ)^i)^2*(2/(2:ℝ)^m))*((2/(2:ℝ)^j)^2*(2/(2:ℝ)^n)) := by gcongr
    _ ≤ _ := by
      dsimp only
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=j) (by norm_num : (1:ℝ) ≤ 2)) hh]

theorem mixed_inner (hs : Scale q M L A B l a b K C D) (ht : Scale q N R A B l a b K C D)
    (hq : q = z * M.lcm N) (hτ : divisorBudget A B M l K C D τ)
    (hτ' : divisorBudget A B N l K C D τ) (hh : 0 ≤ H) {y : ℝ} (hy : y ∈ Set.Icc a b)
    {f : (ZMod q)ˣ → ℝ → ℝ} (hf : ∀ u, Integrable (f u))
    (hp : ∀ u x, 0 < f u x → let t := (q:ℝ)^2*(x^2+y^2)
      y/t ∈ Set.Icc a b ∧ f u x ≤ H * doublePeak q L R A D u x * doublePeak q L R B D u⁻¹ (x/t)) :
    (∑ u, ∫ x, f u x) ≤ totalCost K C D (64*H) q z A L l τ := by
  refine (both_cover hs ht hq hτ hτ' (by positivity : 0 ≤ 64*H)).charge hf ?_
  intro u x hx
  obtain ⟨h₁,h₂⟩ := hp u x hx
  have hr := return_of_band hs.lo (Nat.cast_pos.mpr (NeZero.pos q)) hs.k1 hs.ratio hy h₁
  exact both_hit hs ht hr hy.2 u hh h₂

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15PeakHeight

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal
noncomputable section
open R15Gram
variable {q M L A B l : ℕ} [NeZero q] {a b K C D : ℝ}

open MeasureTheory
open scoped UpperHalfPlane
variable {s t : ℍ → ℂ} {U V Z : ℝ}

structure Bound (s : ℍ → ℂ) (F : ℝ → ℝ) (a b U : ℝ) : Prop where
  cont : Continuous s
  supp : Supported s a b
  nn : 0 ≤ U
  pointwise : ∀ x y : ℝ, y ∈ Set.Icc a b → ‖s (point x y)‖ ≤ U * F x

def costAt (s t : ℍ → ℂ) (a b : ℝ) (q : ℕ) [NeZero q] :=
  ∑ u : (ZMod q)ˣ, ∫ y in Set.Icc a b, (y^2)⁻¹ * ∫ x, mixedKernel s t q u y x

theorem by_height {F G : ℝ → ℝ} (h : Bound s F a b U) (h' : Bound t G a b V)
    (ha : 0 < a) (hb : a ≤ b) (hz : 0 ≤ Z)
    (hi : ∀ y ∈ Set.Icc a b, ∀ f : (ZMod q)ˣ → ℝ → ℝ, (∀ u, Integrable (f u)) →
      (∀ u x, 0 < f u x → let d := (q:ℝ)^2*(x^2+y^2)
        y/d ∈ Set.Icc a b ∧ f u x ≤ U*V * F (x-shift q u) * G (shift q u⁻¹-x/d)) →
      (∑ u, ∫ x, f u x) ≤ Z) :
    costAt s t a b q ≤ b * (a^2)⁻¹ * Z := by
  have hf (u : (ZMod q)ˣ) := mixed_orbital_integrable ha h.cont h'.cont h.supp h'.supp u
  unfold costAt
  rw [← integral_finsetSum _ (fun u _ => hf u)]
  have hi' : IntegrableOn (fun _ => (a^2)⁻¹*Z) (Set.Icc a b) volume :=
    integrableOn_const (by simp)
  refine (integral_mono_ae (integrable_finsetSum _ (fun u _ => hf u)) hi' ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hy' := ha.trans_le hy.1
    simp only [←Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left
      (hi y hy (fun u => mixedKernel s t q u y)
        (fun u => mixed_integrable ha h.cont h'.cont h.supp h'.supp u hy') ?_)
      (by positivity : 0 ≤ (y^2)⁻¹)) ?_
    · intro u x hx
      let d := (q:ℝ)^2*(x^2+y^2)
      have hq := NeZero.pos q
      have hd : 0 < d := by unfold d;positivity
      have he : y/d ∈ Set.Icc a b := by
        by_contra hne
        have h₀ := h'.supp (point (shift q u⁻¹-x/d) (y/d)) (by rw [point_im _ (by positivity)];exact hne)
        change 0 < ‖s _‖ * ‖t (point (shift q u⁻¹-x/d) (y/d))‖ at hx
        simp [h₀] at hx
      refine ⟨he,?_⟩
      have h₁ := h.pointwise (x-shift q u) y hy
      have h₂ := h'.pointwise (shift q u⁻¹-x/d) (y/d) he
      exact (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans_eq (by ring)
    · exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
        (pow_le_pow_left₀ ha.le hy.1 2)) hz
  · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hb,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_self _ ha.le)
      (by positivity)) hz

def two (A L R : ℕ) (D x : ℝ) := peak D (A*L*x)^2 * peak D (A*R*x)

theorem mixed_cost {N R z τ : ℕ}
    (hs : Scale q M L A B l a b K C D) (ht : Scale q N R A B l a b K C D)
    (hq : q = z * M.lcm N) (hτ : divisorBudget A B M l K C D τ)
    (hτ' : divisorBudget A B N l K C D τ)
    (h : Bound s (two A L R D) a b U) (h' : Bound t (fun x => two B L R D (-x)) a b V) :
    costAt s t a b q ≤ b * (a^2)⁻¹ * totalCost K C D (64*(U*V)) q z A L l τ := by
  have hH := mul_nonneg h.nn h'.nn
  have hd := zero_lt_one.trans_le hs.d1
  have hc := (Nat.cast_nonneg A).trans hs.aC
  refine by_height h h' hs.lo hs.hi (by unfold totalCost gridCost basicCost countCost;positivity) ?_
  intro y hy f hf hp
  apply mixed_inner hs ht hq hτ hτ' hH hy hf
  intro u x hx
  have h₀ := hp u x hx
  dsimp only at h₀ ⊢
  rw [neg_sub] at h₀
  exact h₀

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15PeakSingle

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal
noncomputable section
open R15Gram
variable {q M L A B l : ℕ} [NeZero q] {a b K C D : ℝ}

open MeasureTheory
open scoped UpperHalfPlane
variable {s t : ℍ → ℂ} {U V H : ℝ} {τ : ℕ}

def oneBox (q A B : ℕ) [NeZero q] (K C D H : ℝ) (i : Idx)
    (u : (ZMod q)ˣ) (x v : ℝ) : Prop :=
  ∃ p ∈ spots A B q K C D i, u ∈ lifts q q q A B (p,p) ∧
    |x-tip A q p| ≤ edge D A 1 i ∧ v ≤ H/(2:ℝ)^i.1/grow i

def singleCost (K C D H : ℝ) (q A l τ : ℕ) :=
  ((grids l).card:ℝ)*(countCost K C D τ * q.gcd A * (2 * basicCost D A 1 * H))

theorem single_cover (hs : Scale q q 1 A B l a b K C D) (hτ : divisorBudget A B q l K C D τ)
    (hh : 0 ≤ H) :
    Cover (fun u x v => ∃ i ∈ grids l, oneBox q A B K C D H i u x v) (singleCost K C D H q A l τ) := by
  refine Cover.batch (S:=grids l) (R:=oneBox q A B K C D H) (fun i hi => ?_) (fun _ _ _ e => e)
  have hd := zero_lt_one.trans_le hs.d1
  have hc := (Nat.cast_nonneg A).trans hs.aC
  have hr : 0 ≤ edge D A 1 i := by unfold edge halfWidth mesh;positivity
  have hv : 0 ≤ H/(2:ℝ)^i.1/grow i := by unfold grow;positivity
  have hg (p : ℤ × ℤ) : (lifts q q q A B (p,p)).card ≤ q.gcd A := by
    simpa using lift_card (q:=q) (M:=q) (N:=q) (z:=1) (by simp) A B (p,p)
  have h := Cover.grid (P:=oneBox q A B K C D H i) (spots A B q K C D i)
    (fun p => lifts q q q A B (p,p)) _ _ (q.gcd A) (tip A q) hr hv
    (fun p _ => Nat.cast_le.mpr (hg p)) (fun _ _ _ e => e)
  apply h.cost
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (spots_card hs.modpos hτ hc hd hi) (by positivity : 0 ≤ (q.gcd A:ℝ))) (by positivity)) ?_
  rw [← edge_mul (i:=i)]
  exact le_of_eq (by ring)

def single (A : ℕ) (D x : ℝ) := peak D (A*x)^2

theorem single_cost (hs : Scale q q 1 A B l a b K C D) (hτ : divisorBudget A B q l K C D τ)
    (h : Bound s (single A D) a b U) (h' : Bound t (fun x => single B D (-x)) a b V) :
    costAt s t a b q ≤ b * (a^2)⁻¹ * singleCost K C D (16*(U*V)) q A l τ := by
  classical
  have hH := mul_nonneg h.nn h'.nn
  have hd := zero_lt_one.trans_le hs.d1
  have hc := (Nat.cast_nonneg A).trans hs.aC
  refine by_height h h' hs.lo hs.hi (by unfold singleCost basicCost countCost;positivity) ?_
  intro y hy f hf hp
  apply (single_cover hs hτ (by positivity : 0 ≤ 16*(U*V))).charge hf
  intro u x hx
  obtain ⟨hy',hv⟩ := hp u x hx
  have hr := return_of_band hs.lo (Nat.cast_pos.mpr (NeZero.pos q)) hs.k1 hs.ratio hy hy'
  obtain ⟨i,hi,j,hj,p,hp,hp',he,h₁,h₂⟩ := hs.hit hr hy.2 u
  have hu : u ∈ lifts q q q A B (p,p) := mem_filter.mpr ⟨mem_univ _,hp',hp'⟩
  refine ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,p,hp,hu,he,hv.trans ?_⟩
  simp only [angle,Nat.cast_one,mul_one] at h₁ h₂
  simp only [single,neg_sub,grow]
  calc
    _ ≤ U*V*(2/(2:ℝ)^i)^2*(2/(2:ℝ)^j)^2 := by
      have h₁' := pow_le_pow_left₀ (peak_pos _ _).le h₁ 2
      have h₂' := pow_le_pow_left₀ (peak_pos _ _).le h₂ 2
      exact mul_le_mul (mul_le_mul_of_nonneg_left h₁' hH) h₂' (sq_nonneg _) (by positivity)
    _ ≤ _ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=j) (by norm_num : (1:ℝ) ≤ 2)) hH]

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16GramLeft

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open scoped UpperHalfPlane MatrixGroups Pointwise Classical
noncomputable section

def leftBand (J : ℝ) : Finset ℕ := Finset.Icc ⌈J/2⌉₊ ⌊2*J⌋₊

def leftFreq (k : ℕ) (J : ℝ) := (leftBand J).image (2^k * ·)

def leftCoeff (χ : ℝ → ℂ) (ξ J : ℝ) (r : ℤ) (e k n : ℕ) :=
  let m := n/2^k
  χ (m/J) * spectralPhase ξ (Real.log (m/J)) * cuspPhase m (r/e)

def leftSeed (ε : ℤ) (T d : ℝ) (χ : ℝ → ℂ) (ξ J : ℝ) (r : ℤ) (e k : ℕ) :=
  packet ε (R15Spec.profile T d) (leftFreq k J) (leftCoeff χ ξ J r e k)

theorem mem_leftBand {J : ℝ} (hJ : 0 < J) {m : ℕ} :
    m ∈ leftBand J ↔ J/2 ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*J := by
  rw [leftBand,Finset.mem_Icc,Nat.ceil_le,Nat.le_floor_iff (by positivity)]

theorem leftFreq_range {J : ℝ} (hJ : 0 < J) {k n : ℕ} (hn : n ∈ leftFreq k J) :
    2^k*J/2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*(2^k*J) := by
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨h₁,h₂⟩ := (mem_leftBand hJ).mp hm
  push_cast
  rw [mul_div_assoc,mul_left_comm (2:ℝ) (2^k)]
  exact ⟨by gcongr,by gcongr⟩

theorem leftCoeff_mul (χ : ℝ → ℂ) (ξ J : ℝ) (r : ℤ) (e k m : ℕ) :
    leftCoeff χ ξ J r e k (2^k*m) =
    χ (m/J) * spectralPhase ξ (Real.log (m/J)) * cuspPhase m (r/e) := by
  simp only [leftCoeff,Nat.mul_div_cancel_left _ (by positivity : 0 < (2:ℕ)^k)]

theorem leftBand_signed {J : ℝ} (hJ : 0 < J) (f : ℤ → ℂ)
    (hf : ∀ m : ℤ, (m:ℝ)/J ∉ Set.Icc (1/2:ℝ) 2 → f m = 0) :
    (∑ m∈leftBand J, f m) = ∑ m∈Finset.Icc (-⌈2*J⌉) ⌈2*J⌉, f m := by
  have hc := Int.le_ceil (2*J)
  have h : Set.InjOn (fun m : ℕ => (m:ℤ)) ↑(leftBand J) :=
    fun _ _ _ _ e => Int.ofNat_injective e
  rw [← Finset.sum_image h]
  apply Finset.sum_subset
  · intro i hi
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h₁,h₂⟩ := (mem_leftBand hJ).mp hm
    rw [Finset.mem_Icc]
    exact_mod_cast (show -(⌈2*J⌉:ℝ) ≤ (m:ℝ) ∧ (m:ℝ) ≤ (⌈2*J⌉:ℝ) from
      ⟨by linarith,by linarith⟩)
  · intro i _ hi
    apply hf
    intro hx
    have h₁ := (le_div_iff₀ hJ).mp hx.1
    have h₂ := (div_le_iff₀ hJ).mp hx.2
    have hi₀ : 0 ≤ i := by exact_mod_cast (show (0:ℝ) ≤ (i:ℝ) by linarith)
    have he : (i.toNat:ℝ) = i := by exact_mod_cast Int.toNat_of_nonneg hi₀
    exact hi (Finset.mem_image.mpr ⟨i.toNat,(mem_leftBand hJ).mpr
      ⟨by linarith,by linarith⟩,Int.toNat_of_nonneg hi₀⟩)

theorem peak_neg_eq (D x : ℝ) : peak D (-x) = peak D x := by
  have h (y : ℝ) : |-y - (round (-y):ℝ)| ≤ |y - (round y:ℝ)| := by
    refine (round_le (-y) (-round y)).trans_eq ?_
    rw [Int.cast_neg,show -y - -(round y:ℝ) = -(y-round y) by ring,abs_neg]
  have he := le_antisymm (h x) (by simpa using h (-x))
  simp only [peak,he]

theorem peak_rational {D : ℝ} (hD : 0 ≤ D) {e : ℕ} (he : 0 < e) (r : ℤ) (x : ℝ) :
    peak D (x + r/e) ≤ peak (D/e) (e*x) := by
  have he' : 0 < (e:ℝ) := Nat.cast_pos.mpr he
  apply inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  apply max_le_max le_rfl
  calc
    _ ≤ D/e * |e*x - ((e * round (x+r/e) - r:ℤ):ℝ)| :=
      mul_le_mul_of_nonneg_left (round_le _ _) (by positivity)
    _ = _ := by
      rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,
        show (e:ℝ)*x - (e * (round (x+r/e):ℝ) - r) = e*(x+r/e-round (x+r/e)) by field_simp;ring,
        abs_mul,abs_of_pos he']
      field_simp

theorem peak_rational_signed {D : ℝ} (hD : 0 ≤ D) {e : ℕ} (he : 0 < e) (r : ℤ)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (k : ℕ) (x : ℝ) :
    peak D (ε*(2:ℝ)^k*x + r/e)^2 ≤ single (2^k*e) (D/e) x := by
  refine (pow_le_pow_left₀ (peak_pos _ _).le (peak_rational hD he r _) 2).trans_eq ?_
  unfold single
  push_cast
  rcases hε with rfl|rfl
  · congr 2
    push_cast
    ring
  · rw [show (e:ℝ) * ((↑(-1:ℤ):ℝ)*2^k*x) = -(2^k*e*x) by push_cast;ring,peak_neg_eq]

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16GramBand

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open scoped UpperHalfPlane MatrixGroups Pointwise Classical
noncomputable section

variable {d J y : ℝ} {χ : ℝ → ℂ}

theorem broad_heights (hd : 0 < d) (hJ : 0 < J) :
    0 < lowHeight d J ∧ lowHeight d J ≤ 2 * highHeight d J ∧
    Real.log (2 * highHeight d J / lowHeight d J) ≤ 18 := by
  obtain ⟨h₁,h₂,h₃⟩ := heights hd hJ
  have h₄ := h₁.trans_le h₂
  refine ⟨h₁,by linarith,?_⟩
  rw [mul_div_assoc,Real.log_mul (by norm_num) (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem broad_scaled (T : ℝ) (hd : 0 < d) (hJ : 0 < J)
    {S : Finset ℕ} (h : ∀ n∈S,J/2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*J) :
    ScaledSupport (R15Spec.profile T d) S (lowHeight d J) (2 * highHeight d J) := by
  intro n hn y hy
  have hn' := h n hn
  have hm : 0 < 2*Real.pi*n := mul_pos (by positivity) (lt_of_lt_of_le (by positivity) hn'.1)
  apply scale_support hm (R15Spec.profile_support T hd) y
  intro hp
  apply hy
  constructor
  · refine le_trans ?_ hp.1
    apply div_le_div_of_nonneg_left (by positivity) hm
    nlinarith [mul_le_mul_of_nonneg_right hn'.2 Real.pi_pos.le]
  · refine le_trans hp.2 ?_
    rw [show 2 * highHeight d J = d*Real.exp 8/(Real.pi*J) by unfold highHeight;field_simp]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hn'.1 Real.pi_pos.le]

theorem broad_center (hd : 0 < d) (hJ : 0 < J)
    (hy : y ∈ Set.Icc (lowHeight d J) (2*highHeight d J)) :
    2*Real.pi*J*y/d ∈ Set.Icc (Real.exp (-8)/2) (2*Real.exp 8) := by
  have h₁ := (div_le_iff₀ (by positivity : 0<4*Real.pi*J)).mp hy.1
  have hu := hy.2
  unfold highHeight at hu
  rw [←mul_div_assoc] at hu
  have h₂ := (le_div_iff₀ (by positivity : 0<2*Real.pi*J)).mp hu
  exact ⟨(le_div_iff₀ hd).mpr (by linarith),(div_le_iff₀ hd).mpr (by linarith)⟩

theorem left_scaled (T : ℝ) (hd : 0 < d) (hJ : 0 < J) (k : ℕ) :
    ScaledSupport (R15Spec.profile T d) (leftFreq k J) (lowHeight d (2^k*J))
      (2 * highHeight d (2^k*J)) :=
  broad_scaled T hd (by positivity) (fun _ h => leftFreq_range hJ h)

theorem left_phase (m k : ℕ) (ε : ℤ) (x θ : ℝ) :
    cuspPhase m θ * cuspPhase (ε*(↑(2^k*m : ℕ):ℤ)) x =
      cuspPhase m (ε*(2:ℝ)^k*x+θ) := by
  unfold cuspPhase
  rw [←Complex.exp_add]
  push_cast
  congr 1
  ring

theorem left_point_nat (ε : ℤ) (T d : ℝ) (χ : ℝ → ℂ) (ξ J : ℝ)
    (r : ℤ) (e k : ℕ) (x : ℝ) (hy : 0 < y) :
    leftSeed ε T d χ ξ J r e k (point x y) =
    (Real.sqrt y:ℂ) * ∑ m∈leftBand J, cuspPhase m (ε*(2:ℝ)^k*x+r/e) *
      (χ (m/J) * spectralPhase ξ (Real.log (m/J)) * R15Spec.profile T d
        (2*Real.pi*(2^k*m)*y)) := by
  unfold leftSeed
  rw [packet_point _ _ _ _ _ hy,leftFreq,Finset.sum_image,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro m _
    rw [leftCoeff_mul,←left_phase m k ε x (r/e)]
    push_cast
    ring
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^k) h

theorem left_point (ε : ℤ) (T : ℝ) (hd : 0 < d) (hJ : 0 < J)
    (hs : ∀ x ∉ Set.Icc (1/2:ℝ) 2, χ x = 0) (ξ : ℝ)
    (r : ℤ) (e k : ℕ) (x : ℝ) (hy : 0 < y) :
    let a := 2*Real.pi*(2^k*J)*y/d
    let w := fun u => χ u * spectralPhase ξ (Real.log u) * R15Spec.profile T d (d*a*u)
    leftSeed ε T d χ ξ J r e k (point x y) =
    (Real.sqrt y:ℂ) * ∑ m∈Finset.Icc (-⌈2*J⌉) ⌈2*J⌉, cuspPhase m (ε*(2:ℝ)^k*x+r/e) *
      w (m/J) := by
  dsimp only
  let f (m : ℤ) := cuspPhase m (ε*(2:ℝ)^k*x+r/e) * (χ (m/J) * spectralPhase ξ (Real.log (m/J)) *
    R15Spec.profile T d (d*(2*Real.pi*(2^k*J)*y/d)*(m/J)))
  rw [left_point_nat ε T d χ ξ J r e k x hy,
    ←leftBand_signed hJ f (fun m hm => by simp only [f,hs _ hm,zero_mul,mul_zero])]
  dsimp only [f]
  apply congrArg ((Real.sqrt y:ℂ) * ·)
  apply Finset.sum_congr rfl
  intro m _
  rw [Int.cast_natCast,show d*(2*Real.pi*(2^k*J)*y/d)*(m/J) = 2*Real.pi*(2^k*m)*y by
    field_simp]

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16SeedFold

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open scoped UpperHalfPlane MatrixGroups Pointwise Classical ContDiff
noncomputable section

variable {ι : Type*} {χ : ℝ → ℂ} {d J y : ℝ}

def foldCoeff (χ : ℝ → ℂ) (ξ J : ℝ) (j : ℕ) (S : Finset ι)
    (m : ι → ℤ) (w : ι → ℂ) (n : ℕ) :=
  let r := n/2^j
  χ (r/J) * spectralPhase ξ (Real.log (r/J)) * ∑ i ∈ S, if m i = (r:ℤ) then w i else 0

theorem foldCoeff_mul (χ : ℝ → ℂ) (ξ J : ℝ) (j : ℕ) (S : Finset ι)
    (m : ι → ℤ) (w : ι → ℂ) (n : ℕ) :
    foldCoeff χ ξ J j S m w (2^j*n) =
    χ (n/J) * spectralPhase ξ (Real.log (n/J)) * ∑ i ∈ S, if m i = (n:ℤ) then w i else 0 := by
  simp only [foldCoeff,Nat.mul_div_cancel_left _ (by positivity : 0 < (2:ℕ)^j)]

theorem fold_band (hJ : 0 < J) (hs : ∀ x ∉ Set.Icc (1/2:ℝ) 2, χ x = 0)
    (ξ : ℝ) (j : ℕ) (S : Finset ι) (m : ι → ℤ) (w : ι → ℂ) (f : ℤ → ℂ) :
    (∑ n ∈ leftBand J,foldCoeff χ ξ J j S m w (2^j*n)*f n) =
      ∑ i ∈ S, χ (m i/J)*spectralPhase ξ (Real.log (m i/J))*w i*f (m i) := by
  simp_rw [foldCoeff_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (m i:ℝ)/J ∈ Set.Icc (1/2:ℝ) 2
  · have h₁ := (le_div_iff₀ hJ).mp h.1
    have h₂ := (div_le_iff₀ hJ).mp h.2
    have hi : 0 ≤ m i := by exact_mod_cast (show (0:ℝ) ≤ (m i:ℝ) by linarith)
    have he : ((m i).toNat:ℝ) = m i := by exact_mod_cast Int.toNat_of_nonneg hi
    have hm : (m i).toNat ∈ leftBand J := (mem_leftBand hJ).mpr ⟨by linarith,by linarith⟩
    rw [Finset.sum_eq_single_of_mem _ hm]
    · rw [Int.toNat_of_nonneg hi,he,ite_eq_left rfl]
    intro n _ hn
    have hn' : m i ≠ (n:ℤ) := by omega
    simp only [ite_eq_right hn',mul_zero,zero_mul]
  rw [hs _ h,zero_mul,zero_mul,zero_mul]
  apply Finset.sum_eq_zero
  intro n _
  split
  · rename_i he
    rw [he,Int.cast_natCast] at h
    simp [hs _ h]
  simp

theorem fold_point (ε : ℤ) (T : ℝ) (hd : 0 < d) (hJ : 0 < J)
    (hs : ∀ x ∉ Set.Icc (1/2:ℝ) 2, χ x = 0) (ξ : ℝ) (j : ℕ)
    (S : Finset ι) (m : ι → ℤ) (w : ι → ℂ) (x : ℝ) (hy : 0 < y) :
    let a := 2*Real.pi*(2^j*J)*y/d
    let f := fun u => χ u * spectralPhase ξ (Real.log u) * R15Spec.profile T d (d*a*u)
    packet ε (R15Spec.profile T d) (leftFreq j J) (foldCoeff χ ξ J j S m w) (point x y) =
    (Real.sqrt y:ℂ) * ∑ i ∈ S, w i * cuspPhase (m i) (ε*(2:ℝ)^j*x) * f (m i/J) := by
  dsimp only
  let F := fun r : ℤ => ((Real.sqrt y:ℂ) * R15Spec.profile T d (2*Real.pi*(2^j*r)*y)) *
    cuspPhase r (ε*(2:ℝ)^j*x)
  have h : ∀ n : ℕ, cuspPhase (ε*(↑(2^j*n:ℕ):ℤ)) x = cuspPhase n (ε*(2:ℝ)^j*x) := by
    intro n
    unfold cuspPhase
    push_cast
    congr 1
    ring
  rw [packet_point _ _ _ _ _ hy,leftFreq,Finset.sum_image]
  · refine Eq.trans ?_ ((fold_band hJ hs ξ j S m w F).trans ?_)
    · apply Finset.sum_congr rfl
      intro n _
      unfold F
      rw [h,mul_assoc]
      push_cast
      ring
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold F
    rw [show d*(2*Real.pi*(2^j*J)*y/d)*(m i/J) = 2*Real.pi*(2^j*(m i:ℝ))*y by field_simp]
    ring
  exact fun _ _ _ _ h' => Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^j) h'

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16SeedRight

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open scoped UpperHalfPlane MatrixGroups Pointwise Classical
noncomputable section

def rightPairs (B : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-⌈2*B⌉) ⌈2*B⌉ ×ˢ Finset.Icc (-⌊2*B⌋) ⌊2*B⌋

def rightMode (α : ℤ) (f L R : ℕ) (p : ℤ × ℤ) : ℤ := f*α*(L*p.1-R*p.2)

def rightWeight (ψ ω : ℝ → ℂ) (B θ φ : ℝ) (p : ℤ × ℤ) :=
  cuspPhase p.1 θ * cuspPhase p.2 φ * ψ (p.1/B) * ω (p.2/B)

def rightCoeff (χ ψ ω : ℝ → ℂ) (ξ J B θ φ : ℝ) (α : ℤ) (j f L R : ℕ) :=
  foldCoeff χ ξ J j (rightPairs B) (rightMode α f L R) (rightWeight ψ ω B θ φ)

def rightSeed (ε : ℤ) (T d : ℝ) (χ ψ ω : ℝ → ℂ) (ξ J B θ φ : ℝ)
    (α : ℤ) (j f L R : ℕ) :=
  packet ε (R15Spec.profile T d) (leftFreq j J) (rightCoeff χ ψ ω ξ J B θ φ α j f L R)

theorem rightCoeff_mul (χ ψ ω : ℝ → ℂ) (ξ J B θ φ : ℝ) (α : ℤ) (j f L R n : ℕ) :
    rightCoeff χ ψ ω ξ J B θ φ α j f L R (2^j*n) =
      χ (n/J) * spectralPhase ξ (Real.log (n/J)) *
        ∑ p ∈ rightPairs B, if rightMode α f L R p = (n:ℤ) then rightWeight ψ ω B θ φ p else 0 :=
  foldCoeff_mul _ _ _ _ _ _ _ _

theorem right_phase (ε α : ℤ) (j f L R : ℕ) (h k : ℤ) (x θ φ : ℝ) :
    cuspPhase h θ * cuspPhase k φ *
      cuspPhase (rightMode α f L R (h,k)) (ε*(2:ℝ)^j*x) =
      cuspPhase h (ε*α*(2^j*f)*L*x+θ) * cuspPhase k (-(ε*α*(2^j*f)*R*x)+φ) := by
  unfold cuspPhase rightMode
  rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  push_cast
  congr 1
  ring

set_option maxHeartbeats 800000 in
theorem right_point {d F X D y : ℝ} {χ : ℝ → ℂ}
    (ε : ℤ) (T : ℝ) (hd : 0 < d) (hF : 0 < F) (hX : 0 < X) (hD : 0 < D)
    (hs : ∀ x ∉ Set.Icc (1/2:ℝ) 2, χ x = 0) (ψ ω : ℝ → ℂ) (ξ B θ φ : ℝ)
    (α : ℤ) (j f L R : ℕ) (x : ℝ) (hy : 0 < y) :
    let J := F*(X*D)
    let a := 2*Real.pi*(2^j*J)*y/d
    let g := fun u => χ u * spectralPhase ξ (Real.log u) * R15Spec.profile T d (d*a*u)
    let w := fun u => g ((f*α/F)*u)
    rightSeed ε T d χ ψ ω ξ J B θ φ α j f L R (point x y) =
      (Real.sqrt y:ℂ) * ∑ h ∈ Finset.Icc (-⌈2*B⌉) ⌈2*B⌉, ∑ k ∈ Finset.Icc (-⌊2*B⌋) ⌊2*B⌋,
      cuspPhase h (ε*α*(2^j*f)*L*x+θ) * cuspPhase k (-(ε*α*(2^j*f)*R*x)+φ) *
        ψ (h/B) * ω (k/B) * w ((L/X*h-R/X*k)/D) := by
  intro J a g w
  have hJ : 0 < J := by unfold J; positivity
  rw [rightSeed,rightCoeff,fold_point ε T hd hJ hs ξ j _ _ _ x hy,rightPairs,Finset.sum_product]
  apply congrArg ((Real.sqrt y:ℂ) * ·)
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro k _
  have he : (rightMode α f L R (h,k):ℝ)/J = f*α/F*((L/X*h-R/X*k)/D) := by
    unfold rightMode J
    push_cast
    field_simp
  rw [rightWeight,he,← right_phase]
  change cuspPhase h θ * cuspPhase k φ * ψ (h/B) * ω (k/B) *
    cuspPhase (rightMode α f L R (h,k)) (ε*2^j*x) * w ((L/X*h-R/X*k)/D) = _
  ring

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16SeedFiber

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
noncomputable section
variable {B X D F : ℝ} {L R f : ℕ} {α : ℤ}

def rightFiber (P : Finset (ℤ × ℤ)) (α : ℤ) (f L R n : ℕ) :=
  P.filter fun p => rightMode α f L R p = (n:ℤ)

def rightLines (P : Finset (ℤ × ℤ)) (L R : ℕ) (V : ℝ) :=
  P.filter fun p => |L*(p.1:ℝ)-R*(p.2:ℝ)| ≤ 2*V

theorem right_fiber_card {P : Finset (ℤ × ℤ)} (hp : P ⊆ rightPairs B)
    (hB : 0 ≤ B) (hX : 0 < X) (hL : X ≤ (L:ℝ)) (hf : 0 < f)
    (ha : α ≠ 0) (R n : ℕ) :
    ((rightFiber P α f L R n).card:ℝ) ≤ 1+4*B*(L.gcd R)/X := by
  let A := rightFiber P α f L R n
  let d := L / L.gcd R
  let d' := R / L.gcd R
  have hl : 0 < L := Nat.cast_pos.mp (hX.trans_le hL)
  have hg := Nat.gcd_pos_of_pos_left R hl
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hl (Nat.gcd_dvd_left L R)) hg
  have hd' : 0 < (d:ℝ) := by positivity
  have he : (L.gcd R:ℝ)*d = L := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left L R)
  rcases A.eq_empty_or_nonempty with h|h
  · change (A.card:ℝ) ≤ _
    rw [h,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨p₀,h₀,hmin⟩ := A.exists_min_image Prod.snd h
  have hb (p : ℤ × ℤ) (h : p ∈ A) : -2*B ≤ (p.2:ℝ) ∧ (p.2:ℝ) ≤ 2*B := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_product.mp (hp (mem_filter.mp h).1)).2
    have h₁ : -(⌊2*B⌋:ℝ) ≤ (p.2:ℝ) := by exact_mod_cast hl
    have h₂ : (p.2:ℝ) ≤ (⌊2*B⌋:ℝ) := by exact_mod_cast hu
    exact ⟨by linarith [Int.floor_le (2*B)],by linarith [Int.floor_le (2*B)]⟩
  let index (p : ℤ × ℤ) := (p.2-p₀.2)/(d:ℤ)
  have hi (p : ℤ × ℤ) (h : p ∈ A) :
      p.2 = p₀.2 + d*index p ∧ p.1 = p₀.1 + d'*index p := by
    have heq := ((mem_filter.mp h).2).trans ((mem_filter.mp h₀).2).symm
    unfold rightMode at heq
    have eq := mul_left_cancel₀ (show (f:ℤ)*α ≠ 0 by positivity) heq
    have hes : (R:ℤ)*p.2-L*p.1 = (R:ℤ)*p₀.2-L*p₀.1 := by linarith
    obtain ⟨t,ht,ht'⟩ := dispersionFrequency_difference (p:=p.swap) (p₀:=p₀.swap)
      (A':=R) hl hes rfl
    change p.2 = p₀.2 + d*t at ht
    have hx : index p = t := by
      unfold index
      rw [show p.2-p₀.2 = d*t by linarith, Int.mul_ediv_cancel_left _ (by positivity)]
    rw [hx]
    exact ⟨ht,ht'⟩
  let V := 4*B/(d:ℝ)
  have hv : 0 ≤ V := by unfold V; positivity
  have hcard : A.card ≤ (Icc (0:ℤ) ⌊V⌋).card := by
    apply card_le_card_of_injOn index
    · intro p hp
      have hp' : p ∈ A := hp
      have hx : (p.2:ℝ) = p₀.2 + d*(index p:ℝ) := by exact_mod_cast (hi _ hp').1
      have hle : (p₀.2:ℝ) ≤ p.2 := by exact_mod_cast hmin p hp'
      refine mem_Icc.mpr ⟨?_,Int.le_floor.mpr ((le_div_iff₀ hd').mpr ?_)⟩
      · exact_mod_cast (show 0 ≤ (index p:ℝ) from
          nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (d:ℝ)*index p) hd')
      linarith [(hb p hp').2,(hb _ h₀).1]
    intro p hp q hq he
    exact Prod.ext (by rw [(hi _ hp).2,(hi _ hq).2,he]) (by rw [(hi _ hp).1,(hi _ hq).1,he])
  have hv₀ : 0 ≤ ⌊V⌋ := Int.floor_nonneg.mpr hv
  have hc : ((Icc (0:ℤ) ⌊V⌋).card:ℝ) = (⌊V⌋:ℝ)+1 := by
    exact_mod_cast (Int.card_Icc_of_le 0 ⌊V⌋ (by omega)).trans (sub_zero _)
  refine ((Nat.cast_le.mpr hcard).trans_eq hc).trans ?_
  have hv' : V ≤ 4*B*(L.gcd R)/X := by
    unfold V
    rw [div_le_div_iff₀ hd' hX,mul_assoc (4*B),he]
    exact mul_le_mul_of_nonneg_left hL (by positivity)
  linarith [Int.floor_le V]

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16SeedShift

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open scoped UpperHalfPlane MatrixGroups Pointwise Classical
noncomputable section

theorem SeedBump.scale {w : ℝ → ℂ} {K c : ℝ} (hw : SeedBump 3 w K)
    (hc : |c| ∈ Set.Icc (1:ℝ) 2) : SeedBump 3 (fun u => w (c*u)) (8*K) := by
  refine ⟨⟨mul_nonneg (by norm_num) hw.nonneg, hw.smooth.comp (contDiff_const.mul contDiff_id),
    ?_⟩,?_⟩
  · intro j hj x
    rw [iteratedDeriv_comp_const_smul (hw.smooth.of_le (Nat.cast_le.mpr hj)),norm_smul,
      norm_pow,Real.norm_eq_abs]
    have h : |c|^j ≤ (8:ℝ) := (pow_le_pow_right₀ hc.1 hj).trans
      ((pow_le_pow_left₀ (abs_nonneg _) hc.2 3).trans_eq (by norm_num))
    exact mul_le_mul h (hw.bound j hj _) (norm_nonneg _) (by norm_num)
  intro x hx
  apply hw.support
  rw [abs_mul]
  exact hx.trans_le (le_mul_of_one_le_left (abs_nonneg _) hc.1)

theorem peak_shift {D B θ W : ℝ} (hd : 0 ≤ D) (hb : D ≤ B) (hw : B*|θ| ≤ W)
    (x : ℝ) : peak D (x+θ) ≤ (1+W)*peak D x := by
  have hw' := (mul_le_mul_of_nonneg_right hb (abs_nonneg θ)).trans hw
  have hw₀ := (mul_nonneg hd (abs_nonneg θ)).trans hw'
  let X := max 1 (D*|x-(round x:ℝ)|)
  let Y := max 1 (D*|x+θ-(round (x+θ):ℝ)|)
  have hx : 1 ≤ X := le_max_left _ _
  have hy : 1 ≤ Y := le_max_left _ _
  have h : X ≤ Y + W := by
    have h₁ := round_le x (round (x+θ))
    have h₂ := abs_sub_le (x+θ-(round (x+θ):ℝ)) 0 θ
    rw [sub_zero,zero_sub,abs_neg,show x+θ-(round (x+θ):ℝ)-θ = x-(round (x+θ):ℝ) by ring] at h₂
    refine max_le (by linarith) ?_
    refine (mul_le_mul_of_nonneg_left (h₁.trans h₂) hd).trans ?_
    rw [mul_add]
    exact add_le_add (le_max_right _ _) hw'
  change Y⁻¹ ≤ (1+W)*X⁻¹
  rw [←div_eq_mul_inv,le_div_iff₀ (by linarith : 0 < X),inv_mul_le_iff₀ (by linarith : 0 < Y)]
  nlinarith

theorem two_shift {D B θ φ W : ℝ} (hd : 0 ≤ D) (hb : D ≤ B) (ht : B*|θ| ≤ W)
    (hp : B*|φ| ≤ W) {ε α : ℤ} (he : |ε|=1) (ha : |α|=1) (j f L R : ℕ) (x : ℝ) :
    peak D (ε*α*(2^j*f)*L*x+θ)^2 * peak D (-(ε*α*(2^j*f)*R*x)+φ) ≤
      (1+W)^3 * two (2^j*f) L R D x := by
  refine (mul_le_mul (pow_le_pow_left₀ (peak_pos _ _).le (peak_shift hd hb ht _) 2)
    (peak_shift hd hb hp _) (peak_pos _ _).le (sq_nonneg _)).trans_eq ?_
  have hm (n : ℕ) : peak D (ε*α*(2^j*f)*n*x) = peak D ((↑(2^j*f:ℕ):ℝ)*n*x) := by
    rcases abs_eq (by norm_num : (0:ℤ) ≤ 1) |>.mp (show |ε*α| = 1 by rw [abs_mul,he,ha,one_mul])
      with h|h
    · rw [← Int.cast_mul,h]
      push_cast
      simp
    rw [← Int.cast_mul,h]
    push_cast
    rw [neg_one_mul,neg_mul,neg_mul,peak_neg]
  rw [peak_neg,hm,hm,two]
  ring

theorem two_neg (A L R : ℕ) (D x : ℝ) : two A L R D (-x) = two A L R D x := by
  simp only [two,mul_neg,peak_neg]

theorem Bound.two_neg {s : ℍ → ℂ} {A L R : ℕ} {D a b U : ℝ}
    (h : Bound s (two A L R D) a b U) :
    Bound s (fun x => two A L R D (-x)) a b U := by
  simp only [R15.two_neg]
  exact h

theorem right_second_card {B : ℝ} (hb : 1 ≤ B) :
    ((Finset.Icc (-⌊2*B⌋) ⌊2*B⌋).card:ℝ) ≤ 5*B := by
  have hn : 0 ≤ ⌊2*B⌋ := Int.floor_nonneg.mpr (by linarith)
  have h : ((Finset.Icc (-⌊2*B⌋) ⌊2*B⌋).card:ℝ) = (⌊2*B⌋:ℝ) + 1 - (↑(-⌊2*B⌋:ℤ):ℝ) := by
    exact_mod_cast Int.card_Icc_of_le _ _ (show -⌊2*B⌋ ≤ ⌊2*B⌋+1 by omega)
  rw [h,Int.cast_neg]
  linarith [Int.floor_le (2*B)]

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16SeedLines

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
noncomputable section
variable {P : Finset (ℤ × ℤ)} {B X D F : ℝ} {L R f : ℕ} {α : ℤ}

def rightActive (P : Finset (ℤ × ℤ)) (α : ℤ) (L R : ℕ) (V : ℝ) :=
  P.filter fun p => (α:ℝ)*(L*(p.1:ℝ)-R*(p.2:ℝ)) ∈ Set.Ioc 0 (2*V)

theorem right_active_lines (P : Finset (ℤ × ℤ)) (ha : |α|=1) (L R : ℕ) (V : ℝ) :
    rightActive P α L R V ⊆ rightLines P L R V := by
  intro p hp
  obtain ⟨hp,h₁,h₂⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp,?_⟩
  rw [←abs_of_pos h₁,abs_mul,←Int.cast_abs,ha,Int.cast_one,one_mul] at h₂
  exact h₂

theorem right_active_card (hp : P ⊆ rightPairs B) (hD : 1 ≤ D) (hB : D ≤ B)
    (hX : 0 < X) (hL : X ≤ (L:ℝ)) (ha : |α|=1) (R : ℕ) :
    ((rightActive P α L R (X*D)).card:ℝ) ≤ 15*B*D := by
  let I := Icc (-⌈2*B⌉) ⌈2*B⌉
  let J := Icc (-⌊2*B⌋) ⌊2*B⌋
  let W := fun i j : ℤ => (α:ℝ)*(L*(i:ℝ)-R*(j:ℝ))
  let t := fun p : ℤ × ℤ => W p.1 p.2 ∈ Set.Ioc 0 (2*(X*D))
  have hs : rightActive P α L R (X*D) ⊆ (I ×ˢ J).filter t := filter_subset_filter t hp
  have hD' := zero_lt_one.trans_le hD
  have hL' := hX.trans_le hL
  have hr (j : ℤ) : ∑ i ∈ I, (if t (i,j) then (1:ℝ) else 0) ≤ 3*D := by
    let g (i : ℤ) : ℂ := if t (i,j) then 1 else 0
    have h : ∑ i ∈ I, ‖g i‖ ≤ (3*D)*1 := by
      refine seed_sparse _ _ (by positivity) zero_le_one (fun i => by simp [g]; split <;> simp) ?_
      intro i k hi hk
      have hi' : W i j ∈ Set.Ioc 0 (2*(X*D)) := by simpa [g,t] using hi
      have hk' : W k j ∈ Set.Ioc 0 (2*(X*D)) := by simpa [g,t] using hk
      have e : |W k j - W i j| = (L:ℝ)*|(k:ℝ)-i| := by
        rw [show W k j-W i j = (α:ℝ)*((L:ℝ)*((k:ℝ)-i)) by unfold W; ring]
        rw [abs_mul,←Int.cast_abs,ha,Int.cast_one,one_mul,abs_mul,Nat.abs_cast]
      have hh : |W k j-W i j| ≤ 2*(X*D) := abs_le.mpr
        ⟨by linarith [hi'.2,hk'.1],by linarith [hk'.2,hi'.1]⟩
      rw [e] at hh
      have hu : |(k:ℝ)-i| ≤ 2*D := by
        apply (mul_le_mul_iff_right₀ hL').mp
        nlinarith [mul_le_mul_of_nonneg_right hL hD'.le]
      linarith [le_abs_self ((k:ℝ)-i)]
    simpa only [g,apply_ite (α:=ℂ) (β:=ℝ) norm,norm_zero,norm_one,mul_one] using h
  have hc := Finset.sum_le_sum (s:=J) (fun j _ => hr j)
  rw [sum_const,nsmul_eq_mul] at hc
  rw [sum_comm] at hc
  have he : (( (I ×ˢ J).filter t ).card:ℝ) = ∑ p ∈ I ×ˢ J, if t p then (1:ℝ) else 0 := by
    rw [←sum_filter];simp
  rw [sum_product] at he
  refine ((Nat.cast_le.mpr (card_le_card hs)).trans_eq he).trans (hc.trans ?_)
  exact (mul_le_mul_of_nonneg_right (right_second_card (hD.trans hB)) (by positivity :
    0 ≤ 3*D)).trans_eq (by ring)

theorem right_fiber_sum (P : Finset (ℤ × ℤ)) (α : ℤ) (L R f : ℕ)
    (hF : 0 < F) (hf : F ≤ (f:ℝ)) (hX : 0 < X) (hD : 0 < D) :
    ∑ n ∈ leftBand (F*(X*D)), ((rightFiber P α f L R n).card:ℝ) ≤
      (rightActive P α L R (X*D)).card := by
  let J := F*(X*D)
  let A (n : ℕ) := rightFiber P α f L R n
  have hd : (leftBand J : Set ℕ).PairwiseDisjoint A := by
    intro n _ m _ hn
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    exact hn (Int.ofNat_injective (((mem_filter.mp hp).2).symm.trans (mem_filter.mp hq).2))
  have hs : (leftBand J).biUnion A ⊆ rightActive P α L R (X*D) := by
    intro p hp
    obtain ⟨n,hn,hpn⟩ := mem_biUnion.mp hp
    have hJ : 0 < J := by unfold J;positivity
    obtain ⟨h₁,h₂⟩ := (mem_leftBand hJ).mp hn
    have h₃ : 0 < (n:ℝ) := by linarith
    have he : (f:ℝ)*((α:ℝ)*(L*(p.1:ℝ)-R*(p.2:ℝ))) = n := by
      rw [←mul_assoc]
      exact_mod_cast (mem_filter.mp hpn).2
    have h₀ := hF.trans_le hf
    refine mem_filter.mpr ⟨(mem_filter.mp hpn).1,?_,?_⟩
    · exact pos_of_mul_pos_right (h₃.trans_eq he.symm) h₀.le
    apply (mul_le_mul_iff_right₀ h₀).mp
    rw [he]
    unfold J at h₂
    nlinarith [mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ X*D)]
  have hcard := card_le_card hs
  rw [card_biUnion hd] at hcard
  exact_mod_cast hcard

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16GramBound

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open scoped UpperHalfPlane MatrixGroups Pointwise Classical ContDiff
noncomputable section

variable {χ : ℝ → ℂ}

theorem left_bound (hc : ContDiff ℝ ∞ χ)
    (hs : ∀ x ∉ Set.Icc (1/2:ℝ) 2, χ x = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ε : ℤ), (ε = 1 ∨ ε = -1) → ∀ (T d ξ J : ℝ) (r : ℤ) (e k : ℕ),
      0 < d → 0 < e → (e:ℝ) ≤ J →
      let a := lowHeight d (2^k*J)
      let b := 2 * highHeight d (2^k*J)
      Bound (leftSeed ε T d χ ξ J r e k) (single (2^k*e) (J/e))
        a b (C * Real.sqrt b * J * (1+|T|+|ξ|)^3) := by
  obtain ⟨C,hC,hpro⟩ := seed_profile hc hs (a₁:=2 * Real.exp 8)
    (show 0 < Real.exp (-8)/2 by positivity)
  refine ⟨240*C,by linarith,?_⟩
  intro ε hε T d ξ J r e k hd he heJ a b
  have he' : 1 ≤ (e:ℝ) := by exact_mod_cast he
  have hJ := he'.trans heJ
  have hJ' : 0 < J := by linarith
  have ha : 0 < a := (broad_heights hd (show 0<2^k*J by positivity)).1
  have hC' : 0 < C := by linarith
  refine ⟨packet_continuous _ (R15Spec.profile_smooth T hd).continuous _ _,
    packet_supported _ (left_scaled T hd hJ' k) _,by positivity,?_⟩
  intro x y hy
  have hy' := ha.trans_le hy.1
  have hu := broad_center hd (show 0<2^k*J by positivity) hy
  have hw := hpro hu hd ξ T
  have hlo : ((-⌈2*J⌉:ℤ):ℝ) ≤ -2*J := by
    rw [Int.cast_neg]
    linarith [Int.le_ceil (2*J)]
  have hs' := seed_single_sq hw.regular hJ (ε*(2:ℝ)^k*x+r/e) hlo (Int.le_ceil (2*J))
  rw [left_point ε T hd hJ' hs ξ r e k x hy',norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hs' (Real.sqrt_nonneg y)).trans ?_
  have hp := peak_rational_signed hJ'.le he r hε k x
  calc
    _ ≤ Real.sqrt b * (30*(8*(C*(1+|ξ|+|T|)^3))*J * single (2^k*e) (J/e) x) := by
      apply mul_le_mul (Real.sqrt_le_sqrt hy.2) _ (by positivity) (Real.sqrt_nonneg b)
      exact mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by rw [show 1+|ξ|+|T|=1+|T|+|ξ| by ring];ring

theorem single_neg (A : ℕ) (D x : ℝ) : single A D (-x) = single A D x := by
  rw [single,single,mul_neg,peak_neg_eq]

theorem Bound.single_neg {s : ℍ → ℂ} {A : ℕ} {D a b U : ℝ}
    (h : Bound s (single A D) a b U) :
    Bound s (fun x => single A D (-x)) a b U := by
  simp only [R15.single_neg]
  exact h

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15PeakGCD

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal
noncomputable section
open R15Gram
variable {q M L A B l : ℕ} [NeZero q] {a b K C D : ℝ}

open R13Mass
variable {P n : ℕ} [NeZero P]

theorem moduli_gcd (ha : 0 < a) (hn : 0 < n) :
    (∑ q ∈ moduli P a, q.val.gcd n) ≤ ⌊1/(a*P)⌋₊ * n.divisors.card * n.gcd P := by
  let X := ⌊1/(a*P)⌋₊
  have hp := NeZero.pos P
  have hp' : 0 < (P:ℝ) := by exact_mod_cast hp
  let k := fun q : EisensteinDenominator P => q.val / P
  have hq (q : EisensteinDenominator P) : P*k q = q.val := Nat.mul_div_cancel' q.property.2
  have hmem (q : EisensteinDenominator P) (h : q ∈ moduli P a) : k q ∈ Ioc 0 X := by
    refine mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd q.property.1 q.property.2) hp,?_⟩
    apply Nat.le_floor
    rw [div_mul_eq_div_div]
    rw [le_div_iff₀' hp',← Nat.cast_mul,hq]
    exact mem_moduli q |>.mp h
  have hi : Set.InjOn k (↑(moduli P a) : Set (EisensteinDenominator P)) := by
    intro q _ r _ h
    exact Subtype.ext (by rw [← hq q,h, hq r])
  calc
    _ = ∑ c ∈ (moduli P a).image k, (P*c).gcd n := by
      rw [sum_image hi]
      exact sum_congr rfl fun q _ => by rw [hq]
    _ ≤ ∑ c ∈ Ioc 0 X, (P*c).gcd n := sum_le_sum_of_subset (image_subset_iff.mpr hmem)
    _ ≤ _ := by
      refine le_trans ?_ (WideZero.abl_sum_common_divisors_le P X n hn)
      refine sum_le_sum fun d _ => ?_
      have hg : (P*d).gcd n ∈ n.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hn.ne'⟩
      exact le_trans (by rw [ite_eq_left (Nat.gcd_dvd_left (P*d) n)])
        (single_le_sum (s:=n.divisors) (f:=fun l => if l ∣ P*d then l else 0)
          (fun _ _ => Nat.zero_le _) hg)

theorem moduli_sum {X : EisensteinDenominator P → ℝ} {Z : ℝ}
    (ha : 0 < a) (hn : 0 < n) (hz : 0 ≤ Z)
    (h : ∀ q ∈ moduli P a, X q ≤ Z * q.val.gcd n) :
    ∑ q ∈ moduli P a, X q ≤ Z * (1/(a*P) * n.divisors.card * n.gcd P) := by
  have hp : 0 < (P:ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hz
  rw [← Nat.cast_sum]
  refine (Nat.cast_le.mpr (moduli_gcd (P:=P) ha hn)).trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.floor_le (by positivity)) (by positivity)) (by positivity)

theorem gcd_dyadic (ho : Odd P) (j : ℕ) (n : ℕ) :
    (2^j*n).gcd P = n.gcd P := by
  exact ((Nat.coprime_two_left.mpr ho).pow_left j).gcd_mul_left_cancel n

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15PeakSum

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal
noncomputable section
open R15Gram
variable {q M L A B l : ℕ} [NeZero q] {a b K C D : ℝ}

open R13Mass
open scoped UpperHalfPlane
variable {P z R τ : ℕ} [NeZero P] {s t : ℍ → ℂ} {U V : ℝ}

def off (P : ℕ) (s t : ℍ → ℂ) (a b : ℝ) :=
  ∑ q ∈ moduli P a, costAt s t a b q.val

def factors (a : ℝ) (P n : ℕ) := 1/(a*P) * n.divisors.card * n.gcd P

def pay (a b K C D U V : ℝ) (A L l τ : ℕ) :=
  b * (a^2)⁻¹ * ((grids l).card:ℝ) * countCost K C D τ *
    (2 * basicCost D A L * (16 * (U*V)))

theorem single_sum (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ C) (hd : 1 ≤ D) (hA : 0 < A)
    (h : Bound s (single A D) a b U) (h' : Bound t (fun x => single B D (-x)) a b V)
    (hg : ∀ q ∈ moduli P a, Scale q.val q.val 1 A B l a b K C D ∧ divisorBudget A B q.val l K C D τ) :
    off P s t a b ≤ pay a b K C D U V A 1 l τ * factors a P A := by
  have hp := ha.trans_le hab
  have hu := h.nn
  have hv := h'.nn
  have hd' := zero_lt_one.trans_le hd
  have hn : 0 ≤ pay a b K C D U V A 1 l τ := by unfold pay countCost basicCost;positivity
  refine moduli_sum (X:=fun q => costAt s t a b q.val) ha hA hn (fun q hq => ?_)
  obtain ⟨h₁,h₂⟩ := hg q hq
  refine (single_cost h₁ h₂ h h').trans_eq ?_
  unfold singleCost pay
  ring

theorem mixed_sum (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ C) (hd : 1 ≤ D) (hA : 0 < A)
    (hz : 0 < z)
    (h : Bound s (two A L R D) a b U) (h' : Bound t (fun x => two B L R D (-x)) a b V)
    (hg : ∀ q ∈ moduli P a, ∃ M N : ℕ, Scale q.val M L A B l a b K C D ∧
      Scale q.val N R A B l a b K C D ∧ q.val = z * M.lcm N ∧
      divisorBudget A B M l K C D τ ∧ divisorBudget A B N l K C D τ) :
    off P s t a b ≤ (pay a b K C D U V A L l τ * 4 * (grids l).card * countCost K C D τ)
        * factors a P (z*A) := by
  have hp := ha.trans_le hab
  have hu := h.nn
  have hv := h'.nn
  have hd' := zero_lt_one.trans_le hd
  have hn : 0 ≤ pay a b K C D U V A L l τ * 4 * (grids l).card * countCost K C D τ :=
    by unfold pay countCost basicCost;positivity
  refine moduli_sum (X:=fun q => costAt s t a b q.val) ha (Nat.mul_pos hz hA) hn (fun q hq => ?_)
  obtain ⟨M,N,h₁,h₂,h₃,h₄,h₅⟩ := hg q hq
  refine (mixed_cost h₁ h₂ h₃ h₄ h₅ h h').trans_eq ?_
  unfold totalCost gridCost pay
  ring

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15SpecGamma

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

def density (k x : ℝ) := Real.exp (-x) * x^(k-1) / Real.Gamma k
def moment (k x : ℝ) := hat (Real.log (x/k)) * Real.sqrt (density k x) / x

theorem density_integral {k : ℝ} (hk : 0 < k) :
    IntegrableOn (density k) (Ioi 0) ∧ (∫ x in Ioi (0:ℝ), density k x) = 1 := by
  refine ⟨(Real.GammaIntegral_convergent hk).div_const _,?_⟩
  unfold density
  rw [integral_div,← Real.Gamma_eq_integral hk,div_self (Real.Gamma_pos_of_pos hk).ne']

theorem density_nonneg {k x : ℝ} (hk : 0 < k) (hx : 0 < x) : 0 ≤ density k x :=
  div_nonneg (by positivity) (Real.Gamma_pos_of_pos hk).le

theorem density_le_one {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x) : density k x ≤ 1 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [density,Nat.cast_succ,add_sub_cancel_right,Real.rpow_natCast,Real.Gamma_nat_eq_factorial,
    Real.exp_neg,mul_div_assoc,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
  exact Real.pow_div_factorial_le_exp x hx.le l

theorem hat_nonneg (s : ℝ) : 0 ≤ hat s := by
  by_cases h : s ∈ Icc (-8:ℝ) 8
  · exact (hat_close h).1
  · rw [hat_zero h]

theorem moment_integrable {k : ℝ} (hk : 0 < k) : IntegrableOn (moment k) (Ioi 0) := by
  let A := Icc (k*Real.exp (-8)) (k*Real.exp 8)
  have hx {x} (h : x ∈ A) : 0 < x := lt_of_lt_of_le (by positivity : 0 < k*Real.exp (-8)) h.1
  have hm : ContinuousOn (moment k) A := by
    have hh := hat_smooth.continuous.comp_continuousOn
      ((continuousOn_id.div_const k).log (fun x h => (div_pos (hx h) hk).ne'))
    have hd : ContinuousOn (density k) A :=
      (((Real.continuous_exp.comp continuous_id.neg).continuousOn.mul (continuousOn_id.rpow_const
        (fun x h => Or.inl (hx h).ne'))).div_const _)
    exact (hh.mul hd.sqrt).div continuousOn_id (fun x h => (hx h).ne')
  refine ((hm.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc).integrableOn.congr_fun ?_ measurableSet_Ioi
  intro x h
  by_cases he : x ∈ A
  · exact indicator_of_mem he _
  rw [indicator_of_notMem he]
  have hz := profile_support 0 hk x he
  rw [profile,ite_eq_left (show 0 < x from h)] at hz
  simp [spectralPhase] at hz
  simp [moment,hz]

theorem density_shift {k x : ℝ} (hk : 2 ≤ k) (hx : 0 < x) :
    k / (4*(k-1)) * density (k-1) x + 1/4 * density (k+1) x =
      (k/(4*x) + x/(4*k)) * density k x := by
  have hk₀ : 0 < k := by linarith
  have hk₁ : 0 < k-1 := by linarith
  have hg := Real.Gamma_add_one hk₁.ne'
  rw [sub_add_cancel] at hg
  have hG := Real.Gamma_pos_of_pos hk₁
  unfold density
  rw [add_sub_cancel_right,Real.Gamma_add_one hk₀.ne',hg,Real.rpow_sub_one hx.ne',Real.rpow_sub_one hx.ne']
  field_simp

theorem moment_point {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x) :
    density k x ≤ 8*k*moment k x + ((k:ℝ)/(4*(k-1))*density ((k:ℝ)-1) x +
      1/4*density ((k:ℝ)+1) x) := by
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hn := density_nonneg hp hx
  rw [density_shift hkr hx]
  by_cases h : (k:ℝ)/4 ≤ x ∧ x ≤ 4*k
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hu : Real.log (x/k) ∈ Icc (-3:ℝ) 3 := by
      have h₁ := Real.add_one_le_exp 3
      have h₂ : 1/4 ≤ x/k := (le_div_iff₀ hp).mpr (by linarith [h.1])
      have h₃ : x/(k:ℝ) ≤ 4 := (div_le_iff₀ hp).mpr h.2
      constructor
      · rw [← Real.exp_le_exp,Real.exp_log (div_pos hx hp),Real.exp_neg]
        rw [← one_div]
        exact (one_div_le_one_div_of_le (by norm_num) (by linarith)).trans h₂
      · rw [← Real.exp_le_exp,Real.exp_log (div_pos hx hp)]
        linarith
    have hh : 1/2 ≤ hat (Real.log (x/k)) := by
      have hc := (hat_close (s:=Real.log (x/k)) ⟨by linarith [hu.1],by linarith [hu.2]⟩).2.2
      unfold logHat at hc
      nlinarith [hu.1,hu.2,le_max_right (0:ℝ) (1-Real.log (x/k)^2/64)]
    have hz : density k x ≤ Real.sqrt (density k x) := by
      apply Real.le_sqrt hn hn |>.mpr
      nlinarith [density_le_one hk hx]
    rw [moment,← mul_div_assoc,le_div_iff₀ hx]
    exact (mul_le_mul hz h.2 hx.le (Real.sqrt_nonneg _)).trans
      ((show Real.sqrt (density k x) * (4*k) = 8*k * (1/2 * Real.sqrt (density k x)) by ring).le.trans
        (by gcongr))
  · have hm : 0 ≤ moment k x := div_nonneg (mul_nonneg (hat_nonneg _) (Real.sqrt_nonneg _)) hx.le
    refine le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_left hn ?_)
    rcases not_and_or.mp h with h|h
    · exact le_add_of_le_of_nonneg ((one_le_div (by positivity)).mpr (by linarith)) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity) ((one_le_div (by positivity)).mpr (by linarith))

theorem moment_lower {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ 32*k * ∫ x in Ioi (0:ℝ), moment k x := by
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  obtain ⟨h₀,e₀⟩ := density_integral hp
  obtain ⟨h₁,e₁⟩ := density_integral (by linarith : 0 < (k:ℝ)-1)
  obtain ⟨h₂,e₂⟩ := density_integral (by linarith : 0 < (k:ℝ)+1)
  have hi := (moment_integrable hp).const_mul (8*k)
  have hj := h₁.const_mul ((k:ℝ)/(4*(k-1)))
  have hl := h₂.const_mul (1/4)
  have h := integral_mono_ae h₀ (hi.add (hj.add hl))
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun _ hx => moment_point hk hx))
  simp only [Pi.add_apply] at h
  have hh : Integrable (fun x => ((k:ℝ)/(4*(k-1)) * density ((k:ℝ)-1) x +
      1/4*density ((k:ℝ)+1) x)) (volume.restrict (Ioi 0)) := hj.add hl
  rw [e₀,integral_add hi hh,integral_add hj hl,integral_const_mul,integral_const_mul,
    integral_const_mul,e₁,e₂] at h
  have h₃ : (k:ℝ)/(4*(k-1)) ≤ 1/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R15SpecHolTable

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

def holK (k : ℕ) (x : ℝ) := Real.sqrt (density k (2*x))
def holProfile (k : ℕ) := profile 0 (k/2)
def holForm {N k : ℕ} (f : PeterssonCuspSpace N k) (z : ℍ) := (Real.sqrt (z.im^k) : ℂ) * f z

variable {N k m : ℕ}

theorem hol_price (hk : 2 ≤ k) : 1 ≤ 32*k * ‖transform (holProfile k) (holK k)‖ := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast show 0 < k by omega
  let M := moment k
  have he : transform (holProfile k) (holK k) =
      ((∫ x in Ioi (0:ℝ), M x : ℝ) : ℂ) := by
    calc
      _ = ((∫ x in Ioi (0:ℝ), (2:ℝ) • M (2*x) : ℝ) : ℂ) := by
        rw [transform,← integral_complex_ofReal]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have hx' : 0 < x := hx
        dsimp only
        rw [holProfile,profile,ite_eq_left hx',show x / (k/2) = 2*x/(k:ℝ) by ring]
        simp only [holK,M,moment,spectralPhase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,
          smul_eq_mul,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
        ring
      _ = _ := by
        rw [
          integral_smul,integral_comp_mul_left_Ioi M 0 (by norm_num : (0:ℝ)<2),mul_zero,
          ← mul_smul,mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  exact (moment_lower hk).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

theorem hol_scale (hk : 2 ≤ k) (hm : 0 < m) {y : ℝ} (hy : 0 < y) :
    Real.sqrt y * Real.sqrt ((k:ℝ)-1) * Real.sqrt (peterssonCoefficientWeight k m) *
      holK k (2*Real.pi*m*y) * Real.exp (2*Real.pi*m*y) = Real.sqrt (y^k) := by
  have h₁ : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : 0 < (k:ℝ)-1 := by linarith
  have h₃ := Real.Gamma_pos_of_pos h₂
  have he := Real.Gamma_add_one h₂.ne'
  rw [sub_add_cancel] at he
  have h₄ : 0 < 4*Real.pi*m := by positivity
  have h₅ : 0 < (k:ℝ) := by linarith
  have h₆ : 0 < 2 * (2*Real.pi*m*y) := by positivity
  apply (sq_eq_sq₀ (by unfold holK; positivity) (by positivity)).mp
  simp only [mul_pow,Real.sq_sqrt h₂.le,Real.sq_sqrt (peterssonCoefficientWeight_nonneg hk hm),
    holK,Real.sq_sqrt (density_nonneg h₅ h₆),Real.sq_sqrt hy.le,Real.sq_sqrt (pow_nonneg hy.le k)]
  rw [peterssonCoefficientWeight,density,he,Real.exp_neg,
    show Real.exp (2*Real.pi*m*y)^2 = Real.exp (2*(2*Real.pi*m*y)) by rw [pow_two,← Real.exp_add];congr 1;ring,
    one_div,Real.inv_rpow h₄.le,show 2*(2*Real.pi*m*y) = (4*Real.pi*m)*y by ring,
    Real.mul_rpow h₄.le hy.le,Real.rpow_sub_one hy.ne',Real.rpow_natCast]
  have h₇ := Real.rpow_pos_of_pos h₄ ((k:ℝ)-1)
  field_simp

theorem hol_table [NeZero N] (hk : 2 ≤ k) (f : PeterssonCuspSpace N k) :
    whittakerTable (holForm f) 1 (holCoeff f) (holK k) := by
  intro m hm y hy
  have h : horizontal (holForm f) (1*m) y = (Real.sqrt (y^k) : ℂ) *
      ∫ x in Ico (0:ℝ) 1, f (horocyclePoint x y hy) * cuspPhase (-(m : ℤ)) x := by
    rw [horizontal,one_mul,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have he : upperFromCoordinates (x,y) = horocyclePoint x y hy :=
      UpperHalfPlane.ofComplex_apply_of_im_pos (z:=⟨x,y⟩) hy
    dsimp only
    rw [he,holForm,mul_assoc]
    rfl
  rw [h,holCoeff,peterssonInfinityCoefficient_eq_integral f m hy,← hol_scale hk hm hy]
  push_cast
  ring

theorem hol_cont (f : PeterssonCuspSpace N k) : Continuous (holForm f) :=
  (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow k).sqrt).mul
    (ModularFormClass.continuous f)

theorem hol_norm (f : PeterssonCuspSpace N k) (z : ℍ) :
    ‖holForm f z‖^2 = peterssonMassDensity k f z := by
  rw [holForm,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (pow_nonneg z.im_pos.le k),mul_comm,peterssonMassDensity]

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R15SpecOrbit

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

open Complex Matrix Matrix.SpecialLinearGroup UpperHalfPlane

private theorem petersson_self_eq_density {k : ℕ} (f : ℍ → ℂ) (z : ℍ) :
    petersson (k : ℤ) f f z = (peterssonMassDensity k f z : ℂ) := by
  rw [petersson, peterssonMassDensity, mul_comm (conj _), Complex.mul_conj, ← Complex.sq_norm,
    zpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [Complex.ofReal_pow]

private theorem peterssonMassDensity_invariant {N k : ℕ} [NeZero N] (f : PeterssonCuspSpace N k)
    (g : Gamma0Perm N) (z : ℍ) : peterssonMassDensity k f (g • z) = peterssonMassDensity k f z := by
  obtain ⟨a, rfl⟩ := gamma0PermHom_surjective N g
  have hMem : (a.val : GL (Fin 2) ℝ) ∈ (CongruenceSubgroup.Gamma0 N).map (mapGL ℝ) :=
    ⟨a.val, a.property, rfl⟩
  have hInv := SlashInvariantFormClass.petersson_smul (f := f) (f' := f) (τ := z) hMem
  change peterssonMassDensity k f (modularPerm a.val • z) = _
  rw [modularPerm_smul, ModularGroup.sl_moeb]
  simpa only [petersson_self_eq_density, Complex.ofReal_inj] using hInv

variable {N k : ℕ} [NeZero N] {a b : ℝ}

theorem hol_inv (f : PeterssonCuspSpace N k) (g : Gamma0Perm N) (z : ℍ) :
    ‖holForm f (g • z)‖ = ‖holForm f z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hol_norm,hol_norm,peterssonMassDensity_invariant]

theorem orbit_young {s : ℍ → ℂ} (ha : 0 < a) (hs : Continuous s) (hb : R15Gram.Supported s a b)
    {f : ℍ → ℂ} (hf : ∀ g : Gamma0Perm N, ∀ z, ‖f (g • z)‖ = ‖f z‖)
    (hi : Integrable (fun z => cuspStrip.indicator s z * conj (f z)) volume)
    (hj : Integrable (fun z => ‖f z‖^2) (levelMeasure N)) :
    2*‖∫ z, cuspStrip.indicator s z * conj (f z)‖ ≤
      (∫ z, R15Gram.orbit N s z^2 ∂levelMeasure N) + ∫ z, ‖f z‖^2 ∂levelMeasure N := by
  let G := fun z => ‖cuspStrip.indicator s z * conj (f z)‖
  have hI : Integrable G := hi.norm
  have hfin : (∑' g : Gamma0Perm N, ∫⁻ z, ‖G (g • z)‖ₑ ∂levelMeasure N) < ∞ := by
    rw [levelMeasure,← (gamma0_isFundamentalDomain N).lintegral_eq_tsum'' (fun z => ‖G z‖ₑ)]
    exact hI.hasFiniteIntegral
  have hm (g : Gamma0Perm N) : AEStronglyMeasurable (fun z => G (g • z)) (levelMeasure N) :=
    (hI.aestronglyMeasurable.comp_measurePreserving (measurePreserving_smul g volume)).restrict
  refine le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num)) ?_
  change 2 * ∫ z, G z ≤ _
  have hor := R15Gram.orbit_integrable N ha hs hb
  rw [← integral_add hor hj]
  unfold levelMeasure at hm hfin ⊢
  rw [(gamma0_isFundamentalDomain N).integral_eq_tsum'' G hI,← integral_tsum hm hfin.ne,← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => mul_nonneg (by norm_num)
    (tsum_nonneg (fun _ => norm_nonneg _))) (hor.add hj) ?_
  filter_upwards with z
  simp only [G,norm_mul,Complex.norm_conj,hf,tsum_mul_right]
  change 2*(R15Gram.orbit N s z * ‖f z‖) ≤ _
  nlinarith [sq_nonneg (R15Gram.orbit N s z - ‖f z‖)]

theorem hol_mass {ι : Type} [Fintype ι] {F : ι → PeterssonCuspSpace N k}
    (hF : orthogonalFamily F) (c : ι → ℂ) :
    let f := holForm (∑ i, c i • F i)
    Integrable (fun z => ‖f z‖^2) (levelMeasure N) ∧
      (∫ z, ‖f z‖^2 ∂levelMeasure N) = ∑ i, ‖c i‖^2 := by
  intro f
  have hc : Continuous f := hol_cont _
  have hm : (∫⁻ z, ENNReal.ofReal (‖f z‖^2) ∂levelMeasure N) = ENNReal.ofReal (∑ i, ‖c i‖^2) := by
    simp only [f,hol_norm]
    exact hF c
  have hi : Integrable (fun z => ‖f z‖^2) (levelMeasure N) := by
    refine ⟨(hc.norm.pow 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact hm.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)] at hm
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)).mp hm

theorem packet_pair {f : ℍ → ℂ} {B : ℕ → ℂ} {K : ℝ → ℝ} {ε : ℤ}
    (hc : Continuous f) (he : whittakerTable f ε B K) {F : ℝ → ℂ}
    (hF : Continuous F) (ha : 0 < a)
    (hs : ∀ u ∉ Set.Icc a b, F u = 0)
    {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    let s := R15Gram.packet ε F S c
    Integrable (fun z => cuspStrip.indicator s z * conj (f z)) volume ∧
      (∫ z, cuspStrip.indicator s z * conj (f z)) =
        ∑ n ∈ S, c n * (conj (B n) * transform F K) := by
  intro s
  let V n := cutSeed (ε*(n:ℕ)) (scaledPoincareProfile (2*Real.pi*n) F)
  have hi : cuspStrip.indicator s = fun w => ∑ n ∈ S, c n * V n w := by
    funext w
    by_cases hw : w ∈ cuspStrip <;> simp [s,V,cutSeed,R15Gram.packet,hw]
  have hi' (n : ℕ) (hn : n ∈ S) : Integrable (fun w => c n * (V n w * conj (f w))) volume := by
    have hmn : 0 < 2*Real.pi*n := by have := hS n hn; positivity
    exact (cutSeed_int _ (scale_continuous _ hF) (div_pos ha hmn) (scale_support hmn hs) hc).const_mul _
  simp only [hi,sum_mul,mul_assoc]
  refine ⟨integrable_finsetSum S hi',?_⟩
  rw [integral_finsetSum S hi']
  refine sum_congr rfl fun n hn => ?_
  rw [integral_const_mul]
  exact congrArg (c n * ·) (one_transform hc he hF ha hs (hS n hn))

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R15SpecHol

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {N k : ℕ} [NeZero N] {ι : Type} [Fintype ι] {S : Finset ℕ}

def positiveCost (N : ℕ) (ε : ℤ) (F : ℝ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ) :=
  ∫ z, R15Gram.orbit N (R15Gram.packet ε F S c) z ^ 2 ∂levelMeasure N

def holCost (N k : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) :=
  (32*(k:ℝ))^2 * positiveCost N 1 (holProfile k) S c

theorem supported_packet {F : ℝ → ℂ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hs : ∀ u ∉ Set.Icc x y, F u = 0) (hS : ∀ n ∈ S, 0 < n) :
    ∃ a b, 0 < a ∧ R15Gram.ScaledSupport F S a b := by
  let M := (S.sup id + 1:ℕ)
  have hm : 0 < M := Nat.succ_pos _
  refine ⟨x / (2*Real.pi*M),y / (2*Real.pi),by positivity,?_⟩
  intro n hn u hu
  have hn' := hS n hn
  have hle : n ≤ M := (Finset.le_sup (f:=id) hn).trans (Nat.le_succ _)
  apply scale_support (by positivity : 0 < 2*Real.pi*n) hs
  intro h
  apply hu
  refine ⟨le_trans ?_ h.1,le_trans h.2 ?_⟩
  · gcongr
  · exact div_le_div_of_nonneg_left hy.le (by positivity) (le_mul_of_one_le_right
      (by positivity) (by exact_mod_cast hn'))

theorem hol_sum (F : ι → PeterssonCuspSpace N k) (d : ι → ℂ) (n : ℕ) :
    holCoeff (∑ i, d i • F i) n = ∑ i, d i * holCoeff (F i) n := by
  unfold holCoeff
  have he (f : PeterssonCuspSpace N k) : peterssonInfinityCoefficient f n = peterssonInfinityLinear n f := rfl
  simp only [he,map_sum,map_smul,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem hol_packet (hk : 2 ≤ k) (F : ι → PeterssonCuspSpace N k)
    (hF : orthogonalFamily F) (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    let B := fun i => holCoeff (F i)
    (∑ i, ‖amplitude B S c i * transform (holProfile k) (holK k)‖^2) ≤
      positiveCost N 1 (holProfile k) S (fun n => conj (c n)) := by
  intro B
  let T := transform (holProfile k) (holK k)
  let d := fun i => conj (amplitude B S c i) * T
  let f := ∑ i, d i • F i
  have hd : (∑ i, ‖amplitude B S c i * T‖^2) = ∑ i, ‖d i‖^2 := by
    simp only [d,norm_mul,Complex.norm_conj]
  have hp : 0 < (k:ℝ)/2 := div_pos (Nat.cast_pos.mpr (by omega : 0 < k)) (by norm_num)
  have hx := mul_pos hp (Real.exp_pos (-8))
  have hy := mul_pos hp (Real.exp_pos 8)
  have hpr := (profile_smooth 0 hp).continuous
  have hsup := profile_support 0 hp
  obtain ⟨a,b,ha,h⟩ := supported_packet hx hy hsup hS
  obtain ⟨hi,hL⟩ := packet_pair (hol_cont f) (hol_table hk f) hpr hx hsup hS (fun n => conj (c n))
  obtain ⟨hj,hU⟩ := hol_mass hF d
  have hz := orbit_young ha (R15Gram.packet_continuous 1 hpr S (fun n => conj (c n)))
    (R15Gram.packet_supported 1 h (fun n => conj (c n))) (hol_inv f) hi hj
  have he : (∑ n ∈ S, conj (c n) * (conj (holCoeff f n) * T)) = ((∑ i, ‖d i‖^2 : ℝ) : ℂ) := by
    simp only [f,hol_sum,map_sum,sum_mul,mul_sum,Complex.ofReal_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm,← Complex.mul_conj]
    conv_rhs => lhs; unfold d amplitude; rw [map_sum,sum_mul]
    rw [sum_mul]
    simp_rw [map_mul]
    exact sum_congr rfl fun n _ => by dsimp only [B];ring
  change 2*‖_‖ ≤ positiveCost N 1 (holProfile k) S (fun n => conj (c n)) + _ at hz
  change _ = ∑ n ∈ S, conj (c n) * (conj (holCoeff f n) * T) at hL
  change (∫ z, ‖holForm f z‖^2 ∂levelMeasure N) = ∑ i, ‖d i‖^2 at hU
  change (∑ i, ‖amplitude B S c i * T‖^2) ≤ _
  rw [hL,he,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _),hU] at hz
  rw [hd]
  linarith

theorem hol_weight (hk : 2 ≤ k) (F : ι → PeterssonCuspSpace N k)
    (hF : orthogonalFamily F) (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    amplitudeSq (fun i => holCoeff (F i)) S c ≤ holCost N k S (fun n => conj (c n)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hol_packet hk F hF hS c) (sq_nonneg (32*(k:ℝ))))
  rw [mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  rw [norm_mul,mul_pow ‖_‖ ‖_‖,mul_left_comm]
  refine le_mul_of_one_le_right (sq_nonneg _) ?_
  rw [← mul_pow]
  exact one_le_pow₀ (hol_price hk)

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R16GramCost

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open scoped UpperHalfPlane MatrixGroups Pointwise Classical
noncomputable section

variable {d J : ℝ} {S : Finset ℕ} {ε : ℤ} {χ : ℝ → ℂ} {N : ℕ} [NeZero N]

theorem cost_le_positive (N : ℕ) [NeZero N] (ε : ℤ) {a b : ℝ}
    (ha : 0 < a) {F : ℝ → ℂ} (hF : Continuous F) (h : ScaledSupport F S a b) (c : ℕ → ℂ) :
    R15Spec.cost N ε F S c ≤ R15Spec.positiveCost N ε F S c := by
  rw [R15Spec.positiveCost,gram_eq N ha (packet_continuous ε hF S c)
    (packet_periodic ε F S c).periodic (packet_supported ε h c)]
  exact cost_gram N ε ha hF h c

theorem positive_single (N : ℕ) [NeZero N] (hε : ε ≠ 0) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {F : ℝ → ℂ} (hF : Continuous F)
    (h : ScaledSupport F S a b) (hB : ∀ x, ‖F x‖ ≤ 1) (c : ℕ → ℂ) :
    R15Spec.positiveCost N ε F S c ≤ Real.log (b/a) * coeffSq S c +
      off N (packet ε F S c) (packet ε F S c) a b := by
  rw [R15Spec.positiveCost,gram_eq N ha (packet_continuous ε hF S c)
    (packet_periodic ε F S c).periodic (packet_supported ε h c)]
  exact add_le_add_left (packet_diagonal hε ha hab hF h hB c) _

theorem positive_multiple {ι : Type*} (N : ℕ) [NeZero N] (hε : ε ≠ 0) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {F : ℝ → ℂ} (hF : Continuous F)
    (h : ScaledSupport F S a b) (hB : ∀ x, ‖F x‖ ≤ 1) (c : ℕ → ℂ)
    (T : Finset ι) (s : ι → ℍ → ℂ) (he : ∀ z, packet ε F S c z = ∑ i∈T,s i z)
    (hs : ∀ i∈T, Continuous (s i)) (ht : ∀ i∈T, IsPeriodic (s i))
    (hb : ∀ i∈T, Supported (s i) a b) :
    R15Spec.positiveCost N ε F S c ≤ Real.log (b/a) * coeffSq S c +
      ∑ i∈T,∑ j∈T,off N (s i) (s j) a b := by
  have ho := orbit_family T s N ha hs ht hb
  rw [←funext he] at ho
  simp_rw [← he] at ho
  exact ho.trans (add_le_add_left (packet_diagonal hε ha hab hF h hB c) _)

theorem left_prices (N : ℕ) [NeZero N] (hε : ε ≠ 0) (T : ℝ)
    (hd : 0<d) (χ : ℝ → ℂ) (ξ : ℝ) (hJ : 0<J) (r : ℤ) (e k : ℕ) :
    let S := leftFreq k J
    let c := leftCoeff χ ξ J r e k
    let s := leftSeed ε T d χ ξ J r e k
    let a := lowHeight d (2^k*J)
    let b := 2 * highHeight d (2^k*J)
    R15Spec.cost N ε (R15Spec.profile T d) S c ≤
      R15Spec.positiveCost N ε (R15Spec.profile T d) S c ∧
    R15Spec.positiveCost N ε (R15Spec.profile T d) S c ≤ 18 * coeffSq S c + off N s s a b := by
  intro S c s a b
  have hp := (R15Spec.profile_smooth T hd).continuous
  obtain ⟨ha,hab,hlog⟩ := broad_heights hd (show 0 < 2^k*J by positivity)
  have h := left_scaled T hd hJ k
  exact ⟨cost_le_positive N ε ha hp h c, (positive_single N hε ha hab hp h (profile_bound T d) c).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hlog (coeffSq_nonneg S c)) _)⟩

theorem left_card (hJ : 1 ≤ J) : ((leftBand J).card:ℝ) ≤ 3*J := by
  have h := Nat.floor_le (by linarith : 0 ≤ 2*J)
  have h₁ : (leftBand J).card ≤ ⌊2*J⌋₊ + 1 := by rw [leftBand,Nat.card_Icc];omega
  have h₂ : ((leftBand J).card:ℝ) ≤ (⌊2*J⌋₊:ℝ) + 1 := by exact_mod_cast h₁
  linarith

theorem left_mass (χ : ℝ → ℂ) (ξ J : ℝ) (r : ℤ) (e k : ℕ) :
    coeffSq (leftFreq k J) (leftCoeff χ ξ J r e k) = ∑ m∈leftBand J, ‖χ (m/J)‖^2 := by
  rw [coeffSq,leftFreq,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro m _
    have hp : ‖cuspPhase m ((r:ℝ)/e)‖ = 1 := by simp [cuspPhase,Complex.norm_exp]
    rw [leftCoeff_mul,norm_mul,norm_mul,hp,norm_spectralPhase,mul_one,mul_one]
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^k) h

theorem left_mass_le (hJ : 1 ≤ J) {B : ℝ} (hχ : ∀ x, ‖χ x‖ ≤ B)
    (ξ : ℝ) (r : ℤ) (e k : ℕ) :
    coeffSq (leftFreq k J) (leftCoeff χ ξ J r e k) ≤ 3*J*B^2 := by
  rw [left_mass]
  refine (Finset.sum_le_card_nsmul _ _ (B^2) (fun _ _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hχ _) 2)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (left_card hJ) (sq_nonneg _)

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15PeakScale

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal
noncomputable section
open R15Gram
variable {q M L A B l : ℕ} [NeZero q] {a b K C D : ℝ}

open R13Mass
open scoped UpperHalfPlane
variable {P z R τ j f g : ℕ} [NeZero P] {s t : ℍ → ℂ} {U V : ℝ}

  
structure Common (A B l : ℕ) (a b K C D : ℝ) : Prop where
  aC : (A:ℝ) ≤ C
  bC : (B:ℝ) ≤ C
  d1 : 1 ≤ D
  d2 : D ≤ (2:ℝ)^l
  k1 : 1 ≤ K
  lo : 0 < a
  hi : a ≤ b
  ratio : b ≤ K^2*a

structure Branch (A L : ℕ) (a b K C D : ℝ) : Prop where
  large : 0 < L
  lower : 1 ≤ a*L*D*(K*C)
  upper : (A:ℝ)*L*b*D ≤ K

theorem scale_of_common (h : Common (2^j*f) (2^j*g) l a b K C D)
    (hL : Branch (2^j*f) L a b K C D) (hu : 0 < f) (hv : 0 < g)
    {O : ℕ} (ho : Odd O) (hf : f < O) (hg : g < O)
    (hm : O ∣ M) (hq : q = M*L) (hQ : (q:ℝ) ≤ 1/a) :
    Scale q M L (2^j*f) (2^j*g) l a b K C D := by
  have hq' := NeZero.pos q
  have hp : 0 < M := Nat.pos_of_ne_zero (fun he => by rw [hq,he,zero_mul] at hq';omega)
  refine ⟨hq,hL.large,hp,by positivity,by positivity,h.aC,h.bC,h.d1,h.d2,h.k1,?_,hL.upper,
    fun hpr => projected_nz hm ⟨L,hq⟩ ho hu hf hv hg j hpr,h.lo,h.hi,h.ratio⟩
  have hd := zero_lt_one.trans_le h.d1
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr hL.large
  rw [div_le_iff₀ hd,← mul_le_mul_iff_right₀ (mul_pos h.lo hl)]
  have he : (q:ℝ) = (M:ℝ)*L := by exact_mod_cast hq
  have hx := (le_div_iff₀ h.lo).mp hQ
  rw [he] at hx
  calc
    _ = (M:ℝ)*L*a := by ring
    _ ≤ 1 := hx
    _ ≤ _ := hL.lower.trans_eq (by ring)

def uniformTau (A B l : ℕ) (a K C D : ℝ) (τ : ℕ) : Prop :=
  ∀ M : ℕ, (M:ℝ) ≤ 1/a → divisorBudget A B M l K C D τ

theorem off_left (ho : Odd P) (hf : 0 < f) (hfp : f < P)
    (h : Common (2^j*f) (2^j*f) l a b K C D) (hL : Branch (2^j*f) 1 a b K C D)
    (hτ : uniformTau (2^j*f) (2^j*f) l a K C D τ)
    (hs : Bound s (single (2^j*f) D) a b U)
    (ht : Bound t (fun x => single (2^j*f) D (-x)) a b V) :
    off P s t a b ≤ pay a b K C D U V (2^j*f) 1 l τ * factors a P (2^j*f) := by
  refine single_sum h.lo h.hi ((Nat.cast_nonneg _).trans h.aC) h.d1 (by positivity)
    hs ht (fun q hq => ?_)
  have hm := (mem_moduli q).mp hq
  exact ⟨scale_of_common h hL hf hf ho hfp hfp q.property.2 (by simp) hm,hτ _ hm⟩

theorem off_right {G : ℕ} (hP : P = G*L*R) (ho : Odd P) (hf : 0 < f) (hg : 0 < g)
    (hfl : f < G*L) (hgl : g < G*L) (hfr : f < G*R) (hgr : g < G*R)
    (h : Common (2^j*f) (2^j*g) l a b K C D)
    (hL : Branch (2^j*f) L a b K C D) (hR : Branch (2^j*f) R a b K C D)
    (hτ : uniformTau (2^j*f) (2^j*g) l a K C D τ)
    (hs : Bound s (two (2^j*f) L R D) a b U)
    (ht : Bound t (fun x => two (2^j*g) L R D (-x)) a b V) :
    off P s t a b ≤ (pay a b K C D U V (2^j*f) L l τ * 4 * (grids l).card * countCost K C D τ)
        * factors a P (L.gcd R * (2^j*f)) := by
  refine mixed_sum h.lo h.hi ((Nat.cast_nonneg _).trans h.aC) h.d1 (by positivity)
    (Nat.gcd_pos_of_pos_left R hL.large) hs ht (fun q hq => ?_)
  have hm := (mem_moduli q).mp hq
  obtain ⟨d,he⟩ := q.property.2
  have hl : Odd (G*L) := ho.of_dvd_nat ⟨R,hP⟩
  have hr : Odd (G*R) := ho.of_dvd_nat ⟨L,by rw [hP];ring⟩
  have e₁ : q.val = d*G*R*L := by rw [he,hP];ring
  have e₂ : q.val = d*G*L*R := by rw [he,hP];ring
  have hu {m k : ℕ} (e : q.val = m*k) : divisorBudget (2^j*f) (2^j*g) m l K C D τ :=
    hτ m ((Nat.cast_le.mpr (Nat.le_of_dvd q.property.1 ⟨k,e⟩)).trans hm)
  refine ⟨d*G*R,d*G*L,scale_of_common h hL hf hg hr hfr hgr ⟨d,by ring⟩ e₁ hm,
    scale_of_common h hR hf hg hl hfl hgl ⟨d,by ring⟩ e₂ hm,?_,hu e₁,hu e₂⟩
  rw [e₂,Nat.lcm_comm]
  exact lcm_levels (d*G) L R

end
end Goldbach.Dyadic2k.HighModulus.R15
end

