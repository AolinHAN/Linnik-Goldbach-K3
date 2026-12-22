import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part003

section

/-! The additive character of a fibre of the product map. -/

noncomputable section
namespace WeakChenS1.Geo
open Finset Goldbach.Dyadic2k.HighModulus

def kl (q m n : ℕ) : ℂ :=
  if h : q ≠ 0 then
    letI : NeZero q := ⟨h⟩
    kloostermanSum q m n
  else 0

theorem kl_eq (q m n : ℕ) [NeZero q] :
    kl q m n = kloostermanSum q m n := by
  rw [kl, dite_eq_left (NeZero.ne q)]

def fiber {q : ℕ} [NeZero q] (m n : ℕ) (z : ZMod q) : ℂ :=
  ∑ x : ZMod q, if x*z = n then ZMod.stdAddChar ((m:ZMod q)*x) else 0

private theorem vanishing {q : ℕ} [NeZero q] {x : ZMod q} (h : ¬ IsUnit x) (n : ℕ) :
    (∑ z : ZMod q, if x*z = n then ZMod.stdAddChar z else 0) = 0 := by
  have hk : ¬ Function.Injective (fun z : ZMod q => x*z) := by
    intro hi
    obtain ⟨y,hy⟩ := (Finite.injective_iff_surjective.mp hi) 1
    exact h ⟨⟨x,y,hy,(mul_comm y x).trans hy⟩,rfl⟩
  unfold Function.Injective at hk
  push Not at hk
  obtain ⟨u,v,huv,hn⟩ := hk
  let f (z : ZMod q) := if x*z = n then ZMod.stdAddChar z else 0
  have shift (a : ZMod q) :
      (∑ z : ZMod q, f (z+a)) = ∑ z : ZMod q, f z :=
    Equiv.sum_comp (Equiv.addRight a) f
  have zero : x*(u-v)=0 := by rw [mul_sub,huv,sub_self]
  have hmul : (∑ z, f z) * ZMod.stdAddChar (u-v) = ∑ z, f z := by
    conv_rhs => rw [← shift (u-v)]
    rw [sum_mul]
    apply sum_congr rfl
    intro z _
    simp only [f,mul_add,zero,add_zero,AddChar.map_add_eq_mul,ite_mul,zero_mul]
  have hne : ZMod.stdAddChar (u-v) ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := q)).map_zero_eq_one]
    exact fun he => sub_ne_zero.mpr hn (ZMod.injective_stdAddChar he)
  exact (mul_eq_zero.mp (by rw [mul_sub,hmul,mul_one,sub_self] :
    (∑ z, f z)*(ZMod.stdAddChar (u-v)-1)=0)).resolve_right (sub_ne_zero.mpr hne)

theorem kl_product (q m n : ℕ) [NeZero q] :
    kl q m n = ∑ z : ZMod q, ZMod.stdAddChar z * fiber m n z := by
  classical
  let t (x : ZMod q) := ZMod.stdAddChar ((m:ZMod q)*x) *
    (∑ z : ZMod q, if x*z = n then ZMod.stdAddChar z else 0)
  calc
    _ = ∑ x ∈ univ.filter (fun x : ZMod q => IsUnit x), t x := by
      rw [kl_eq,kloostermanSum]
      refine sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q)) (fun u _ =>
        mem_filter.mpr ⟨mem_univ _,u.isUnit⟩) (fun _ _ _ _ hu => Units.ext hu) ?_ ?_
      · intro x hx
        obtain ⟨u,rfl⟩ := (mem_filter.mp hx).2
        exact ⟨u,mem_univ _,rfl⟩
      · intro u _
        have he (z : ZMod q) : (u:ZMod q)*z=n ↔ z=(n:ZMod q)*(↑u⁻¹:ZMod q) := by
          conv_rhs => rw [← u.isUnit.mul_right_inj]
          have hinv : (u:ZMod q)*(↑u⁻¹:ZMod q)=1 := u.val_inv
          rw [mul_comm (n:ZMod q),← mul_assoc,hinv,one_mul]
        simp only [t,he,sum_ite_eq',mem_univ,ite_true,AddChar.map_add_eq_mul]
    _ = ∑ x : ZMod q, t x := by
      refine sum_subset (filter_subset _ _) (fun x hx hx' => ?_)
      have hu : ¬ IsUnit x := fun hu => hx' (mem_filter.mpr ⟨hx,hu⟩)
      simp only [t,vanishing hu,mul_zero]
    _ = _ := by
      simp only [t,fiber,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by
        simp only [mul_ite,ite_mul,zero_mul,mul_zero,mul_comm (ZMod.stdAddChar z)]

theorem char_nat (q n : ℕ) [NeZero q] :
    ZMod.stdAddChar (n : ZMod q) =
      Complex.exp (2 * Real.pi * Complex.I * n / q) := by
  simpa only [Int.cast_natCast] using (ZMod.stdAddChar_coe (N:=q) (n:ℤ))

theorem char_scale (d r n : ℕ) [NeZero d] [NeZero r] :
    ZMod.stdAddChar ((d*n:ℕ):ZMod (d*r)) = ZMod.stdAddChar (n:ZMod r) := by
  rw [char_nat,char_nat,Nat.cast_mul,Nat.cast_mul]
  congr 1
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hr : (r:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  field_simp

theorem of_digits (d r : ℕ) [NeZero d] [NeZero r] (f : ZMod (d*r) → ℂ) :
    (∑ x, f x) = ∑ y : ZMod r, ∑ z : ZMod d,
      f (((y.val+r*z.val:ℕ):ZMod (d*r))) := by
  let m (p : ZMod r × ZMod d) : ZMod (d*r) := ((p.1.val+r*p.2.val:ℕ):ZMod (d*r))
  have hm : Function.Bijective m := by
    apply (Fintype.bijective_iff_surjective_and_card m).mpr
    refine ⟨fun x => ?_,by rw [Fintype.card_prod,ZMod.card,ZMod.card,ZMod.card,mul_comm]⟩
    have h : x.val / r < d := (Nat.div_lt_iff_lt_mul (NeZero.pos r)).mpr x.val_lt
    refine ⟨((x.val : ZMod r),((x.val / r : ℕ):ZMod d)),?_⟩
    change (((x.val:ZMod r).val+r*((x.val/r:ℕ):ZMod d).val:ℕ):ZMod (d*r)) = _
    rw [ZMod.val_natCast_of_lt h,ZMod.val_natCast,Nat.mod_add_div,ZMod.natCast_zmod_val]
  rw [← Fintype.sum_prod_type' (fun y : ZMod r => fun z : ZMod d => f (m (y,z)))]
  exact (Equiv.sum_comp (Equiv.ofBijective m hm) f).symm

private theorem scaled_iff (d r n x : ℕ) [NeZero d] [NeZero r] :
    (((d*x:ℕ):ZMod (d*r))=n) ↔ d∣n ∧ (x:ZMod r)=(↑(n/d:ℕ):ZMod r) := by
  have h (h' : d∣n) : (((d*x:ℕ):ZMod (d*r))=n) ↔ (x:ZMod r)=(↑(n/d:ℕ):ZMod r) := by
    rw [ZMod.natCast_eq_natCast_iff,ZMod.natCast_eq_natCast_iff]
    exact (show d*x ≡ n [MOD d*r] ↔ _ from by
      conv_lhs => rhs; rw [← Nat.mul_div_cancel' h']
      exact Nat.ModEq.mul_left_cancel_iff' (NeZero.ne d))
  by_cases hd : d ∣ n
  · simpa only [hd,true_and] using h hd
  have hn : ¬((↑(d*x:ℕ):ZMod (d*r))=n) := by
    intro he
    have hc := congrArg (ZMod.castHom (dvd_mul_right d r) (ZMod d)) he
    rw [map_natCast,map_natCast,Nat.cast_mul,ZMod.natCast_self,zero_mul] at hc
    exact hd ((ZMod.natCast_eq_zero_iff _ _).mp hc.symm)
  simp only [hd,hn,false_and]

private theorem digit_wave (d r m y : ℕ) [NeZero d] [NeZero r] :
    (∑ z : ZMod d, ZMod.stdAddChar ((m:ZMod (d*r))*((y+r*z.val:ℕ):ZMod (d*r)))) =
      if d ∣ m then d * ZMod.stdAddChar (((m/d:ℕ):ZMod r)*(y:ZMod r)) else 0 := by
  have ht (z : ZMod d) :
      ZMod.stdAddChar ((m:ZMod (d*r))*((y+r*z.val:ℕ):ZMod (d*r))) =
      ZMod.stdAddChar ((m:ZMod (d*r))*(y:ZMod (d*r))) * ZMod.stdAddChar ((m:ZMod d)*z) := by
    rw [Nat.cast_add,mul_add,AddChar.map_add_eq_mul]
    congr 1
    rw [← Nat.cast_mul,show m*(r*z.val)=r*(m*z.val) by ring]
    have hs : ZMod.stdAddChar ((r*(m*z.val):ℕ):ZMod (d*r)) =
        ZMod.stdAddChar ((m*z.val:ℕ):ZMod d) := by
      rw [char_nat,char_nat,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
      congr 1
      have hd : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
      have hr : (r:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
      field_simp
    rw [hs,Nat.cast_mul,ZMod.natCast_zmod_val]
  simp_rw [ht]
  simp_rw [mul_comm (m:ZMod d)]
  rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _)]
  simp only [ZMod.natCast_eq_zero_iff]
  by_cases h : d∣m
  · rw [ite_eq_left h,ite_eq_left h,ZMod.card, mul_comm]
    have eq : m*y = d*(m/d*y) := by rw [← mul_assoc,Nat.mul_div_cancel' h]
    rw [← Nat.cast_mul,eq,char_scale,Nat.cast_mul]
  · simp [h]

theorem fiber_unit (d r m n : ℕ) [NeZero d] [NeZero r] (u : (ZMod r)ˣ) :
    fiber m n ((↑(d*(u:ZMod r).val:ℕ)):ZMod (d*r)) =
      if d∣m ∧ d∣n then d * ZMod.stdAddChar
        (((m/d:ℕ):ZMod r) * ((n/d:ℕ):ZMod r) * (↑u⁻¹:ZMod r)) else 0 := by
  rw [fiber,of_digits]
  have he (y : ZMod r) (z : ZMod d) :
      (((y.val+r*z.val:ℕ):ZMod (d*r)) * ((d*(u:ZMod r).val:ℕ):ZMod (d*r))=n) ↔
      d∣n ∧ y = ((n/d:ℕ):ZMod r)*(↑u⁻¹:ZMod r) := by
    rw [← Nat.cast_mul,show (y.val+r*z.val)*(d*(u:ZMod r).val) =
      d*((y.val+r*z.val)*(u:ZMod r).val) by ring,scaled_iff]
    simp only [Nat.cast_mul,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_self,zero_mul,add_zero]
    refine and_congr_right' ?_
    conv_rhs => rw [← u.isUnit.mul_left_inj]
    have hinv : (↑u⁻¹:ZMod r)*(u:ZMod r)=1 := u.inv_val
    rw [mul_assoc,hinv,mul_one]
  simp_rw [he]
  simp_rw [← ite_sum_zero]
  simp_rw [digit_wave,ZMod.natCast_zmod_val]
  by_cases hn : d∣n <;> by_cases hm : d∣m <;>
    simp [hn,hm,mul_assoc]

end WeakChenS1.Geo
end

/-! Selberg's divisor expansion, normalized by the modulus. -/

noncomputable section
namespace WeakChenS1.Geo
open Finset Goldbach.Dyadic2k.HighModulus ArithmeticFunction

def normKl (q m n : ℕ) := kl q m n / (q:ℂ)

private theorem cells (d r : ℕ) [NeZero d] [NeZero r] (f : ZMod (d*r) → ℂ) :
    (∑ z ∈ univ.filter (fun z : ZMod (d*r) => z.val.gcd (d*r)=d), f z) =
      ∑ u : (ZMod r)ˣ, f ((↑(d*(u:ZMod r).val:ℕ)):ZMod (d*r)) := by
  symm
  have hd := NeZero.pos d
  have hv (u : (ZMod r)ˣ) : ((↑(d*(u:ZMod r).val:ℕ)):ZMod (d*r)).val =
      d*(u:ZMod r).val := ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hd)
  apply sum_bij (fun (u : (ZMod r)ˣ) _ => ((↑(d*(u:ZMod r).val:ℕ)):ZMod (d*r)))
  · intro u _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [hv,Nat.gcd_mul_left,(ZMod.val_coe_unit_coprime u).gcd_eq_one,mul_one]
  · intro u _ v _ he
    have eq := congrArg ZMod.val he
    rw [hv,hv] at eq
    have hx := congrArg (fun n : ℕ => (n:ZMod r)) (Nat.eq_of_mul_eq_mul_left hd eq)
    exact Units.ext (by simpa only [ZMod.natCast_zmod_val] using hx)
  · intro z hz
    have h := (mem_filter.mp hz).2
    have hc := Nat.coprime_div_gcd_div_gcd (show 0<z.val.gcd (d*r) by rw [h]; exact hd)
    rw [h,Nat.mul_div_cancel_left _ hd] at hc
    have hdv : d ∣ z.val := by simpa only [h] using Nat.gcd_dvd_left z.val (d*r)
    have hlt : z.val/d<r := (Nat.div_lt_iff_lt_mul hd).mpr ((ZMod.val_lt z).trans_eq (mul_comm _ _))
    refine ⟨ZMod.unitOfCoprime _ hc,mem_univ _,?_⟩
    rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt hlt,Nat.mul_div_cancel' hdv,
      ZMod.natCast_zmod_val]
  · intro _ _
    rfl

private theorem cell_kl (d r m n : ℕ) [NeZero d] [NeZero r] :
    (∑ z ∈ univ.filter (fun z : ZMod (d*r) => z.val.gcd (d*r)=d),
      ZMod.stdAddChar z * fiber m n z) =
    if d∣m ∧ d∣n then d * kl r 1 ((m/d)*(n/d)) else 0 := by
  rw [cells]
  by_cases h : d∣m ∧ d∣n
  · rw [ite_eq_left h,kl_eq,kloostermanSum,mul_sum]
    apply sum_congr rfl
    intro u _
    rw [char_scale,ZMod.natCast_zmod_val,fiber_unit,ite_eq_left h,AddChar.map_add_eq_mul,
      Nat.cast_one,one_mul,Nat.cast_mul]
    ring
  · simp only [fiber_unit,ite_eq_right h,mul_zero,sum_const_zero]

def common (q m n : ℕ) := q.gcd (m.gcd n)

theorem dvd_common {d q m n : ℕ} : d ∣ common q m n ↔ d ∣ q ∧ d ∣ m ∧ d ∣ n := by
  constructor
  · exact fun h => ⟨h.trans (Nat.gcd_dvd_left _ _),
      (h.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_left _ _),
      (h.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_right _ _)⟩
  · exact fun ⟨h₁,h₂,h₃⟩ => Nat.dvd_gcd h₁ (Nat.dvd_gcd h₂ h₃)

theorem common_pos {q : ℕ} (hq : 0 < q) (m n : ℕ) : 0 < common q m n :=
  Nat.gcd_pos_of_pos_left _ hq

theorem selberg {q : ℕ} (hq : 0 < q) (m n : ℕ) :
    normKl q m n = ∑ d ∈ (common q m n).divisors,
      normKl (q/d) 1 ((m/d)*(n/d)) := by
  let modulus_ne : NeZero q := ⟨hq.ne'⟩
  have hdiv : (common q m n).divisors = q.divisors.filter (fun d => d∣m ∧ d∣n) := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,dvd_common]
    have hq₁ := hq.ne'
    have hq₂ := (common_pos hq m n).ne'
    tauto
  have hh (z : ZMod q) (_ : z ∈ univ) : z.val.gcd q ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hq.ne'⟩
  rw [normKl,kl_product,← sum_fiberwise_of_maps_to hh,sum_div,hdiv,sum_filter]
  apply sum_congr rfl
  intro d hd
  have hd₀ := Nat.pos_of_mem_divisors hd
  have dd := Nat.dvd_of_mem_divisors hd
  obtain ⟨r,rfl⟩ := dd
  let denom_ne : NeZero d := ⟨hd₀.ne'⟩
  let quotient_ne : NeZero r := ⟨(Nat.pos_of_mul_pos_left hq).ne'⟩
  rw [cell_kl,Nat.mul_div_cancel_left _ hd₀]
  by_cases h : d∣m ∧ d∣n
  · rw [ite_eq_left h,ite_eq_left h,normKl,Nat.cast_mul]
    have hdc : (d:ℂ) ≠ 0 := by exact_mod_cast hd₀.ne'
    exact mul_div_mul_left _ _ hdc
  · simp [h]

private theorem common_scale (q m n k : ℕ) :
    common (k*q) (k*m) (k*n) = k*common q m n := by
  rw [common,common,Nat.gcd_mul_left,Nat.gcd_mul_left]

private theorem multiple_div {d k : ℕ} (hd : d ∣ k) (q : ℕ) :
    (k*q)/d = (k/d)*q := by
  obtain ⟨t,rfl⟩ := hd
  by_cases h : d=0
  · simp [h]
  · rw [mul_assoc,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h),
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h)]

private theorem primitive_inverse {q m n : ℕ} (hq : 0 < q) (hc : common q m n = 1)
    (k : ℕ) (hk : 0 < k) :
    normKl (k*q) 1 (k*m*(k*n)) =
      ∑ d ∈ k.divisors, (moebius d : ℂ) * normKl ((k/d)*q) ((k/d)*m) ((k/d)*n) := by
  let f := fun i : ℕ => normKl (i*q) 1 (i*m*(i*n))
  let g := fun i : ℕ => normKl (i*q) (i*m) (i*n)
  have he (i : ℕ) (hi : 0 < i) : ∑ j ∈ i.divisors, f j = g i := by
    rw [← Nat.sum_div_divisors i f]
    unfold g
    rw [selberg (Nat.mul_pos hi hq),common_scale,hc,mul_one]
    apply sum_congr rfl
    intro d hd
    simp only [f,multiple_div (Nat.dvd_of_mem_divisors hd)]
  have hr := sum_eq_iff_sum_mul_moebius_eq.mp he k hk
  rw [Nat.sum_divisorsAntidiagonal (fun i j => (moebius i : ℂ)*g j)] at hr
  exact hr.symm

theorem selberg_inverse {q : ℕ} (hq : 0 < q) (m n : ℕ) :
    normKl q 1 (m*n) = ∑ d ∈ (common q m n).divisors,
      (moebius d : ℂ) * normKl (q/d) (m/d) (n/d) := by
  let k := common q m n
  have hk : 0<k := common_pos hq m n
  obtain ⟨hq',hm',hn'⟩ := dvd_common.mp (dvd_refl k)
  let x := q/k
  let y := m/k
  let z := n/k
  have hx : k*x=q := Nat.mul_div_cancel' hq'
  have hy : k*y=m := Nat.mul_div_cancel' hm'
  have hz : k*z=n := Nat.mul_div_cancel' hn'
  have hx₀ : 0 < x := Nat.pos_of_mul_pos_left (hx.symm ▸ hq : 0 < k*x)
  have hc : common x y z = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hk
    rw [← common_scale,hx,hy,hz,mul_one]
  have he := primitive_inverse hx₀ hc k hk
  rw [hx,hy,hz] at he
  refine he.trans (sum_congr rfl ?_)
  intro d hd
  have dd := Nat.dvd_of_mem_divisors hd
  rw [← multiple_div dd x,← multiple_div dd y,← multiple_div dd z,hx,hy,hz]

end WeakChenS1.Geo
end

end

section

/-!
At a geometric sum over the cusp pair (r,s), shift factors between its two
frequencies. The level at each step retains the part of s left after the gcd.
No assumption on the common divisors of the frequencies and the modulus.
-/
noncomputable section
namespace WeakChenS1.Geo

open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open ArithmeticFunction Finset

def lhs (rev : Bool) (m : ℕ) := if rev then 1 else m
def rhs (rev : Bool) (m n : ℕ) := if rev then m*n else n
def coeff (rev : Bool) (d : ℕ) : ℂ := if rev then (moebius d:ℂ) else 1

theorem lr (rev : Bool) (m n : ℕ) : lhs rev m * rhs rev m n = m*n := by
  cases rev <;> simp [lhs,rhs]

theorem rtimes (rev : Bool) (m n u : ℕ) : rhs rev m (n*u) = rhs rev m n * u := by
  cases rev <;> simp [rhs,mul_assoc]

theorem coeff_norm (rev : Bool) (d : ℕ) : ‖coeff rev d‖ ≤ 1 := by
  cases rev
  · simp [coeff]
  · rcases moebius_eq_or d with h|h|h <;> simp [coeff,h]

theorem kl_step (rev : Bool) (q m n : ℕ) (hq : 0 < q) :
    normKl q (lhs rev m) (rhs rev m n) = ∑ d ∈ (common q m n).divisors,
      coeff rev d * normKl (q/d) (lhs (!rev) (m/d)) (rhs (!rev) (m/d) (n/d)) := by
  cases rev
  · simpa only [lhs,rhs,coeff,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,one_mul] using
      selberg hq m n
  · exact selberg_inverse hq m n

theorem common_coprime {q u : ℕ} (hu : u.Coprime q) (m n : ℕ) :
    common q m (n*u) = common q m n := by
  apply Nat.dvd_antisymm
  · obtain ⟨hq,hm,hn⟩ := dvd_common.mp (dvd_refl (common q m (n*u)))
    exact dvd_common.mpr ⟨hq,hm,(hu.symm.coprime_dvd_left hq).dvd_of_dvd_mul_right hn⟩
  · obtain ⟨hq,hm,hn⟩ := dvd_common.mp (dvd_refl (common q m n))
    exact dvd_common.mpr ⟨hq,hm,dvd_mul_of_dvd_left hn _⟩

def twist {r q : ℕ} (hr : r.Coprime q) (ε : ℤ) : ZMod q :=
  (↑(ZMod.unitOfCoprime r hr)⁻¹:ZMod q)*(ε:ZMod q)

theorem twist_unit {r q : ℕ} (hr : r.Coprime q) {ε : ℤ} (he : |ε|=1) :
    (twist hr ε).val.Coprime q := by
  have hu : IsUnit (ε:ZMod q) := by
    rcases (abs_eq (by norm_num : (0:ℤ)≤1)).mp he with h|h <;> simp [h]
  have hh : IsUnit (twist hr ε) := ((ZMod.unitOfCoprime r hr)⁻¹).isUnit.mul hu
  rcases hh with ⟨u,hu'⟩
  rw [← hu']
  exact ZMod.val_coe_unit_coprime _

theorem twist_mul {r q : ℕ} (hr : r.Coprime q) (ε : ℤ) :
    (r:ZMod q) * twist hr ε = (ε:ZMod q) := by
  have h := (ZMod.unitOfCoprime r hr).val_inv
  unfold twist
  rw [← mul_assoc,← ZMod.coe_unitOfCoprime r hr]
  change (↑(ZMod.unitOfCoprime r hr) * (ZMod.unitOfCoprime r hr).inv) * _ = _
  rw [h,one_mul]

theorem twist_cast {r q p : ℕ} [NeZero q] (hr : r.Coprime q) (hp : r.Coprime p)
    (hd : p ∣ q) (ε : ℤ) : ((twist hr ε).val:ZMod p) = twist hp ε := by
  apply (ZMod.isUnit_iff_coprime _ _ |>.mpr hp).mul_right_inj.mp
  have h : (r:ZMod q) * ((twist hr ε).val:ZMod q) = (ε:ZMod q) := by
    rw [ZMod.natCast_zmod_val,twist_mul]
  have h' := congrArg (ZMod.castHom hd (ZMod p)) h
  rw [map_mul,map_natCast,map_natCast,map_intCast] at h'
  exact h'.trans (twist_mul hp ε).symm

def cut (s d : ℕ) := s / s.gcd d
def stride (s d : ℕ) := d / s.gcd d

theorem cut_pos {s : ℕ} (hs : 0 < s) (d : ℕ) : 0 < cut s d :=
  Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hs)

theorem stride_pos (s : ℕ) {d : ℕ} (hd : 0 < d) : 0 < stride s d :=
  Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hd)

theorem stride_mul (s d c : ℕ) : s*(stride s d*c) = d*(cut s d*c) := by
  have hl : s.gcd d * cut s d = s := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hr : s.gcd d * stride s d = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  calc
    _ = (s.gcd d * cut s d) * (stride s d*c) := by rw [hl]
    _ = (s.gcd d * stride s d) * (cut s d*c) := by ring
    _ = _ := by rw [hr]

theorem stride_dvd {s d : ℕ} (hd : 0 < d) (c : ℕ) :
    stride s d ∣ c ↔ d ∣ s*c := by
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨_,stride_mul _ _ _⟩
  intro h
  have hg : 0 < s.gcd d := Nat.gcd_pos_of_pos_right _ hd
  have hc : (cut s d).Coprime (stride s d) := Nat.coprime_div_gcd_div_gcd hg
  apply hc.symm.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [← mul_assoc,show s.gcd d * cut s d = s from Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    show s.gcd d * stride s d = d from Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact h

def line (rev : Bool) (r s : ℕ) (ε : ℤ) (Φ : ℝ → ℂ) (m n c : ℕ) :=
  geomTerm r s c ε Φ (lhs rev m) (rhs rev m n)

theorem line_eq {r s c : ℕ} (hp : 0 < s*c) (hr : r.Coprime (s*c))
    (rev : Bool) (ε : ℤ) (Φ : ℝ → ℂ) (m n : ℕ) :
    line rev r s ε Φ m n c =
      Φ (argument r s c m n) * normKl (s*c) (lhs rev m)
        (rhs rev m n * (twist hr ε).val) / (Real.sqrt r : ℂ) := by
  let level_ne : NeZero (s*c) := ⟨hp.ne'⟩
  rw [line,geomTerm,dite_eq_left ⟨hr,hp.ne'⟩]
  dsimp only
  rw [normKl,kl_eq,argument,← Nat.cast_mul,lr,Nat.cast_mul]
  push_cast
  rw [ZMod.natCast_zmod_val]
  unfold twist
  have hx : (↑(ZMod.unitOfCoprime r hr)⁻¹:ZMod (s*c)) * ((ε:ZMod (s*c))*↑(rhs rev m n)) =
      ((rhs rev m n:ℕ):ZMod (s*c)) * ((↑(ZMod.unitOfCoprime r hr)⁻¹:ZMod (s*c))*(ε:ZMod (s*c))) := by ring
  rw [hx]
  ring

theorem scaled_arg (r s d c m n : ℕ) (hd : 0 < d) (hm : d∣m) (hn : d∣n) :
    argument r s (stride s d*c) m n = argument r (cut s d) c (m/d) (n/d) := by
  have hm' : (m:ℝ) = d * ((m/d:ℕ):ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hm).symm
  have hn' : (n:ℝ) = d * ((n/d:ℕ):ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hn).symm
  rw [argument,argument,stride_mul,hm',hn',
    show (d:ℝ)*((m/d:ℕ):ℝ)*(d*((n/d:ℕ):ℝ)) =
      (d:ℝ)^2*(((m/d:ℕ):ℝ)*((n/d:ℕ):ℝ)) by ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg _),Nat.cast_mul]
  have hd' : (d:ℝ) ≠ 0 := by positivity
  rw [show 4*Real.pi*((d:ℝ)*Real.sqrt (((m/d:ℕ):ℝ)*((n/d:ℕ):ℝ))) =
      d * (4*Real.pi*Real.sqrt (((m/d:ℕ):ℝ)*((n/d:ℕ):ℝ))) by ring,
      mul_assoc (d:ℝ), mul_div_mul_left _ _ hd']

theorem norm_twist {r q p : ℕ} [NeZero q] [NeZero p] (hr : r.Coprime q) (hp : r.Coprime p)
    (hd : p ∣ q) (ε : ℤ) (a b : ℕ) :
    normKl p a (b*(twist hr ε).val) = normKl p a (b*(twist hp ε).val) := by
  rw [normKl,normKl,kl_eq,kl_eq,Nat.cast_mul,Nat.cast_mul,
    twist_cast hr hp hd ε, ZMod.natCast_zmod_val]

theorem quotient_mul {d k : ℕ} (hd : d ∣ k) (q : ℕ) :
    (k*q)/d = (k/d)*q := by
  obtain ⟨t,rfl⟩ := hd
  by_cases h : d=0
  · simp [h]
  · rw [mul_assoc,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h),
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h)]

theorem line_zero {r s c : ℕ} (h : ¬ (r.Coprime (s*c) ∧ s*c ≠ 0))
    (rev : Bool) (ε : ℤ) (Φ : ℝ → ℂ) (m n : ℕ) :
    line rev r s ε Φ m n c = 0 := by
  rw [line,geomTerm,dite_eq_right h]

theorem line_cut {r s d c : ℕ} (hp : 0 < s*c) (hr : r.Coprime (s*c))
    (hd : 0 < d) (hdiv : stride s d ∣ c) (rev : Bool) (ε : ℤ)
    (Φ : ℝ → ℂ) (m n : ℕ) (hm : d∣m) (hn : d∣n) :
    Φ (argument r s c m n) * normKl (s*c/d) (lhs rev (m/d))
      (rhs rev (m/d) (n*(twist hr ε).val/d)) / (Real.sqrt r : ℂ) =
      line rev r (cut s d) ε Φ (m/d) (n/d) (c/stride s d) := by
  have he : s*c = d*(cut s d*(c/stride s d)) := by
    rw [← stride_mul,Nat.mul_div_cancel' hdiv]
  have hqd : cut s d*(c/stride s d) ∣ s*c := ⟨d,he.trans (mul_comm _ _)⟩
  have hqn : 0 < cut s d*(c/stride s d) := Nat.pos_of_dvd_of_pos hqd hp
  have hr' := hr.coprime_dvd_right hqd
  have harg : argument r s c m n = argument r (cut s d) (c/stride s d) (m/d) (n/d) := by
    rw [← scaled_arg _ _ _ _ _ _ hd hm hn,Nat.mul_div_cancel' hdiv]
  have hdiv' : s*c/d = cut s d*(c/stride s d) := by rw [he,Nat.mul_div_cancel_left _ hd]
  let level_ne : NeZero (s*c) := ⟨hp.ne'⟩
  let shifted_ne : NeZero (cut s d*(c/stride s d)) := ⟨hqn.ne'⟩
  rw [line_eq hqn hr',harg,hdiv',quotient_mul hn,rtimes,norm_twist hr hr' hqd]

theorem line_step {r s m n : ℕ} (hm : 0 < m) (rev : Bool) (ε : ℤ) (he : |ε|=1)
    (Φ : ℝ → ℂ) (c : ℕ) :
    line rev r s ε Φ m n c =
      ∑ d ∈ (m.gcd n).divisors,
        if r.Coprime d ∧ stride s d ∣ c then
          coeff rev d * line (!rev) r (cut s d) ε Φ (m/d) (n/d) (c/stride s d)
        else 0 := by
  by_cases h : r.Coprime (s*c) ∧ s*c ≠ 0
  · obtain ⟨hr,hq⟩ := h
    have hp : 0 < s*c := Nat.pos_of_ne_zero hq
    have hh : (common (s*c) m n).divisors =
        (m.gcd n).divisors.filter (fun d => r.Coprime d ∧ stride s d ∣ c) := by
      ext d
      rw [mem_filter,Nat.mem_divisors,dvd_common]
      constructor
      · rintro ⟨⟨h1,h2,h3⟩,_⟩
        have hdp := Nat.pos_of_dvd_of_pos h1 hp
        exact ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_gcd h2 h3,(Nat.gcd_pos_of_pos_left _ hm).ne'⟩,
          hr.coprime_dvd_right h1,(stride_dvd hdp _).mpr h1⟩
      · rintro ⟨hd,_,hd'⟩
        have hdp := Nat.pos_of_mem_divisors hd
        have hdn := Nat.dvd_of_mem_divisors hd
        exact ⟨⟨(stride_dvd hdp _).mp hd',dvd_trans hdn (Nat.gcd_dvd_left _ _),
          dvd_trans hdn (Nat.gcd_dvd_right _ _)⟩,(common_pos hp m n).ne'⟩
    rw [line_eq hp hr,← rtimes,kl_step rev _ _ _ hp,common_coprime (twist_unit hr he),
      ← sum_filter,← hh,mul_sum,sum_div]
    refine sum_congr rfl fun d hd => ?_
    have hd' := Nat.pos_of_mem_divisors hd
    obtain ⟨hdq,hdm,hdn⟩ := dvd_common.mp (Nat.dvd_of_mem_divisors hd)
    rw [← line_cut hp hr hd' ((stride_dvd hd' _).mpr hdq) (!rev) ε Φ m n hdm hdn]
    ring
  · rw [line_zero h]
    symm
    refine sum_eq_zero fun d hd => ?_
    split
    · rename_i g
      have hn' : ¬ (r.Coprime (cut s d * (c/stride s d)) ∧ cut s d * (c/stride s d) ≠ 0) := by
        intro h'
        apply h
        have he' : s*c = d*(cut s d*(c/stride s d)) := by
          rw [← stride_mul,Nat.mul_div_cancel' g.2]
        rw [he']
        exact ⟨Nat.coprime_mul_iff_right.mpr ⟨g.1,h'.1⟩,mul_ne_zero
          (Nat.pos_of_mem_divisors hd).ne' h'.2⟩
      rw [line_zero hn',mul_zero]
    · rfl

end WeakChenS1.Geo
end

end

section

noncomputable section
namespace WeakChenS1.Geo
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open ArithmeticFunction Finset

theorem stride_sum (u : ℕ) (hu : 0 < u) (N : ℕ) (f : ℕ → ℂ)
    (hf : ∀ c, u*c ∉ range N → f c = 0) :
    (∑ c ∈ range N, if u∣c then f (c/u) else 0) = ∑' c, f c := by
  have h : ∀ c ∉ (range N).filter (fun j => u*j < N), f c = 0 := by
    intro c hc
    apply hf c
    intro h'
    have le : c ≤ u*c := Nat.le_mul_of_pos_left c hu
    exact hc <| mem_filter.mpr ⟨mem_range.mpr <| lt_of_le_of_lt le <| mem_range.mp h',
      mem_range.mp h'⟩
  rw [← sum_filter,tsum_eq_sum h]
  symm
  refine sum_bij (fun c _ => u*c) ?_ ?_ ?_ ?_
  · exact fun c hc => mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hc).2,dvd_mul_right _ _⟩
  · exact fun c _ c' _ hcc => Nat.eq_of_mul_eq_mul_left hu hcc
  · intro c hc
    obtain ⟨hc',⟨k,rfl⟩⟩ := mem_filter.mp hc
    have le : k ≤ u*k := Nat.le_mul_of_pos_left k hu
    exact ⟨k,mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt le (mem_range.mp hc')),
      mem_range.mp hc'⟩,rfl⟩
  · intro c hc
    rw [Nat.mul_div_cancel_left _ hu]

theorem vanish_line {r s c m n : ℕ} {δ : ℝ} {Φ : ℝ → ℂ} (hΦ : ∀ x<δ, Φ x = 0)
    (h : argument r s c m n < δ) (rev : Bool) (ε : ℤ) :
    line rev r s ε Φ m n c = 0 := by
  have he : argument r s c (lhs rev m) (rhs rev m n) = argument r s c m n := by
    rw [argument,argument,← Nat.cast_mul,lr,Nat.cast_mul]
  rw [line,geomTerm_split,he,hΦ _ h,zero_mul]

theorem geom_step {r s m n : ℕ} (hr : 0 < r) (hs : 0 < s) (hm : 0 < m) (rev : Bool)
    (ε : ℤ) (he : |ε|=1) {δ : ℝ} (hδ : 0 < δ) {Φ : ℝ → ℂ} (hΦ : ∀ x<δ, Φ x = 0) :
    geom r s ε Φ (lhs rev m) (rhs rev m n) =
      ∑ d ∈ (m.gcd n).divisors,
        if r.Coprime d then
          coeff rev d * geom r (cut s d) ε Φ (lhs (!rev) (m/d)) (rhs (!rev) (m/d) (n/d))
        else 0 := by
  obtain ⟨N,hN⟩ := available_moduli hr hs hδ m n
  have h : ∀ c ∉ range N, line rev r s ε Φ m n c = 0 :=
    fun c hc => vanish_line hΦ (hN c hc) rev ε
  change (∑' c, line rev r s ε Φ m n c) = _
  rw [tsum_eq_sum h]
  simp_rw [line_step hm rev ε he Φ]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  by_cases g : r.Coprime d
  · rw [ite_eq_left g]
    have hd' := Nat.pos_of_mem_divisors hd
    have hm' := dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.gcd_dvd_left _ _)
    have hn' := dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.gcd_dvd_right _ _)
    let f := fun c => coeff rev d * line (!rev) r (cut s d) ε Φ (m/d) (n/d) c
    have h' : ∀ c, stride s d*c ∉ range N → f c = 0 := by
      intro c hc
      have hv := hN _ hc
      rw [scaled_arg _ _ _ _ _ _ hd' hm' hn'] at hv
      unfold f
      rw [vanish_line hΦ hv,mul_zero]
    trans ∑ c ∈ range N, if stride s d ∣ c then f (c / stride s d) else 0
    · refine sum_congr rfl fun c _ => ?_
      by_cases hdc : stride s d ∣ c
      · rw [ite_eq_left ⟨g,hdc⟩,ite_eq_left hdc]
      · rw [ite_eq_right (fun h => hdc h.2),ite_eq_right hdc]
    exact (stride_sum _ (stride_pos s hd') N f h').trans (tsum_mul_left (a:=coeff rev d) (f:=line (!rev) r (cut s d) ε Φ (m/d) (n/d)))
  · simp [g]

/-- Factors removed from the right frequency in the second Selberg step. -/
def value (L d j : ℕ) (p : ℕ × ℕ) := (p.1/d)*(p.2/stride L d)/j
def factor (L d j : ℕ) := d*stride L d*j
def moduli (s d j : ℕ) := cut (cut s d) j
def sing (L d j : ℕ) := cut L d / j

def Good (r L d j : ℕ) (p : ℕ × ℕ) : Prop :=
  r.Coprime d ∧ r.Coprime j ∧ d∣p.1 ∧ stride L d∣p.2 ∧ j∣cut L d ∧ j∣(p.1/d)*(p.2/stride L d)
instance decidableGood (r L d j : ℕ) (p : ℕ × ℕ) : Decidable (Good r L d j p) := by
  unfold Good
  infer_instance

theorem divides_cut (L d : ℕ) : cut L d ∣ L := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
theorem cut_dvd {L d k : ℕ} (hd : 0 < d) (hk : stride L d∣k) :
    L*k/d = cut L d*(k/stride L d) := by
  obtain ⟨u,rfl⟩ := hk
  rw [stride_mul,Nat.mul_div_cancel_left _ hd,Nat.mul_div_cancel_left _ (stride_pos L hd)]

theorem value_spec {r L d j : ℕ} {p : ℕ × ℕ} (h : Good r L d j p) :
    factor L d j * value L d j p = p.1*p.2 := by
  obtain ⟨_,_,hd,hk,_,hj⟩ := h
  unfold factor value
  rw [mul_assoc _ j,Nat.mul_div_cancel' hj,mul_mul_mul_comm,
    Nat.mul_div_cancel' hd,Nat.mul_div_cancel' hk]

theorem shift_inner {r s L m k d : ℕ} (hr : 0 < r) (hs : 0 < s) (hL : 0 < L)
    (ε : ℤ) (he : |ε|=1) {δ : ℝ} (hδ : 0 < δ) {Φ : ℝ → ℂ} (hΦ : ∀ x<δ, Φ x = 0)
    (hd : 0 < d) :
    (if r.Coprime d ∧ d∣m ∧ d∣L*k then geom r (cut s d) ε Φ 1 (m/d*(L*k/d))
      else 0) =
      ∑ j ∈ L.divisors, if Good r L d j (m,k) then
        coeff true j * geom r (moduli s d j) ε Φ (sing L d j) (value L d j (m,k))
      else 0 := by
  by_cases g : r.Coprime d ∧ d∣m ∧ d∣L*k
  · have hk := (stride_dvd hd k).mpr g.2.2
    have hl := cut_pos hL d
    rw [ite_eq_left g,cut_dvd hd hk,
      show m/d*(cut L d*(k/stride L d)) = cut L d*(m/d*(k/stride L d)) by ring]
    have hg := geom_step (n:=m/d*(k/stride L d)) hr (cut_pos hs d) hl true ε he hδ hΦ
    simp only [lhs,rhs,Bool.not_true,Bool.false_eq_true,ite_true,ite_false] at hg
    rw [hg,←sum_filter,←sum_filter]
    apply sum_congr _ (fun j _ => rfl)
    ext j
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨⟨h₁,h₂⟩,_⟩,h₃⟩
      exact ⟨⟨dvd_trans h₁ (divides_cut _ _),hL.ne'⟩,g.1,h₃,g.2.1,hk,h₁,h₂⟩
    · rintro ⟨_,_,h₃,_,_,h₁,h₂⟩
      exact ⟨⟨⟨h₁,h₂⟩,(Nat.gcd_pos_of_pos_left _ hl).ne'⟩,h₃⟩
  · rw [ite_eq_right g]
    symm
    refine sum_eq_zero fun j _ => ite_eq_right fun h => ?_
    exact g ⟨h.1,h.2.2.1,(stride_dvd hd _).mp h.2.2.2.1⟩

theorem shift {r s L m k X : ℕ} (hr : 0 < r) (hs : 0 < s) (hL : 0 < L)
    (hm : 0 < m) (hmx : m≤X) (ε : ℤ) (he : |ε|=1)
    {δ : ℝ} (hδ : 0 < δ) {Φ : ℝ → ℂ} (hΦ : ∀ x<δ, Φ x = 0) :
    geom r s ε Φ m (L*k) =
      ∑ d ∈ Icc 1 X, ∑ j ∈ L.divisors, if Good r L d j (m,k) then
        coeff true j * geom r (moduli s d j) ε Φ (sing L d j) (value L d j (m,k))
      else 0 := by
  have hg := geom_step (n:=L*k) hr hs hm false ε he hδ hΦ
  simp only [lhs,rhs,coeff,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,one_mul] at hg
  rw [hg]
  trans ∑ d ∈ Icc 1 X, if r.Coprime d ∧ d∣m ∧ d∣L*k then
    geom r (cut s d) ε Φ 1 (m/d*(L*k/d)) else 0
  · rw [←sum_filter,←sum_filter]
    apply sum_congr _ (fun j _ => rfl)
    ext d
    simp only [mem_filter,mem_Icc,Nat.mem_divisors,Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,_⟩,h3⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h1 hm,(Nat.le_of_dvd hm h1).trans hmx⟩,h3,h1,h2⟩
    · exact fun h => ⟨⟨h.2.2,(Nat.gcd_pos_of_pos_left _ hm).ne'⟩,h.2.1⟩
  · exact sum_congr rfl fun d hd => shift_inner hr hs hL ε he hδ hΦ (mem_Icc.mp hd).1

end WeakChenS1.Geo
end

noncomputable section
namespace WeakChenS1.Geo

open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Finset

/-! Reindexing the two frequencies by the product. -/

abbrev Pairs := Finset (ℕ × ℕ)

def many (d : ℕ) (S : Finset ℕ) := S.filter fun m => d ∣ m

theorem freq_pos {S : Finset ℕ} {U : ℝ} (hs : freqBox S U) : 0 < U := by
  linarith [hs.1]

theorem freq_int_pos {S : Finset ℕ} {U : ℝ} {n : ℕ} (hs : freqBox S U) (hn : n ∈ S) :
    0 < n := by
  exact_mod_cast (freq_pos hs).trans (hs.2 n hn).1

theorem freq_le {S : Finset ℕ} {U : ℝ} {H n : ℕ} (hs : freqBox S U) (hu : U ≤ H)
    (hn : n ∈ S) : n≤2*H := by
  exact_mod_cast (hs.2 n hn).2.trans (mul_le_mul_of_nonneg_left hu (by norm_num))

theorem many_le {S : Finset ℕ} {U : ℝ} {d : ℕ} (hs : freqBox S U) (hd : 0 < d) :
    ((many d S).card:ℝ) ≤ 2*U/d := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hc : (many d S).card ≤ (Icc 1 ⌊2*U/d⌋₊).card := by
    apply card_le_card_of_injOn (fun i => i/d)
    · intro i hi
      obtain ⟨hi',hdv⟩ := mem_filter.mp hi
      have hp := freq_int_pos hs hi'
      apply mem_Icc.mpr
      refine ⟨Nat.div_pos (Nat.le_of_dvd hp hdv) hd,Nat.le_floor ?_⟩
      rw [le_div_iff₀ hd',← Nat.cast_mul,Nat.div_mul_cancel hdv]
      exact (hs.2 i hi').2
    · intro i hi j hj h
      have e := congrArg (fun k => k*d) h
      dsimp only at e
      rwa [Nat.div_mul_cancel (mem_filter.mp hi).2,Nat.div_mul_cancel (mem_filter.mp hj).2] at e
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have hU := freq_pos hs
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))

def folded (f : ℕ × ℕ → ℕ) (E : Pairs) (a : ℕ × ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ E with f p = n, a p

theorem folded_mul (f : ℕ × ℕ → ℕ) (E : Pairs) (a : ℕ × ℕ → ℂ) (g : ℕ → ℂ) :
    ∑ n ∈ E.image f, folded f E a n * g n =
      ∑ p ∈ E, a p * g (f p) := by
  rw [← sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem f) (fun p => a p * g (f p))]
  refine sum_congr rfl fun n _ => ?_
  rw [folded,sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

theorem folded_energy {f : ℕ × ℕ → ℕ} {E : Pairs} (a : ℕ × ℕ → ℂ) {Q : ℝ}
    (hq : ∀ n ∈ E.image f, ((E.filter (fun p => f p = n)).card:ℝ) ≤ Q) :
    coeffSq (E.image f) (folded f E a) ≤ Q * ∑ p ∈ E, ‖a p‖^2 := by
  rw [← sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem f) (fun p => ‖a p‖^2),mul_sum]
  refine sum_le_sum fun n hn => ?_
  let F := E.filter (fun p => f p = n)
  have hcs := sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) (fun p => ‖a p‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le F a) 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_right (hq n hn) (sum_nonneg fun _ _ => sq_nonneg _)))

theorem packet_energy {d u : ℕ} {E : Pairs} {S T : Finset ℕ}
    (he : E ⊆ many d S ×ˢ many u T) (a : ℕ × ℕ → ℂ) (b : ℕ → ℂ)
    (ha : ∀ p ∈ E, ‖a p‖ ≤ ‖b p.2‖) :
    (∑ p ∈ E, ‖a p‖^2) ≤ ((many d S).card:ℝ) * coeffSq (many u T) b := by
  calc
    _ ≤ ∑ p ∈ E, ‖b p.2‖^2 := sum_le_sum fun p hp =>
      pow_le_pow_left₀ (norm_nonneg _) (ha p hp) _
    _ ≤ ∑ p ∈ many d S ×ˢ many u T, ‖b p.2‖^2 :=
      sum_le_sum_of_subset_of_nonneg he fun _ _ _ => sq_nonneg _
    _ = _ := by simp only [sum_product,sum_const,nsmul_eq_mul,coeffSq]

theorem folded_card {f : ℕ × ℕ → ℕ} {E : Pairs} {H M : ℕ}
    (he : ∀ p ∈ E, M * f p = p.1*p.2 ∧ 0 < p.1 ∧ 0 < p.2 ∧ p.1≤2*H ∧ p.2≤2*H)
    {Q : ℝ} (hQ : ∀ t : ℕ, t≤4*H^2 → (t.divisors.card:ℝ) ≤ Q) :
    ∀ n ∈ E.image f, ((E.filter (fun p => f p = n)).card:ℝ) ≤ Q := by
  intro n hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  obtain ⟨hk,hp1,hp2,hl,hr⟩ := he p hp
  have hpos := Nat.mul_pos hp1 hp2
  have hmax : p.1*p.2 ≤ 4*H^2 :=
    (Nat.mul_le_mul hl hr).trans_eq (by ring)
  apply le_trans _ (hQ _ hmax)
  apply Nat.cast_le.mpr
  have spec : ∀ a ∈ E.filter (fun a => f a = f p), a.1*a.2 = p.1*p.2 := by
    intro a ha
    rw [← (he a (mem_filter.mp ha).1).1,(mem_filter.mp ha).2,hk]
  apply card_le_card_of_injOn Prod.fst
  · intro a ha
    exact Nat.mem_divisors.mpr ⟨⟨a.2,(spec a ha).symm⟩,hpos.ne'⟩
  · intro a ha b hb hab
    have eq := (spec a ha).trans (spec b hb).symm
    change a.1 = b.1 at hab
    rw [hab] at eq
    exact Prod.ext hab (Nat.eq_of_mul_eq_mul_left (he b (mem_filter.mp hb).1).2.1 eq)

def packetSet (r L d j : ℕ) (S T : Finset ℕ) : Pairs :=
  (S ×ˢ T).filter (Good r L d j)

theorem packet_mem {r L d j : ℕ} {S T : Finset ℕ} {p : ℕ × ℕ}
    (h : p ∈ packetSet r L d j S T) :
    p.1 ∈ S ∧ p.2 ∈ T ∧ Good r L d j p :=
  ⟨(mem_product.mp (mem_filter.mp h).1).1,(mem_product.mp (mem_filter.mp h).1).2,
    (mem_filter.mp h).2⟩

theorem packet_sub (r L d j : ℕ) (S T : Finset ℕ) :
    packetSet r L d j S T ⊆ many d S ×ˢ many (stride L d) T := by
  intro p hp
  obtain ⟨hm,hk,g⟩ := packet_mem hp
  exact mem_product.mpr ⟨mem_filter.mpr ⟨hm,g.2.2.1⟩,mem_filter.mpr ⟨hk,g.2.2.2.1⟩⟩

theorem packet_both {r L d j H : ℕ} {E : Pairs} {S T : Finset ℕ} {U V B Q : ℝ}
    (hs : freqBox S U) (ht : freqBox T V) (hu : U≤H) (hv : V≤H)
    (hd : 0 < d) (he : E ⊆ packetSet r L d j S T) (a : ℕ × ℕ → ℂ) (b : ℕ → ℂ)
    (ha : ∀ p ∈ E, ‖a p‖ ≤ ‖b p.2‖) (hb : ∀ k ∈ T, ‖b k‖ ≤ B)
    (h0 : 0≤Q) (hQ : ∀ t : ℕ, t≤4*H^2 → (t.divisors.card:ℝ) ≤ Q) :
    let Z := coeffSq (E.image (value L d j)) (folded (value L d j) E a)
    Z ≤ Q * ((2*U/d) * (2*V/stride L d*B^2)) ∧
    Z ≤ Q * ((2*U/d) * coeffSq T b) := by
  have hmem := fun p (hp : p ∈ E) => packet_mem (he hp)
  have hdata : ∀ p ∈ E, factor L d j * value L d j p = p.1*p.2 ∧
      0 < p.1 ∧ 0 < p.2 ∧ p.1≤2*H ∧ p.2≤2*H := by
    intro p hp
    obtain ⟨hm,hk,hg⟩ := hmem p hp
    exact ⟨value_spec hg,freq_int_pos hs hm,freq_int_pos ht hk,
      freq_le hs hu hm,freq_le ht hv hk⟩
  have hp := folded_energy a (folded_card hdata hQ)
  have hle := hp.trans (mul_le_mul_of_nonneg_left
    (packet_energy (he.trans (packet_sub _ _ _ _ _ _)) a b ha) h0)
  have hm := many_le hs hd
  have hn := many_le ht (stride_pos L hd)
  have hU := freq_pos hs
  have hs' : coeffSq (many (stride L d) T) b ≤ 2*V/stride L d*B^2 := by
    calc
      _ ≤ ∑ _ ∈ many (stride L d) T, B^2 := sum_le_sum fun k hk =>
        pow_le_pow_left₀ (norm_nonneg _) (hb k (mem_filter.mp hk).1) _
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)
  have ht' : coeffSq (many (stride L d) T) b ≤ coeffSq T b :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  exact ⟨hle.trans (mul_le_mul_of_nonneg_left (mul_le_mul hm hs'
      (coeffSq_nonneg _ _) (by positivity)) h0),
    hle.trans (mul_le_mul_of_nonneg_left (mul_le_mul hm ht'
      (coeffSq_nonneg _ _) (by positivity)) h0)⟩

def band (U V : ℝ) (L d j : ℕ) : ℝ := U*V / (factor L d j:ℝ)
theorem factor_pos (L : ℕ) {d j : ℕ} (hd : 0 < d) (hj : 0 < j) :
    0 < factor L d j := Nat.mul_pos (Nat.mul_pos hd (stride_pos L hd)) hj

theorem packet_value {r L d j : ℕ} {S T : Finset ℕ} {U V : ℝ}
    (hs : freqBox S U) (ht : freqBox T V) (hd : 0 < d) (hj : 0 < j)
    {p : ℕ × ℕ} (hp : p ∈ packetSet r L d j S T) :
    band U V L d j < value L d j p ∧ (value L d j p:ℝ) ≤ 4*band U V L d j := by
  obtain ⟨hm,hk,hg⟩ := packet_mem hp
  have hU := freq_pos hs
  have hV := freq_pos ht
  have hM : 0 < (factor L d j:ℝ) := by exact_mod_cast factor_pos L hd hj
  have hval : (value L d j p:ℝ) * factor L d j = (p.1:ℝ) * p.2 := by
    exact_mod_cast (mul_comm _ _).trans (value_spec hg)
  obtain ⟨hm1,hm2⟩ := hs.2 _ hm
  obtain ⟨hk1,hk2⟩ := ht.2 _ hk
  rw [band,div_lt_iff₀ hM,← mul_div_assoc,le_div_iff₀ hM,hval]
  exact ⟨(mul_lt_mul_of_pos_right hm1 hV).trans (mul_lt_mul_of_pos_left hk1 (hU.trans hm1)),
    (mul_le_mul hm2 hk2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)⟩

theorem dyadic_image {E : Pairs} {f : ℕ × ℕ → ℕ} {J : ℝ} (hj : 0 < J)
    (he : ∀ p ∈ E, J < f p ∧ (f p:ℝ) ≤ 2*J) :
    freqBox (E.image f) (max (1/2) J) := by
  refine ⟨le_max_left _ _,?_⟩
  intro n hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  obtain ⟨h1,h2⟩ := he p hp
  have hp' : 0 < f p := by exact_mod_cast hj.trans h1
  have h3 : (1:ℝ) ≤ f p := by exact_mod_cast (show 1 ≤ f p from hp')
  exact ⟨max_lt (by linarith) h1,h2.trans (mul_le_mul_of_nonneg_left
    (le_max_right _ _) (by norm_num))⟩

end WeakChenS1.Geo
end

noncomputable section
namespace WeakChenS1.Geo
open Finset

/-- Loss from simultaneous common divisors of the left and right frequencies. -/
def loss (L σ d : ℕ) : ℝ := ((L*σ).gcd d:ℝ) / d

theorem sing_dvd {L d j : ℕ} (hj : j∣cut L d) : sing L d j ∣ L :=
  (Nat.div_dvd_of_dvd hj).trans (divides_cut _ _)

theorem sing_pos {L d j : ℕ} (hL : 0 < L) (hj : 0 < j) (hj' : j∣cut L d) :
    0 < sing L d j := Nat.div_pos (Nat.le_of_dvd (cut_pos hL _) hj') hj

theorem moduli_dvd (s d j : ℕ) : moduli s d j ∣ s :=
  (divides_cut _ _).trans (divides_cut _ _)

theorem moduli_pos {s : ℕ} (hs : 0 < s) (d j : ℕ) :
    0 < moduli s d j := cut_pos (cut_pos hs _) _

theorem dvd_stride (s d : ℕ) : s ∣ d * cut s d := by
  rw [← mul_one (cut s d),← stride_mul]
  exact dvd_mul_right _ _

theorem rejoin {L r σ z d j : ℕ} (h : L.Coprime (r*σ)) (hj : j∣L)
    (hd : 0 < d) (hr : 0 < r) (hs : 0 < z*σ) :
    r*σ ≤ (L*σ).gcd d * (r*moduli (z*σ) d j) := by
  let R := moduli (z*σ) d j
  have hd1 : σ ∣ d*(j*R) :=
    (dvd_mul_left σ z).trans ((dvd_stride _ _).trans
      (mul_dvd_mul_left _ (dvd_stride _ _)))
  have hd2 : σ ∣ d*R := by
    apply (Nat.coprime_mul_iff_right.mp h).2.symm.coprime_dvd_right hj |>.dvd_of_dvd_mul_left
    rw [mul_left_comm]
    exact hd1
  have hd3 : σ ∣ (L*σ).gcd d * R := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hd2
  have hd4 : r*σ ∣ (L*σ).gcd d * (r*R) := by
    rw [mul_left_comm]
    exact mul_dvd_mul_left _ hd3
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hd)
    (Nat.mul_pos hr (moduli_pos hs _ _))) hd4

theorem level_gcd {L r σ z d j : ℕ} (h : L.Coprime (r*σ)) (hj : j∣cut L d) :
    (sing L d j).gcd (r*moduli (z*σ) d j) ∣ z := by
  have hg : (sing L d j).gcd (r*moduli (z*σ) d j) ∣ (r*σ)*z := by
    rw [mul_assoc,mul_comm σ z]
    exact (Nat.gcd_dvd_right _ _).trans (mul_dvd_mul_left _ (moduli_dvd _ _ _))
  exact (h.coprime_dvd_left ((Nat.gcd_dvd_left _ _).trans (sing_dvd hj))).dvd_of_dvd_mul_left hg

theorem stride_scale (L σ : ℕ) {d : ℕ} (hd : 0 < d) : d ≤ (L*σ).gcd d * stride L d := by
  have h : L.gcd d ≤ (L*σ).gcd d := by
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hd) (Nat.dvd_gcd
      ((Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _)) (Nat.gcd_dvd_right _ _))
  exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right L d)).symm.le.trans
    (Nat.mul_le_mul_right _ h)

theorem scale_bound {P R d u g U V B Q F Z J : ℝ}
    (hP : 0 < P) (hR : 1 ≤ R) (hd : 0 < d) (hu : 1 ≤ u) (hg : 0 ≤ g)
    (hU : 0 < U) (hV : 0 < V) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hF : 0 ≤ F) (hZ : 0 ≤ Z) (hJ : 0 ≤ J)
    (hp : P ≤ g * R) (hf : d ≤ g * u)
    (hb : J ≤ 1+2*(U*V)/(d*u))
    (h1 : Z ≤ Q * (2*U/d * (2*V/u * B^2))) (h2 : Z ≤ Q * (2*U/d * F)) :
    Real.sqrt (1+J/R) * Real.sqrt Z / Real.sqrt R ≤
      4 * Real.sqrt Q * (g/d) * Real.sqrt (U*V) / P *
        (Real.sqrt P * B + Real.sqrt U * Real.sqrt F) := by
  have hr : 0 < R := by linarith
  have hu' : 0 < u := by linarith
  have hp' : d*P ≤ g^2*u*R := (mul_le_mul hf hp hP.le (by positivity)).trans_eq (by ring)
  have h₁ : 2*Z/R ≤ 8*Q*(g/d)^2*(U*V)/P*B^2 := by
    calc
      _ ≤ 2*(Q * (2*U/d * (2*V/u * B^2)))/R := by gcongr
      _ = (8*Q*U*V*B^2/(d^2*u*R*P))*(d*P) := by field_simp; ring
      _ ≤ (8*Q*U*V*B^2/(d^2*u*R*P))*(g^2*u*R) :=
        mul_le_mul_of_nonneg_left hp' (by positivity)
      _ = _ := by field_simp
  have h₂ : 2*(U*V)/(d*u)/R*Z/R ≤ 4*Q*(g/d)^2*(U*V)/P^2*(U*F) := by
    have hx : P^2 ≤ g^2*R^2*u := by
      exact (pow_le_pow_left₀ hP.le hp 2).trans (by
        rw [mul_pow]
        exact le_mul_of_one_le_right (by positivity) hu)
    calc
      _ ≤ 2*(U*V)/(d*u)/R*(Q*(2*U/d*F))/R := by gcongr
      _ = (4*Q*(U*V)*(U*F)/(d^2*u*R^2*P^2))*P^2 := by field_simp; ring
      _ ≤ (4*Q*(U*V)*(U*F)/(d^2*u*R^2*P^2))*(g^2*R^2*u) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := by field_simp
  have hb' : 1+J/R ≤ 2+2*(U*V)/(d*u)/R := by
    have hl := div_le_div_of_nonneg_right hb hr.le
    rw [add_div] at hl
    linarith [div_le_one_of_le₀ hR hr.le]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow,mul_pow,Real.sq_sqrt (show 0 ≤ 1+J/R by positivity),Real.sq_sqrt hZ,Real.sq_sqrt hr.le]
  let T := 4 * Real.sqrt Q * (g/d) * Real.sqrt (U*V) / P
  have hT : T^2 = 16 * Q * (g/d)^2 * (U*V) / P^2 := by
    unfold T
    rw [div_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hQ,Real.sq_sqrt (show 0 ≤ U*V by positivity)]
    ring
  have hm : P*B^2 + U*F ≤ (Real.sqrt P * B + Real.sqrt U * Real.sqrt F)^2 := by
    rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt hP.le,Real.sq_sqrt hU.le,Real.sq_sqrt hF]
    linarith [show 0 ≤ 2*(Real.sqrt P * B)*(Real.sqrt U * Real.sqrt F) by positivity]
  calc
    _ ≤ (2+2*(U*V)/(d*u)/R)*Z/R := by gcongr
    _ ≤ 8*Q*(g/d)^2*(U*V)/P*B^2 + 4*Q*(g/d)^2*(U*V)/P^2*(U*F) := by
      rw [add_mul,add_div]
      exact add_le_add h₁ h₂
    _ ≤ 16*Q*(g/d)^2*(U*V)/P*B^2 + 16*Q*(g/d)^2*(U*V)/P^2*(U*F) := by
      gcongr <;> norm_num
    _ = T^2 * (P*B^2 + U*F) := by rw [hT]; field_simp
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hm (sq_nonneg T)

theorem loss_sum {L σ : ℕ} (h : 0 < L*σ) (X : ℕ) :
    ∑ d ∈ Icc 1 X, loss L σ d ≤ (((L*σ).divisors.card:ℝ) * (1 + Real.log X)) := by
  let v := L*σ
  have hmem : ∀ d ∈ Icc 1 X, v.gcd d ∈ v.divisors :=
    fun d _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,h.ne'⟩
  rw [← sum_fiberwise_of_maps_to hmem (loss L σ)]
  calc
    _ ≤ ∑ _ ∈ v.divisors, (1 + Real.log X) := by
      refine sum_le_sum fun g hg => ?_
      have hg' := Nat.pos_of_mem_divisors hg
      have hdiv : ∀ d ∈ (Icc 1 X).filter (fun d => v.gcd d = g), g ∣ d := by
        intro d hd
        rw [← (mem_filter.mp hd).2]
        exact Nat.gcd_dvd_right _ _
      have harm : ∑ k ∈ Icc 1 X, (k:ℝ)⁻¹ ≤ 1 + Real.log X := by
        simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
          harmonic_le_one_add_log X
      apply le_trans _ harm
      apply sum_le_sum_of_injOn (fun d => d/g)
      · intro d hd e he hde
        have hx := congrArg (fun k => k*g) hde
        dsimp only at hx
        rwa [Nat.div_mul_cancel (hdiv _ hd),Nat.div_mul_cancel (hdiv _ he)] at hx
      · intro k hk
        obtain ⟨d,hd,rfl⟩ := mem_image.mp hk
        obtain ⟨hd',hdx⟩ := mem_Icc.mp (mem_filter.mp hd).1
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd' (hdiv d hd)) hg',
          (Nat.div_le_self _ _).trans hdx⟩
      · intro d hd
        have hgd := hdiv d hd
        change ((v.gcd d:ℕ):ℝ) / d ≤ ((d/g:ℕ):ℝ)⁻¹
        rw [(mem_filter.mp hd).2,Nat.cast_div hgd (by positivity),inv_div]
      · exact fun _ _ _ => by positivity
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end WeakChenS1.Geo
end

end
