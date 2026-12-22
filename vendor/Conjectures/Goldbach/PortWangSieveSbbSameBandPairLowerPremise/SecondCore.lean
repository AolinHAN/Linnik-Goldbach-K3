import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part003

/- SecondPhase -/
section

/-! Inverse additive phases, including the trivial modulus. -/

noncomputable section
namespace BB.Second

def phase (q : ℕ) (n d : ℤ) : ℂ :=
  if h : q ≠ 0 then
    letI : NeZero q := ⟨h⟩
    ZMod.stdAddChar ((n : ZMod q) * (d : ZMod q)⁻¹)
  else 1

theorem phase_eq (q : ℕ) [NeZero q] (n d : ℤ) :
    phase q n d = ZMod.stdAddChar ((n : ZMod q) * (d : ZMod q)⁻¹) := by
  simp [phase, NeZero.ne q]

end BB.Second
end

end

/- SecondDefs -/
section

/-! Finite residue sums after the two frequency completions. -/

open Finset Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace BB.Second

/-- The nonzero signed interval. -/
def nz (M : ℕ) : Finset ℤ := (Icc (-(M:ℤ)) M).erase 0

def cell (γ a b c : ℕ) (n m Y Z : ℤ) : ℂ :=
  if h : c ≠ 0 then
    letI : NeZero c := ⟨h⟩
    ∑ x : (ZMod c)ˣ, if ((γ*b:ℕ):ZMod c)*Y*(x:ZMod c)=(n:ZMod c) ∧
                         ((γ*a:ℕ):ZMod c)*Z*(x:ZMod c)=(n:ZMod c)
      then ZMod.stdAddChar ((m:ZMod c)*(x:ZMod c)) else 0
  else 0

def before (γ a b C L : ℕ) (n m : ℤ) (W : ℕ → ℤ → ℤ → ℂ) : ℂ :=
  ∑ c ∈ Icc 1 C, if Nat.Coprime c (γ*a*b) then
    ∑ Y ∈ Icc (-(L:ℤ)) L, ∑ Z ∈ Icc (-(L:ℤ)) L, W c Y Z * cell γ a b c n m Y Z
  else 0

/-- A sum in the last modulus, ready for completion. -/
def line (r s b e C : ℕ) (j y k : ℤ) (W : ℕ → ℂ) : ℂ :=
  ∑ c ∈ Icc 1 C,
    if Nat.Coprime c (s*y.natAbs) ∧ (r:ℤ) ∣ (b:ℤ)*y - j*e*c then
      W c * phase (s*y.natAbs) (-Int.sign y*k) c
    else 0

def moved (W : ℕ → ℤ → ℤ → ℂ) (r s b e u J : ℕ) (j y k : ℤ) (c : ℕ) : ℂ :=
  W (e*u*c) ((u:ℤ)*J*y) ((u:ℤ)*(((b:ℤ)*y-j*e*c)/r)) *
    crossCuspExp ((k:ℝ)/(c*s*y))

def after (γ a b C L e u : ℕ) (k : ℤ) (W : ℕ → ℤ → ℤ → ℂ) : ℂ :=
  ∑ J ∈ a.divisors, ∑ j ∈ Icc (-(↑((a+b)*L:ℕ):ℤ)) ↑((a+b)*L:ℕ),
    ∑ y ∈ Icc (-(L:ℤ)) L,
      let r := a / J
      let s := γ*b*J
      if y ≠ 0 ∧ Nat.Coprime r j.natAbs ∧ Nat.Coprime r (s*y.natAbs) then
        line r s b e C j y k (moved W r s b e u J j y k)
      else 0

def wPart (e u A : ℕ) : ℕ := (e*u).gcd A
def vPart (e u A : ℕ) : ℕ := e*u / wPart e u A

end BB.Second
end

end

/- SecondCore -/
section

/-! Elementary changes of divisibility and finite frequency ranges. -/

open Finset Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace BB.Second

variable {a b γ c e u A F M C L : ℕ} {σ m : ℤ}

theorem cell_eq [NeZero c] (n m Y Z : ℤ) :
    cell γ a b c n m Y Z =
      ∑ x : (ZMod c)ˣ, if ((γ*b:ℕ):ZMod c)*Y*(x:ZMod c)=(n:ZMod c) ∧
                         ((γ*a:ℕ):ZMod c)*Z*(x:ZMod c)=(n:ZMod c)
          then ZMod.stdAddChar ((m:ZMod c)*(x:ZMod c)) else 0 := by
  simp [cell, NeZero.ne c]

lemma cell_fiber [NeZero c] (hc : c.Coprime (γ*a*b)) (n m Y Z : ℤ) :
    cell γ a b c n m Y Z =
      if (c:ℤ) ∣ (b:ℤ)*Y-(a:ℤ)*Z then
        ∑ x : (ZMod c)ˣ, if ((γ*b:ℕ):ZMod c)*Y*(x:ZMod c)=(n:ZMod c)
          then ZMod.stdAddChar ((m:ZMod c)*(x:ZMod c)) else 0
      else 0 := by
  have hg : IsUnit (γ : ZMod c) := (ZMod.isUnit_iff_coprime γ c).2
    (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp hc.symm).1).1
  rw [cell_eq, ← sum_const_zero (s := (univ : Finset (ZMod c)ˣ)), ← sum_ite_irrel]
  refine sum_congr rfl fun x _ => ?_
  have hh : ((c:ℤ) ∣ (b:ℤ)*Y-(a:ℤ)*Z) ↔
      ((γ*b:ℕ):ZMod c)*Y*(x:ZMod c)=((γ*a:ℕ):ZMod c)*Z*(x:ZMod c) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, x.isUnit.mul_left_inj]
    push_cast
    rw [mul_assoc, mul_assoc, hg.mul_right_inj, eq_comm]
  simp only [hh, sum_const_zero]
  split_ifs <;> first | rfl | grind

lemma mem_nz : m ∈ nz M ↔ m ≠ 0 ∧ m.natAbs ≤ M := by
  rw [nz, mem_erase, mem_Icc]
  omega

lemma wPart_pos (he : 0 < e) (hu : 0 < u) (A : ℕ) : 0 < wPart e u A :=
  Nat.gcd_pos_of_pos_left A (Nat.mul_pos he hu)

lemma wPart_mul (e u A : ℕ) : wPart e u A * vPart e u A = e*u :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

lemma vPart_pos (he : 0 < e) (hu : 0 < u) (A : ℕ) : 0 < vPart e u A :=
  Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos he hu) (Nat.gcd_dvd_left _ _))
    (wPart_pos he hu A)

lemma vPart_dvd (he : 0 < e) (hu : 0 < u) (hσ : |σ| = 1) (f : ℕ) :
    ((↑(e*u:ℕ):ℤ) ∣ σ*A*f) ↔ vPart e u A ∣ f := by
  have hσ' : σ.natAbs = 1 := by exact_mod_cast ((Int.natCast_natAbs σ).trans hσ)
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_mul, hσ', one_mul]
  simp only [Int.natAbs_natCast]
  have hw := wPart_pos he hu A
  have hc : Nat.Coprime (vPart e u A) (A / wPart e u A) :=
    Nat.coprime_div_gcd_div_gcd hw
  have h := Nat.mul_dvd_mul_iff_left (b := vPart e u A) (c := (A / wPart e u A)*f) hw
  have hx : wPart e u A * (A / wPart e u A) = A :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  rw [wPart_mul, ← mul_assoc, hx] at h
  rw [h]
  exact ⟨hc.dvd_of_dvd_mul_left, fun hd => dvd_mul_of_dvd_right hd _⟩

lemma vPart_cast (he : 0 < e) (hu : 0 < u) (σ : ℤ) (A f : ℕ) :
    σ*A*↑(vPart e u A*f:ℕ) / ↑(e*u:ℕ) = σ * (↑(A / wPart e u A:ℕ):ℤ) * f := by
  have hx : wPart e u A * (A / wPart e u A) = A :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hy : σ*A*↑(vPart e u A*f:ℕ) =
      (σ * (↑(A / wPart e u A:ℕ):ℤ) * f) * ↑(e*u:ℕ) := by
    conv => lhs; arg 1; arg 2; rw [← hx]
    rw [← wPart_mul e u A]
    simp only [Nat.cast_mul]
    ring
  rw [hy, Int.mul_ediv_cancel _ (by positivity)]

lemma multiples_sum {R q : ℕ} (hq : 0 < q) (G : ℕ → ℂ) :
    (∑ i ∈ Icc 1 R, if q ∣ i then G i else 0) =
      ∑ j ∈ Icc 1 (R / q), G (q*j) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun j _ => q*j)
  · intro j hj
    obtain ⟨hl, hr⟩ := mem_Icc.mp hj
    rw [Nat.le_div_iff_mul_le hq, Nat.mul_comm] at hr
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hq hl, hr⟩,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq h
  · intro i hi
    obtain ⟨hi,j,rfl⟩ := mem_filter.mp hi
    obtain ⟨hl, hr⟩ := mem_Icc.mp hi
    refine ⟨j,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hl,?_⟩,rfl⟩
    rw [Nat.le_div_iff_mul_le hq, Nat.mul_comm]
    exact hr
  · exact fun _ _ => rfl

lemma signed_sum (hu : 0 < u) (G : ℤ → ℂ) :
    (∑ m ∈ nz M, if (u:ℤ) ∣ m then G m else 0) =
      ∑ j ∈ nz (M / u), G ((u:ℤ)*j) := by
  have hpos : (u:ℤ) ≠ 0 := by positivity
  rw [← sum_filter]
  symm
  apply sum_bij (fun j _ => (u:ℤ)*j)
  · intro j hj
    obtain ⟨hl, hr⟩ := mem_nz.mp hj
    rw [Nat.le_div_iff_mul_le hu, Nat.mul_comm] at hr
    refine mem_filter.mpr ⟨mem_nz.mpr ⟨mul_ne_zero hpos hl,?_⟩,dvd_mul_right _ _⟩
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using hr
  · exact fun _ _ _ _ h => mul_left_cancel₀ hpos h
  · intro i hi
    obtain ⟨hi,j,rfl⟩ := mem_filter.mp hi
    obtain ⟨hl, hr⟩ := mem_nz.mp hi
    refine ⟨j,mem_nz.mpr ⟨right_ne_zero_of_mul hl,?_⟩,rfl⟩
    rw [Nat.le_div_iff_mul_le hu, Nat.mul_comm]
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hr
  · exact fun _ _ => rfl

lemma line_cast {r : ℕ} (hr : 0 < r) (z : ℤ) (hz : (r:ℤ) ∣ z) :
    ((z / (r:ℤ):ℤ):ℝ) = (z:ℝ) / r := by
  rw [eq_div_iff (by positivity : (r:ℝ) ≠ 0)]
  exact_mod_cast Int.ediv_mul_cancel hz

lemma rect_divisors {n : ℤ} (hn : n ≠ 0) (hm : m ≠ 0) (hc : 0 < c) (hcC : c ≤ C)
    (G : ℕ → ℕ → ℂ) :
    (∑ e ∈ n.natAbs.divisors, ∑ u ∈ m.natAbs.divisors,
      if e*u ∣ c ∧ (↑(e*u:ℕ):ℤ) ∣ n then G e u else 0) =
    ∑ e ∈ Icc 1 C, ∑ u ∈ Icc 1 C,
      if e*u ∣ c ∧ (↑(e*u:ℕ):ℤ) ∣ n ∧ (u:ℤ) ∣ m then G e u else 0 := by
  rw [← sum_product', ← sum_product', ← sum_filter, ← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext ⟨i,j⟩
  simp only [mem_filter, mem_product, mem_Icc, Nat.mem_divisors, Int.natCast_dvd]
  constructor
  · rintro ⟨⟨⟨hi,_⟩,hj⟩,hd,hn'⟩
    have hip := Nat.pos_of_dvd_of_pos hi (Int.natAbs_pos.mpr hn)
    have hjp := Nat.pos_of_dvd_of_pos hj.1 (Int.natAbs_pos.mpr hm)
    have hle := (Nat.le_of_dvd hc hd).trans hcC
    exact ⟨⟨⟨hip,(Nat.le_mul_of_pos_right i hjp).trans hle⟩,
      ⟨hjp,(Nat.le_mul_of_pos_left j hip).trans hle⟩⟩,hd,hn',hj.1⟩
  · rintro ⟨_,hd,hn',hm'⟩
    exact ⟨⟨⟨dvd_trans (dvd_mul_right _ _) hn',Int.natAbs_ne_zero.mpr hn⟩,
      ⟨hm',Int.natAbs_ne_zero.mpr hm⟩⟩,hd,hn'⟩

end BB.Second
end

end
