import Mathlib
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondCore
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.UnitFiber
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.DualKernel
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.DualAmplitude

/- DualReindex -/
section

/-! Reindex the two completed variables by a divisor, a progression index,
and an unrestricted signed coordinate. The divisor is recovered from the
first coordinate alone. This also handles the zero progression index. -/

namespace BB.Second

open Finset

private def pairOK (a b e u c : ℕ) (Y Z : ℤ) : Prop :=
  (↑(e*u*c:ℕ):ℤ) ∣ (b:ℤ)*Y - (a:ℤ)*Z ∧ (u:ℤ) ∣ Y ∧
    Nat.Coprime (Y / u).natAbs c

private def tripleOK (a b γ e c J : ℕ) (j y : ℤ) : Prop :=
  let r := a / J
  let s := γ*b*J
  y ≠ 0 ∧ Nat.Coprime r j.natAbs ∧ Nat.Coprime r (s*y.natAbs) ∧
    Nat.Coprime c (s*y.natAbs) ∧ (r:ℤ) ∣ (b:ℤ)*y - j*e*c

private def project (a b e u c : ℕ) (p : ℕ × ℤ × ℤ) : ℤ × ℤ :=
  let (J,j,y) := p
  ((u:ℤ)*J*y, (u:ℤ)*(((b:ℤ)*y-j*e*c)/(↑(a/J):ℤ)))

private theorem coprime_index {r b e c : ℕ} {j y : ℤ}
    (hb : Nat.Coprime r b) (hy : Nat.Coprime r y.natAbs)
    (hd : (r:ℤ) ∣ (b:ℤ)*y - j*e*c) : Nat.Coprime r j.natAbs := by
  apply Nat.coprime_of_dvd'
  intro k _ hkr hkj
  have h₁ := (Int.natCast_dvd_natCast.mpr hkr).trans hd
  have h₂ : (k:ℤ) ∣ j*e*c :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hkj) _) _
  have hk : k ∣ b*y.natAbs := by
    have h₃ : (k:ℤ) ∣ (b:ℤ)*y := by simpa using dvd_add h₁ h₂
    simpa [Int.natAbs_mul] using Int.natCast_dvd.mp h₃
  exact (hb.mul_right hy).gcd_eq_one ▸ Nat.dvd_gcd hkr hk

private theorem recover {a b γ e u c J : ℕ} {j y : ℤ}
    (hu : 0 < u) (hau : Nat.Coprime a u)
    (hJ : J ∣ a) (h : tripleOK a b γ e c J j y) :
    let p := project a b e u c (J,j,y)
    pairOK a b e u c p.1 p.2 ∧ Nat.gcd a p.1.natAbs = J ∧
      (b:ℤ)*p.1 - (a:ℤ)*p.2 = (↑(e*u*c:ℕ):ℤ) * ((J:ℤ)*j) := by
  obtain ⟨_, _, hry, hcy, hd⟩ := h
  set r := a/J
  have hr : r ∣ a := Nat.div_dvd_of_dvd hJ
  have hd' : (J:ℤ)*r = a := by exact_mod_cast Nat.mul_div_cancel' hJ
  have hu' : (u:ℤ) ≠ 0 := by positivity
  have hf : (b:ℤ)*((u:ℤ)*J*y) - (a:ℤ)*((u:ℤ)*(((b:ℤ)*y-j*e*c)/r)) =
      (↑(e*u*c:ℕ):ℤ) * ((J:ℤ)*j) := by
    rw [← hd']
    push_cast
    linear_combination -(u:ℤ)*J * Int.mul_ediv_cancel' hd
  refine ⟨⟨⟨(J:ℤ)*j, hf⟩, ⟨(J:ℤ)*y, mul_assoc _ _ _⟩, ?_⟩, ?_, hf⟩
  · change Nat.Coprime (((u:ℤ)*J*y)/u).natAbs c
    rw [mul_assoc, Int.mul_ediv_cancel_left _ hu', Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.Coprime.symm (Nat.Coprime.of_dvd_right
      (mul_dvd_mul (dvd_mul_left J (γ*b)) (dvd_refl _)) hcy)
  · change Nat.gcd a ((u:ℤ)*J*y).natAbs = J
    have hyr : r.Coprime y.natAbs := Nat.Coprime.of_dvd_right (dvd_mul_left _ _) hry
    have hru := Nat.Coprime.of_dvd_left hr hau
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
      Nat.mul_comm u J, Nat.mul_assoc, ← Nat.mul_div_cancel' hJ, Nat.gcd_mul_left,
      (hru.mul_right hyr).gcd_eq_one, Nat.mul_one]

private theorem project_inj {a b γ e u c : ℕ}
    (he : 0 < e) (hu : 0 < u) (hc : 0 < c) (hau : Nat.Coprime a u)
    {J J' : ℕ} {j y j' y' : ℤ} (hJ : J ∈ a.divisors) (hJ' : J' ∈ a.divisors)
    (h : tripleOK a b γ e c J j y) (h' : tripleOK a b γ e c J' j' y')
    (hp : project a b e u c (J,j,y) = project a b e u c (J',j',y')) :
    (J,j,y) = (J',j',y') := by
  have h₁ := recover hu hau (Nat.mem_divisors.mp hJ).1 h
  have h₂ := recover hu hau (Nat.mem_divisors.mp hJ').1 h'
  dsimp only at h₁ h₂
  rw [hp] at h₁
  have hjj := h₂.2.1.symm.trans h₁.2.1
  subst J'
  have hpJ : 0 < J := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hJ).1
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hJ).2)
  have heq : j = j' := mul_left_cancel₀ (show (J:ℤ) ≠ 0 by positivity)
    (mul_left_cancel₀ (show (↑(e*u*c:ℕ):ℤ) ≠ 0 by positivity) (h₁.2.2.symm.trans h₂.2.2))
  have hey : y = y' := mul_left_cancel₀ (show (u:ℤ)*J ≠ 0 by positivity) (Prod.mk.inj hp).1
  rw [heq, hey]

private theorem project_surj {a b γ e u c L : ℕ} {Y Z : ℤ}
    (ha : 0 < a) (he : 0 < e) (hu : 0 < u) (hc : 0 < c)
    (hab : Nat.Coprime a b) (hag : Nat.Coprime a γ)
    (hau : Nat.Coprime a u) (hac : Nat.Coprime a c) (hae : Nat.Coprime a e)
    (hsq : Squarefree a) (hcg : Nat.Coprime c (γ*b))
    (hY : Y ≠ 0) (hYL : Y.natAbs ≤ L) (hZL : Z.natAbs ≤ L)
    (h : pairOK a b e u c Y Z) :
    ∃ J j y, J ∈ a.divisors ∧ tripleOK a b γ e c J j y ∧
      j.natAbs ≤ (a+b)*L ∧ y.natAbs ≤ L ∧ project a b e u c (J,j,y) = (Y,Z) := by
  obtain ⟨⟨k, hk⟩, huv, hyc⟩ := h
  let J := a.gcd Y.natAbs
  let r := a/J
  have hJa : J ∣ a := Nat.gcd_dvd_left _ _
  have hJY : J ∣ Y.natAbs := Nat.gcd_dvd_right _ _
  have hJ : 0 < J := Nat.pos_of_dvd_of_pos hJa ha
  have hra : r ∣ a := Nat.div_dvd_of_dvd hJa
  have hr : 0 < r := Nat.pos_of_dvd_of_pos hra ha
  have hJr : (J:ℤ) * r = a := by exact_mod_cast Nat.mul_div_cancel' hJa
  have hJk : (J:ℤ) ∣ k := by
    have hf := Nat.Coprime.of_dvd_left hJa ((hae.mul_right hau).mul_right hac)
    apply (Nat.isCoprime_iff_coprime.mpr hf).dvd_of_dvd_mul_left
    rw [← hk]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hJY) _)
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hJa) _)
  obtain ⟨j, rfl⟩ := hJk
  have hYu : (u:ℤ)*J ∣ Y := by
    rw [← Nat.cast_mul, Int.natCast_dvd]
    exact (Nat.Coprime.of_dvd_right hJa hau.symm).mul_dvd_of_dvd_of_dvd
      (Int.natCast_dvd.mp huv) hJY
  obtain ⟨y, hy⟩ := hYu
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hY (by simp [hy])
  have hd : (r:ℤ)*Z = (u:ℤ)*((b:ℤ)*y-j*e*c) := by
    apply mul_left_cancel₀ (show (J:ℤ) ≠ 0 by positivity)
    rw [hy] at hk
    push_cast at hk
    linear_combination -hk + Z * hJr
  have hrq : (r:ℤ) ∣ (b:ℤ)*y-j*e*c := by
    apply (Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.of_dvd_left hra hau)).dvd_of_dvd_mul_left
    exact ⟨Z, hd.symm⟩
  have hzy : (u:ℤ)*(((b:ℤ)*y-j*e*c)/r) = Z := by
    apply mul_left_cancel₀ (show (r:ℤ) ≠ 0 by positivity)
    rw [mul_left_comm, Int.mul_ediv_cancel' hrq, hd]
  have hdy : y.natAbs ∣ Y.natAbs := Int.natAbs_dvd_natAbs.mpr ⟨(u:ℤ)*J, hy.trans (mul_comm _ _)⟩
  have hry : r.Coprime Y.natAbs := Nat.coprime_div_gcd_of_squarefree hsq
  have hcy : c.Coprime y.natAbs := by
    have hu' : (u:ℤ) ≠ 0 := by positivity
    rw [hy, mul_assoc, Int.mul_ediv_cancel_left _ hu', Int.natAbs_mul] at hyc
    exact Nat.Coprime.of_dvd_right (dvd_mul_left _ _) hyc.symm
  have hrc : r.Coprime y.natAbs := Nat.Coprime.of_dvd_right hdy hry
  refine ⟨J, j, y, Nat.mem_divisors.mpr ⟨hJa, ha.ne'⟩,
    ⟨hy0, coprime_index (Nat.Coprime.of_dvd_left hra hab) hrc hrq,
      ?_, ?_, hrq⟩, ?_, (Nat.le_of_dvd (Int.natAbs_pos.mpr hY) hdy).trans hYL,
    Prod.ext hy.symm hzy⟩
  · exact ((Nat.Coprime.of_dvd_left hra (hag.mul_right hab)).mul_right
      (Nat.Coprime.of_dvd_right hJY hry)).mul_right hrc
  · exact (hcg.mul_right (Nat.Coprime.of_dvd_right hJa hac.symm)).mul_right hcy
  · calc
      j.natAbs ≤ (e*u*c*J)*j.natAbs := Nat.le_mul_of_pos_left _ (by positivity)
      _ = ((b:ℤ)*Y - (a:ℤ)*Z).natAbs := by rw [hk]; simp [Int.natAbs_mul, mul_assoc]
      _ ≤ ((b:ℤ)*Y).natAbs + ((a:ℤ)*Z).natAbs := Int.natAbs_sub_le _ _
      _ ≤ (a+b)*L := by
        simp only [Int.natAbs_mul, Int.natAbs_natCast]
        rw [add_mul, add_comm (a*L)]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hYL) (Nat.mul_le_mul_left _ hZL)

private theorem abs_iff {L : ℕ} {z : ℤ} :
    z ∈ Icc (-(L:ℤ)) L ↔ z.natAbs ≤ L := by
  rw [mem_Icc, ← abs_le, ← Int.natCast_natAbs]
  exact Int.ofNat_le

theorem reindex {a b γ e u c L : ℕ}
    (ha : 0 < a) (_hb : 0 < b) (_hg : 0 < γ) (he : 0 < e)
    (hu : 0 < u) (hc : 0 < c)
    (hab : Nat.Coprime a b) (hag : Nat.Coprime a γ)
    (hau : Nat.Coprime a u) (hac : Nat.Coprime a c) (hae : Nat.Coprime a e)
    (hsq : Squarefree a) (hcg : Nat.Coprime c (γ*b))
    (W : ℤ → ℤ → ℂ)
    (hW : ∀ Y Z, W Y Z ≠ 0 → Y ≠ 0 ∧ Y.natAbs ≤ L ∧ Z.natAbs ≤ L) :
    (∑ Y ∈ Icc (-(L:ℤ)) L, ∑ Z ∈ Icc (-(L:ℤ)) L,
      if (↑(e*u*c:ℕ):ℤ) ∣ (b:ℤ)*Y - (a:ℤ)*Z ∧ (u:ℤ) ∣ Y ∧
        Nat.Coprime (Y / u).natAbs c then W Y Z else 0) =
    ∑ J ∈ a.divisors, ∑ j ∈ Icc (-(↑((a+b)*L:ℕ):ℤ)) ↑((a+b)*L:ℕ),
      ∑ y ∈ Icc (-(L:ℤ)) L,
        let r := a / J
        let s := γ*b*J
        if y ≠ 0 ∧ Nat.Coprime r j.natAbs ∧ Nat.Coprime r (s*y.natAbs) ∧
          Nat.Coprime c (s*y.natAbs) ∧ (r:ℤ) ∣ (b:ℤ)*y - j*e*c
        then W ((u:ℤ)*J*y) ((u:ℤ)*(((b:ℤ)*y-j*e*c)/r)) else 0 := by
  classical
  let I := Icc (-(L:ℤ)) L
  let T := Icc (-(↑((a+b)*L:ℕ):ℤ)) ↑((a+b)*L:ℕ)
  let f := project a b e u c
  let g : ℤ × ℤ → ℂ := fun q => W q.1 q.2
  let U := (I ×ˢ I).filter (fun q => pairOK a b e u c q.1 q.2 ∧ g q ≠ 0)
  let V := (a.divisors ×ˢ T ×ˢ I).filter (fun t =>
    tripleOK a b γ e c t.1 t.2.1 t.2.2 ∧ g (f t) ≠ 0)
  have hv : ∀ t ∈ V, f t ∈ U := by
    intro t ht
    obtain ⟨hm, h, hw⟩ := mem_filter.mp ht
    obtain ⟨_, hy, hz⟩ := hW _ _ hw
    exact mem_filter.mpr ⟨mem_product.mpr ⟨abs_iff.mpr hy, abs_iff.mpr hz⟩,
      (recover hu hau (Nat.mem_divisors.mp (mem_product.mp hm).1).1 h).1, hw⟩
  have hi : Set.InjOn f ↑V := by
    intro t ht t' ht' heq
    obtain ⟨hm, h, _⟩ := mem_filter.mp ht
    obtain ⟨hm', h', _⟩ := mem_filter.mp ht'
    exact project_inj he hu hc hau (mem_product.mp hm).1 (mem_product.mp hm').1 h h' heq
  have hs : Set.SurjOn f ↑V ↑U := by
    intro q hq
    obtain ⟨_, h, hw⟩ := mem_filter.mp hq
    obtain ⟨hY, hYL, hZL⟩ := hW _ _ hw
    obtain ⟨J,j,y,hJ,ht,hj,hy,hf⟩ :=
      project_surj ha he hu hc hab hag hau hac hae hsq hcg hY hYL hZL h
    have hp : f (J,j,y) = q := hf
    exact ⟨(J,j,y), mem_filter.mpr ⟨mem_product.mpr ⟨hJ,
      mem_product.mpr ⟨abs_iff.mpr hj, abs_iff.mpr hy⟩⟩, ht, by simpa only [hp] using hw⟩, hp⟩
  have hsum : (∑ t ∈ V, g (f t)) = ∑ q ∈ U, g q := sum_nbij f hv hi hs (fun _ _ => rfl)
  apply Eq.trans _ (Eq.trans hsum.symm _)
  · unfold U
    rw [sum_filter, sum_product]
    apply sum_congr rfl
    intro Y _
    apply sum_congr rfl
    intro Z _
    by_cases hw : W Y Z = 0 <;> simp [g, pairOK, hw]
  · unfold V
    simp only [sum_filter, sum_product]
    apply sum_congr rfl
    intro J _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro y _
    by_cases hw : g (f (J,j,y)) = 0
    · simp [g, f, project] at hw
      simp [g, f, project, hw]
    · simp only [ne_eq, hw, not_false_eq_true, and_true]
      simp [g, f, project, tripleOK]

end BB.Second

end

/- SecondTransform -/
section

/-! The arithmetic transformation preceding completion in the reduced modulus. -/

open Finset Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace BB.Second

variable {a b γ c e u C L : ℕ} {n m : ℤ}

private def ticket (γ a b c e u : ℕ) (k Y Z : ℤ) (W : ℤ → ℤ → ℂ) : ℂ :=
  if (c:ℤ) ∣ (b:ℤ)*Y-(a:ℤ)*Z ∧ (u:ℤ) ∣ Y ∧ Nat.Coprime (Y / u).natAbs (c / (e*u))
  then W Y Z * phase (c / (e*u)) k (((γ*b:ℕ):ℤ)*(Y / u))
  else 0

private def fee (e u : ℕ) : ℂ := (ArithmeticFunction.moebius e:ℂ) * (u:ℂ)

private def layer (γ a b c e u L : ℕ) (k : ℤ) (W : ℤ → ℤ → ℂ) : ℂ :=
  ∑ Y ∈ Icc (-(L:ℤ)) L, ∑ Z ∈ Icc (-(L:ℤ)) L, ticket γ a b c e u k Y Z W

private def divided (e u : ℕ) (n m : ℤ) := n / ↑(e*u:ℕ) * (m / u)

private lemma ticket_sum (hc : 0 < c) (hcC : c ≤ C) (hp : c.Coprime (γ*a*b))
    (hn : n ≠ 0) (hm : m ≠ 0) (W : ℤ → ℤ → ℂ) (Y Z : ℤ) :
    W Y Z * cell γ a b c n m Y Z =
      ∑ e ∈ Icc 1 C, ∑ u ∈ Icc 1 C,
        if e*u ∣ c ∧ (↑(e*u:ℕ):ℤ) ∣ n ∧ (u:ℤ) ∣ m then
          fee e u * ticket γ a b c e u (divided e u n m) Y Z W
        else 0 := by
  let : NeZero c := ⟨hc.ne'⟩
  have hD : Nat.Coprime (γ*b) c := by
    rw [Nat.coprime_mul_iff_left]
    simp only [Nat.coprime_mul_iff_right] at hp
    exact ⟨hp.1.1.symm,hp.2.symm⟩
  rw [← rect_divisors hn hm hc hcC, cell_fiber hp, fiber_eq hD hn hm Y]
  by_cases hy : (c:ℤ) ∣ (b:ℤ)*Y-(a:ℤ)*Z
  · rw [ite_eq_left hy, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [ticket,hy,true_and,fee,divided]
    simp only [← ite_and, mul_ite, mul_zero, and_assoc]
    split_ifs <;> first | rfl | (exfalso; tauto) | ring
  · simp [hy,ticket]

lemma exchange3 {ι κ ν : Type} {s : Finset ι} {t : Finset κ} {w : Finset ν}
    (f : ι → κ → ν → ℂ) :
    (∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ w, f i j k) =
    ∑ j ∈ t, ∑ k ∈ w, ∑ i ∈ s, f i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma exchange4 {ι κ ν π : Type} {s : Finset ι} {t : Finset κ} {w : Finset ν}
    {p : Finset π} (f : ι → κ → ν → π → ℂ) :
    (∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ w, ∑ l ∈ p, f i j k l) =
    ∑ k ∈ w, ∑ l ∈ p, ∑ i ∈ s, ∑ j ∈ t, f i j k l := by
  simp_rw [exchange3 (s := t) (t := w) (w := p)]
  rw [exchange3]

private lemma open_c (hc : 0 < c) (hcC : c ≤ C) (hn : n ≠ 0) (hm : m ≠ 0)
    (W : ℤ → ℤ → ℂ) :
    (if Nat.Coprime c (γ*a*b) then
      ∑ Y ∈ Icc (-(L:ℤ)) L, ∑ Z ∈ Icc (-(L:ℤ)) L, W Y Z * cell γ a b c n m Y Z
    else 0) =
    ∑ e ∈ Icc 1 C, ∑ u ∈ Icc 1 C,
      if c.Coprime (γ*a*b) ∧ e*u ∣ c ∧ (↑(e*u:ℕ):ℤ) ∣ n ∧ (u:ℤ) ∣ m then
        fee e u * layer γ a b c e u L (divided e u n m) W
      else 0 := by
  by_cases hp : c.Coprime (γ*a*b)
  · rw [ite_eq_left hp]
    simp only [and_iff_right hp, ticket_sum hc hcC hp hn hm]
    rw [exchange4]
    refine sum_congr rfl fun e _ => sum_congr rfl fun u _ => ?_
    simp only [sum_ite_irrel,sum_const_zero,layer,mul_sum]
  · simp [hp]

private def slot (γ a b e u J : ℕ) (j y k : ℤ)
    (W : ℕ → ℤ → ℤ → ℂ) (c : ℕ) : ℂ :=
  let r := a / J
  let s := γ*b*J
  if y ≠ 0 ∧ Nat.Coprime r j.natAbs ∧ Nat.Coprime r (s*y.natAbs) ∧
      Nat.Coprime c (s*y.natAbs) ∧ (r:ℤ) ∣ (b:ℤ)*y-j*e*c then
    moved W r s b e u J j y k c * phase (s*y.natAbs) (-Int.sign y*k) c
  else 0

private lemma slot_coprime {J : ℕ} {j y : ℤ} (hJ : J ∣ a)
    (hr : Nat.Coprime (a / J) (γ*b*J*y.natAbs))
    (hs : Nat.Coprime c (γ*b*J*y.natAbs))
    (hd : (↑(a / J:ℕ):ℤ) ∣ (b:ℤ)*y-j*e*c) :
    c.Coprime (γ*a*b) := by
  have h1 : Nat.gcd c (a / J) ∣ (b*y:ℤ).natAbs := by
    rw [← Int.natCast_dvd]
    have hd' : (↑(Nat.gcd c (a / J)):ℤ) ∣ (b:ℤ)*y-j*e*c :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) hd
    exact (dvd_sub_left (dvd_mul_of_dvd_right
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) (j*e))).mp hd'
  have hcr : c.Coprime (a / J) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have h2 : Nat.Coprime (Nat.gcd c (a / J)) (b*y.natAbs) :=
      (hr.of_dvd_left (Nat.gcd_dvd_right _ _)).of_dvd_right
        (Nat.mul_dvd_mul (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)) dvd_rfl)
    exact Nat.eq_one_of_dvd_one (h2.dvd_of_dvd_mul_left (by simpa using h1))
  rw [show γ*a*b = (a / J) * (γ*b*J) by
    rw [show a / J * (γ*b*J) = γ*b*(J*(a / J)) by ring, Nat.mul_div_cancel' hJ]
    ring]
  exact hcr.mul_right (hs.of_dvd_right (dvd_mul_right _ _))

private lemma layer_eq
    (hg : 0 < γ) (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (hu : 0 < u) (hc : 0 < c)
    (hab : Nat.Coprime a b) (hag : Nat.Coprime a γ) (hsq : Squarefree a)
    (hep : Nat.Coprime (e*u) (γ*a*b)) (k : ℤ) (W : ℕ → ℤ → ℤ → ℂ)
    (hW : ∀ c Y Z, W c Y Z ≠ 0 → Y ≠ 0 ∧ Y.natAbs ≤ L ∧ Z.natAbs ≤ L) :
    (if Nat.Coprime c (γ*a*b) then
      layer γ a b (e*u*c) e u L k (W (e*u*c)) else 0) =
    ∑ J ∈ a.divisors, ∑ j ∈ Icc (-(↑((a+b)*L:ℕ):ℤ)) ↑((a+b)*L:ℕ),
      ∑ y ∈ Icc (-(L:ℤ)) L, slot γ a b e u J j y k W c := by
  by_cases hp : c.Coprime (γ*a*b)
  · rw [ite_eq_left hp]
    have hap : Nat.Coprime a (e*u) :=
      (hep.symm.of_dvd_left (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)))
    obtain ⟨hae,hau⟩ := Nat.coprime_mul_iff_right.mp hap
    have hac := hp.symm.of_dvd_left (dvd_trans (dvd_mul_left a γ) (dvd_mul_right _ b))
    have hcg := hp.of_dvd_right (Nat.mul_dvd_mul (dvd_mul_right _ a) (dvd_refl b))
    let W' (Y Z : ℤ) := W (e*u*c) Y Z * phase c k (((γ*b:ℕ):ℤ)*(Y / u))
    have hW' : ∀ Y Z, W' Y Z ≠ 0 → Y ≠ 0 ∧ Y.natAbs ≤ L ∧ Z.natAbs ≤ L :=
      fun Y Z h => hW _ Y Z (left_ne_zero_of_mul h)
    unfold layer ticket
    simp only [Nat.mul_div_cancel_left _ (Nat.mul_pos he hu)]
    rw [reindex ha hb hg he hu hc hab hag hau hac hae hsq hcg W' hW']
    refine sum_congr rfl fun J hJ => sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
    dsimp only [slot]
    split
    · next h =>
      have hJ' := Nat.pos_of_mem_divisors hJ
      have hh : ((γ*b:ℕ):ℤ)*((u*J*y:ℤ) / u) = ((γ*b*J:ℕ):ℤ)*y := by
        rw [mul_assoc (u:ℤ), Int.mul_ediv_cancel_left _ (by positivity)]
        push_cast
        ring
      unfold W' moved
      rw [hh, reciprocal hc (by positivity) h.1 h.2.2.2.1 k,← mul_assoc _ (crossCuspExp _) _]
    · rfl
  · rw [ite_eq_right hp]
    symm
    refine sum_eq_zero fun J hJ => sum_eq_zero fun j _ => sum_eq_zero fun y _ => ?_
    unfold slot
    dsimp only
    split
    · next h => exact (hp (slot_coprime (Nat.dvd_of_mem_divisors hJ)
        h.2.2.1 h.2.2.2.1 h.2.2.2.2)).elim
    · rfl

private lemma slots_total (γ a b e u C L : ℕ) (k : ℤ) (W : ℕ → ℤ → ℤ → ℂ) :
    (∑ c ∈ Icc 1 C,
      ∑ J ∈ a.divisors, ∑ j ∈ Icc (-(↑((a+b)*L:ℕ):ℤ)) ↑((a+b)*L:ℕ),
        ∑ y ∈ Icc (-(L:ℤ)) L, slot γ a b e u J j y k W c) =
    after γ a b C L e u k W := by
  rw [exchange3]
  refine sum_congr rfl fun J _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  dsimp only [slot,line]
  split
  · next h =>
    refine sum_congr rfl fun c _ => ?_
    simp only [and_iff_right h.1, and_iff_right h.2.1, and_iff_right h.2.2]
  · next h =>
    refine sum_eq_zero fun c _ => ?_
    exact ite_eq_right fun h' => h ⟨h'.1,h'.2.1,h'.2.2.1⟩

private lemma layer_total
    (hg : 0 < γ) (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (hu : 0 < u)
    (hab : Nat.Coprime a b) (hag : Nat.Coprime a γ) (hsq : Squarefree a)
    (hep : Nat.Coprime (e*u) (γ*a*b)) (k : ℤ) (W : ℕ → ℤ → ℤ → ℂ)
    (hW : ∀ c Y Z, W c Y Z ≠ 0 → c ≤ C ∧ Y ≠ 0 ∧ Y.natAbs ≤ L ∧ Z.natAbs ≤ L) :
    (∑ c ∈ Icc 1 C, if e*u ∣ c then
      (if c.Coprime (γ*a*b) then layer γ a b c e u L k (W c) else 0) else 0) =
    after γ a b C L e u k W := by
  have h := Nat.mul_pos he hu
  rw [multiples_sum h, ← slots_total]
  refine Eq.trans (b := ∑ c ∈ Icc 1 C, if Nat.Coprime (e*u*c) (γ*a*b) then
    layer γ a b (e*u*c) e u L k (W (e*u*c)) else 0) ?_ ?_
  · refine sum_subset (Icc_subset_Icc le_rfl (Nat.div_le_self _ _)) ?_
    intro c hc hc'
    split
    · refine sum_eq_zero fun Y _ => sum_eq_zero fun Z _ => ?_
      have hz : W (e*u*c) Y Z = 0 := by
        by_contra hz
        exact hc' (mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
          (Nat.le_div_iff_mul_le h).2 ((Nat.mul_comm c _).trans_le (hW _ _ _ hz).1)⟩)
      simp only [ticket,hz,zero_mul,ite_self]
    · rfl
  · refine sum_congr rfl fun c hc => ?_
    simp only [Nat.coprime_mul_iff_left (m:=e*u), and_iff_right hep]
    exact layer_eq hg ha hb he hu (mem_Icc.mp hc).1 hab hag hsq hep k W
      (fun c Y Z h => (hW c Y Z h).2)

lemma one_frequency
    (hg : 0 < γ) (ha : 0 < a) (hb : 0 < b) (hn : n ≠ 0) (hm : m ≠ 0)
    (hab : Nat.Coprime a b) (hag : Nat.Coprime a γ) (hsq : Squarefree a)
    (W : ℕ → ℤ → ℤ → ℂ)
    (hW : ∀ c Y Z, W c Y Z ≠ 0 → c ≤ C ∧ Y ≠ 0 ∧ Y.natAbs ≤ L ∧ Z.natAbs ≤ L) :
    before γ a b C L n m W =
    ∑ e ∈ Icc 1 C, ∑ u ∈ Icc 1 C,
      if Nat.Coprime (e*u) (γ*a*b) ∧ (↑(e*u:ℕ):ℤ) ∣ n ∧ (u:ℤ) ∣ m then
        (ArithmeticFunction.moebius e:ℂ) * (u:ℂ) *
        after γ a b C L e u (n / ↑(e*u:ℕ) * (m/u)) W else 0 := by
  unfold before
  refine Eq.trans (sum_congr rfl fun c hc =>
    open_c (L:=L) (mem_Icc.mp hc).1 (mem_Icc.mp hc).2 hn hm (W c)) ?_
  rw [exchange3]
  refine sum_congr rfl fun e he => sum_congr rfl fun u hu => ?_
  split
  · next h =>
    rw [← layer_total hg ha hb (mem_Icc.mp he).1 (mem_Icc.mp hu).1 hab hag hsq h.1 _ W hW,
      mul_sum]
    refine sum_congr rfl fun c _ => ?_
    simp only [and_iff_left h.2,fee,divided]
    split_ifs <;> first | rfl | exact (mul_zero _).symm | tauto
  · next h =>
    refine sum_eq_zero fun c _ => ite_eq_right ?_
    rintro ⟨hp,hd,hm⟩
    exact h ⟨hp.of_dvd_left hd,hm⟩
theorem transform {γ a b A F M C L : ℕ} {σ : ℤ}
    (hg : 0 < γ) (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hσ : |σ| = 1)
    (hab : Nat.Coprime a b) (hag : Nat.Coprime a γ) (hsq : Squarefree a)
    (W : ℕ → ℤ → ℕ → ℤ → ℤ → ℂ)
    (hW : ∀ f ∈ Icc 1 F, ∀ m ∈ nz M, ∀ c Y Z, W f m c Y Z ≠ 0 →
      c ≤ C ∧ Y ≠ 0 ∧ Y.natAbs ≤ L ∧ Z.natAbs ≤ L) :
    (∑ f ∈ Icc 1 F, ∑ m ∈ nz M, before γ a b C L (σ*A*f) m (W f m)) =
    ∑ e ∈ Icc 1 C, ∑ u ∈ Icc 1 C, if Nat.Coprime (e*u) (γ*a*b) then
      (ArithmeticFunction.moebius e:ℂ) * (u:ℂ) *
      ∑ f ∈ Icc 1 (F / vPart e u A), ∑ m ∈ nz (M / u),
        after γ a b C L e u (σ * (↑(A / wPart e u A:ℕ):ℤ) * f * m)
          (W (vPart e u A*f) ((u:ℤ)*m))
    else 0 := by
  have hσ' : σ ≠ 0 := by intro hz; simp [hz] at hσ
  refine Eq.trans (sum_congr rfl fun f hf => sum_congr rfl fun m hm =>
    one_frequency hg ha hb (n:=σ*A*f)
      (by have := (mem_Icc.mp hf).1; exact mul_ne_zero (mul_ne_zero hσ'
        (by positivity)) (by omega)) (mem_nz.mp hm).1 hab hag hsq (W f m) (hW f hf m hm)) ?_
  rw [exchange4]
  refine sum_congr rfl fun e he => sum_congr rfl fun u hu => ?_
  have he' := (mem_Icc.mp he).1
  have hu' := (mem_Icc.mp hu).1
  by_cases hp : Nat.Coprime (e*u) (γ*a*b)
  · rw [ite_eq_left hp]
    simp only [and_iff_right hp, vPart_dvd he' hu' hσ, ite_and]
    simp_rw [sum_ite_irrel (p := _ ∣ _), sum_const_zero]
    rw [multiples_sum (vPart_pos he' hu' A), mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [signed_sum hu', mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [vPart_cast he' hu', Int.mul_ediv_cancel_left _ (by omega)]
  · rw [ite_eq_right hp]
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ite_eq_right fun h => hp h.1

end BB.Second
end

end

/- SecondLine -/
section

/-! Normalization of the moving amplitude on its arithmetic progression. -/

open Finset Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace BB.Second

theorem line_moved {B C K F : ℝ} {A e u γ a b r s J Cmax : ℕ}
    (hB : 0 < B) (hC : 0 < C) (hK : 0 < K) (hF : 0 < F)
    (he : 0 < e) (hu : 0 < u) (_hg : 0 < γ) (_hb : 0 < b)
    (hr : 0 < r) (hJ : 0 < J) (ha : r*J = a) (hs : s = γ*b*J)
    (w g G₁ G₂ : ℝ → ℂ) (σ m j y : ℤ) (f : ℕ) (_hy : y ≠ 0) :
    let n := σ * (↑(A / wPart e u A:ℕ):ℤ) * f * m
    let v := vPart e u A
    line r s b e Cmax j y n
      (moved (dualWeight w g G₁ G₂ B C K (v*f) (u*m)) r s b e u J j y n) =
    (C:ℂ)⁻¹ * line r s b e Cmax j y n (fun c =>
      amplitude w g G₁ G₂ (b/(a:ℝ)) ((σ:ℝ)*A*F*B*K/(C^2*γ*b))
        (y/(C/(B*u*J))) (j*B/r) ((m:ℝ)*u/K) ((f:ℝ)*v/F) (c/(C/((e:ℝ)*u)))) := by
  subst a s
  have hh : A / wPart e u A * (e*u) = A * vPart e u A := by
    rw [← wPart_mul e u A, ← Nat.mul_assoc,
      Nat.div_mul_cancel (show wPart e u A ∣ A from Nat.gcd_dvd_right _ _)]
  have hh' : (↑(A / wPart e u A:ℕ):ℝ) * ((e:ℝ)*u) = (A:ℝ)*vPart e u A := by
    exact_mod_cast hh
  dsimp only
  unfold line
  rw [mul_sum]
  refine sum_congr rfl fun c hc => ?_
  have hcp : 0 < c := (mem_Icc.mp hc).1
  split
  · next h =>
    rw [← mul_assoc (C:ℂ)⁻¹]
    congr 1
    unfold moved dualWeight amplitude
    push_cast
    rw [line_cast hr _ h.2]
    push_cast
    rw [← Int.natCast_ediv, Int.cast_natCast]
    rw [(eq_div_iff (show (e:ℝ)*u ≠ 0 by positivity)).2 hh']
    have hC' : (C:ℂ) ≠ 0 := by exact_mod_cast hC.ne'
    field_simp [hC']
  · rw [mul_zero]

end BB.Second
end

end
