import K3.LocalFactors.LocalLaw
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring

/-! # Convex majorants for the conditional reciprocal mean -/

/-! Appendix B.1. Surviving positions of the initial period.
The use of 1,...,M agrees with the zero-based implementation by
a cyclic permutation. -/
noncomputable section
open Finset
open scoped Classical
namespace K3.Seed

variable {q m p M k : ℕ}

def mask (M : ℕ) (a : ZMod q) := (Icc 1 M).filter (allowed q a)

def load (s : Finset ℕ) (g r : ℕ) :=
  (s.filter (fun j => j ≡ r [MOD g])).card

def Loads (s : Finset ℕ) (M : ℕ) (R : ℕ → ℕ) : Prop :=
  ∀ g, g ∣ M → ∀ r < g, load s g r ≤ R g

theorem mod_power [NeZero q] (ho : Odd q) (i j : ℕ) :
    (2:ZMod q)^i = 2^j ↔ i ≡ j [MOD period q] := by
  have ht : IsOfFinOrder (2:ZMod q) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨period q,period_pos _ ho,pow_orderOf_eq_one _⟩
  exact ht.pow_eq_pow_iff_modEq

theorem descend (h : q ∣ m) (x : ZMod m) {j : ℕ} (hj : allowed m x j) :
    allowed q (pull h x) j := by
  have h' := IsUnit.map (ZMod.castHom h (ZMod q)) hj
  simpa only [map_sub,map_pow,map_ofNat,allowed,pull] using h'

theorem mask_fraction [NeZero q] (ho : Odd q) (hM : 0 < M) (hd : period q ∣ M)
    (a : ZMod q) :
    fraction q a = ((mask M a).card:ℝ)/M := by
  rw [fraction,← exAvg_period_multiple (period_pos _ ho) hM (good_periodic q a) hd]
  simp only [exAvg,good,mask,sum_boole]

def wrap (M j : ℕ) := (j-1)%M+1

theorem wrap_mem (hM : 0 < M) (j : ℕ) : wrap M j ∈ Icc 1 M := by
  have ht := Nat.mod_lt (j-1) hM
  rw [wrap,mem_Icc]
  omega

theorem wrap_congr {j : ℕ} (hj : 0 < j) (M : ℕ) : wrap M j ≡ j [MOD M] := by
  simpa only [wrap,Nat.sub_add_cancel hj] using (Nat.mod_modEq (j-1) M).add_right 1

theorem period_unique {L i j : ℕ} (hi : i ∈ Icc 1 L) (hj : j ∈ Icc 1 L)
    (h : i ≡ j [MOD L]) : i = j := by
  rw [mem_Icc] at hi hj
  have hh : i-1+1 ≡ j-1+1 [MOD L] := by
    rw [Nat.sub_add_cancel hi.1,Nat.sub_add_cancel hj.1]
    exact h
  have hv := (Nat.ModEq.add_right_cancel' 1 hh).eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem wrap_power [NeZero q] (ho : Odd q) (hd : period q ∣ M)
    {j : ℕ} (hj : 0 < j) : (2:ZMod q)^wrap M j = 2^j :=
  (mod_power ho _ _).mpr ((wrap_congr hj M).of_dvd hd)

def lossSet (M : ℕ) (a : ZMod q) (y : ZMod p) :=
  (Icc 1 (M.lcm (period p))).filter (fun j => allowed q a j ∧ y=(2:ZMod p)^j)

theorem loss_card [NeZero q] [NeZero p] (ho : Odd q) (hp : Odd p)
    (hM : 0 < M) (hd : period q ∣ M) (a : ZMod q) (y : ZMod p)
    {R : ℕ → ℕ} (hr : Loads (mask M a) M R) :
    (lossSet M a y).card ≤ R (M.gcd (period p)) := by
  let g := M.gcd (period p)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hM
  rcases (lossSet M a y).eq_empty_or_nonempty with he|⟨u,hu⟩
  · rw [he,card_empty];exact Nat.zero_le _
  have hmem (j) (hj : j ∈ lossSet M a y) :
      wrap M j ∈ (mask M a).filter (fun i => i ≡ u%g [MOD g]) := by
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hj
    have hj' : 0 < j := (mem_Icc.mp h1).1
    have h4 := (mod_power hp j u).mp (h3.symm.trans (mem_filter.mp hu).2.2)
    have h5 : wrap M j ≡ u [MOD g] := ((wrap_congr hj' M).of_dvd (Nat.gcd_dvd_left _ _)).trans
      (h4.of_dvd (Nat.gcd_dvd_right _ _))
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨wrap_mem hM _,?_⟩,
      h5.trans (Nat.mod_modEq _ _).symm⟩
    rw [allowed,wrap_power ho hd hj']
    exact h2
  apply le_trans _ (hr g (Nat.gcd_dvd_left _ _) (u%g) (Nat.mod_lt _ hg))
  apply card_le_card_of_injOn (wrap M) hmem
  intro i hi j hj he
  obtain ⟨h1,_,h2⟩ := mem_filter.mp hi
  obtain ⟨h3,_,h4⟩ := mem_filter.mp hj
  have h5 := (mod_power hp i j).mp (h2.symm.trans h4)
  have h6 : i ≡ j [MOD M] := by
    have h := wrap_congr (mem_Icc.mp h1).1 M
    rw [he] at h
    exact h.symm.trans (wrap_congr (mem_Icc.mp h3).1 M)
  exact period_unique h1 h3 (Nat.mod_lcm h6 h5)

end K3.Seed
end

/-! Later congruence conditions can only decrease the mass available
for deletion in a class. Counting in the joint period gives the
factor gcd(M,k)/(M k) of (B.1). -/
noncomputable section
open Finset
open scoped Classical
namespace K3.Seed

variable {q m p M : ℕ} [NeZero q] [NeZero m]

omit [NeZero m] in
theorem fraction_nonnegative (x : ZMod m) : 0 ≤ fraction m x := by
  refine div_nonneg (sum_nonneg fun i _ => ?_) (Nat.cast_nonneg _)
  unfold good
  split <;> norm_num

theorem fraction_decreases (ho : Odd q) (hm : Odd m) (h : q ∣ m) (x : ZMod m) :
    fraction m x ≤ fraction q (pull h x) := by
  rw [fraction,fraction,← exAvg_period_multiple (period_pos _ ho) (period_pos _ hm)
    (good_periodic _ _) (period_dvd h)]
  apply exAvg_mono
  intro i _
  by_cases hi : allowed m x i
  · simp only [good,hi,descend h x hi,ite_true,le_refl]
  · rw [good,ite_eq_right hi,good]
    split <;> norm_num

theorem fraction_crt [Fact p.Prime] (hm : Odd m) (hp : Odd p) (h : m.Coprime p)
    (x : ZMod m) (y : ZMod p) :
    fraction (m*p) ((ZMod.chineseRemainder h).symm (x,y)) =
      fraction m x - deletion m p x y := by
  apply mul_left_cancel₀ (kappa_pos (m*p)).ne'
  rw [← density_fraction,density_update hm hp h]

theorem fresh_periodic [NeZero p] (ho : Odd q) (hp : Odd p) (hd : period q ∣ M)
    (a : ZMod q) (y : ZMod p) :
    Function.Periodic (fun j : ℕ => if y=(2:ZMod p)^j then good q a j else 0)
      (M.lcm (period p)) := by
  intro i
  have he (s : ℕ) [NeZero s] (hs : Odd s) (h : period s ∣ M.lcm (period p)) :
      (2:ZMod s)^(i+M.lcm (period p)) = 2^i := by
    rw [pow_add,orderOf_dvd_iff_pow_eq_one.mp h,mul_one]
  have hc : good q a (i+M.lcm (period p)) = good q a i := by
    unfold good
    exact if_congr (by unfold allowed;rw [he _ ho (hd.trans (Nat.dvd_lcm_left _ _))]) rfl rfl
  simp only [hc,he _ hp (Nat.dvd_lcm_right _ _)]

theorem deletion_initial [NeZero p] (ho : Odd q) (hm : Odd m) (hp : Odd p)
    (h : q ∣ m) (hM : 0 < M) (hd : period q ∣ M) (x : ZMod m) (y : ZMod p) :
    deletion m p x y ≤
    ((lossSet M (pull h x) y).card:ℝ) / (M.lcm (period p):ℝ) := by
  let f := fun j : ℕ => if y=(2:ZMod p)^j then good q (pull h x) j else 0
  let L := M.lcm (period p)
  let T := period (m*p)
  have hL : 0 < L := Nat.lcm_pos hM (period_pos p hp)
  have hT : 0 < T := period_pos _ (hm.mul hp)
  have ht : period m ∣ T := period_dvd (dvd_mul_right m p)
  have ht' : period p ∣ T := period_dvd (dvd_mul_left p m)
  have he : Function.Periodic f T := by
    intro j
    have hh (s : ℕ) (h : period s ∣ T) : (2:ZMod s)^(j+T) = 2^j := by
      rw [pow_add,orderOf_dvd_iff_pow_eq_one.mp h,mul_one]
    have hc : good q (pull h x) (j+T) = good q (pull h x) j := by
      unfold good
      exact if_congr (by unfold allowed;rw [hh _ ((period_dvd h).trans ht)]) rfl rfl
    simp only [f,hc,hh _ ht']
  calc
    deletion m p x y ≤ exAvg T f := by
      apply exAvg_mono
      intro j _
      simp only [f,good]
      by_cases hj : allowed m x j
      · simp [hj,descend h x hj]
      · simp only [ite_eq_right hj]
        split_ifs <;> norm_num
    _ = exAvg (T*L) f :=
      (exAvg_period_multiple hT (Nat.mul_pos hT hL) he (dvd_mul_right _ _)).symm
    _ = exAvg L f := exAvg_period_multiple hL (Nat.mul_pos hT hL)
      (fresh_periodic ho hp hd _ _) (dvd_mul_left _ _)
    _ = _ := by
      have hv (j : ℕ) : f j =
          if allowed q (pull h x) j ∧ y=(2:ZMod p)^j then (1:ℝ) else 0 := by
        by_cases hj : y=(2:ZMod p)^j <;> simp [f,hj,good]
      simp only [exAvg,hv,sum_boole,lossSet,L]

theorem deletion_bound [NeZero p] (ho : Odd q) (hm : Odd m) (hp : Odd p)
    (h : q ∣ m) (hM : 0 < M) (hd : period q ∣ M) (x : ZMod m) (y : ZMod p)
    {R : ℕ → ℕ} (hr : Loads (mask M (pull h x)) M R) :
    deletion m p x y ≤ (M.gcd (period p):ℝ)*R (M.gcd (period p)) / ((M:ℝ)*period p) := by
  have hg : (0:ℝ) < M.gcd (period p) := by exact_mod_cast Nat.gcd_pos_of_pos_left _ hM
  have h1 : (↑(M.gcd (period p)):ℝ)*M.lcm (period p) = (M:ℝ)*period p :=
    by exact_mod_cast Nat.gcd_mul_lcm _ _
  apply (deletion_initial ho hm hp h hM hd x y).trans
  rw [← h1,mul_div_mul_left _ _ hg.ne']
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (loss_card ho hp hM hd _ _ hr))
    (Nat.cast_nonneg _)

end K3.Seed
end

/-! Appendix B. A polygon on the uniform grid. Here the abscissa
is measured in mesh units. Thus it runs from 0 to G. The affine
pieces are supporting lines exactly when the successive slopes
are nondecreasing. -/
noncomputable section
namespace K3.Grid

abbrev Row := ℕ → ℝ

def chord (v : Row) (j : ℕ) (x : ℝ) :=
  v j + (x-j)*(v (j+1)-v j)

def mix (u a b : ℝ) := (1-u)*a + u*b

def convex (G : ℕ) (v : Row) : Prop :=
  ∀ j, j+2 ≤ G → 2*v (j+1) ≤ v j + v (j+2)

def index (G : ℕ) (x : ℝ) := min ⌊x⌋₊ (G-1)

def value (G : ℕ) (v : Row) (x : ℝ) := chord v (index G x) x

variable {G i j : ℕ} {v : Row} {x : ℝ}

theorem index_mem (hg : 0 < G) (hx : 0 ≤ x) (hx' : x ≤ G) :
    index G x < G ∧ (index G x:ℝ) ≤ x ∧ x ≤ (index G x:ℝ)+1 := by
  refine ⟨lt_of_le_of_lt (min_le_right _ _) (by omega),
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hx),?_⟩
  rcases le_total ⌊x⌋₊ (G-1) with h|h
  · rw [index,min_eq_left h]
    exact (Nat.lt_floor_add_one x).le
  · rw [index,min_eq_right h,← Nat.cast_succ,show (G-1).succ=G by omega]
    exact hx'

theorem adjacent (v : Row) (j : ℕ) (x : ℝ) :
    chord v (j+1) x - chord v j x =
      (x-(j+1)) * (v j+v (j+2)-2*v (j+1)) := by
  rw [chord,chord,Nat.cast_succ]
  ring

theorem support_left (hv : convex G v) (hij : i ≤ j) (hj : j < G) (hx : (j:ℝ) ≤ x) :
    chord v i x ≤ chord v j x := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have ht : (j:ℝ)+1 ≤ x := by simpa using hx
    apply (ih (by omega) (by linarith)).trans
    rw [← sub_nonneg,adjacent]
    exact mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (hv j (by omega)))

theorem support_right (hv : convex G v) (hij : j ≤ i) (hi : i < G) (hx : x ≤ (j:ℝ)+1) :
    chord v i x ≤ chord v j x := by
  induction i, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ i h ih =>
    have ht : x ≤ (i:ℝ)+1 := hx.trans (add_le_add_left (Nat.cast_le.mpr h) _)
    apply le_trans _ (ih (by omega))
    rw [← sub_nonpos,adjacent]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
      (sub_nonneg.mpr (hv i (by omega)))

theorem support (hv : convex G v) (hi : i < G) (hj : j < G)
    (hx : (j:ℝ) ≤ x) (hx' : x ≤ (j:ℝ)+1) : chord v i x ≤ chord v j x := by
  rcases le_total i j with h|h
  · exact support_left hv h hj hx
  · exact support_right hv h hi hx'

theorem chord_le (hv : convex G v) (hi : i < G) (hx : 0 ≤ x) (hx' : x ≤ G) :
    chord v i x ≤ value G v x := by
  obtain ⟨hj,h1,h2⟩ := index_mem (Nat.zero_le i |>.trans_lt hi) hx hx'
  exact support hv hi hj h1 h2

theorem value_eq (hv : convex G v) (hj : j < G) (hx : (j:ℝ) ≤ x)
    (hx' : x ≤ (j:ℝ)+1) : value G v x = chord v j x := by
  have h1 := (Nat.cast_nonneg _).trans hx
  have h2 : x ≤ G := hx'.trans (by exact_mod_cast (show j+1 ≤ G from hj))
  have hi := (index_mem ((Nat.zero_le _).trans_lt hj) h1 h2).1
  exact le_antisymm (support hv hi hj hx hx') (chord_le hv hj h1 h2)

theorem value_mix (hv : convex G v) (hj : j < G) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    value G v (j+u) = mix u (v j) (v (j+1)) := by
  rw [value_eq hv hj (by linarith) (by linarith),chord,mix]
  ring

theorem value_zero (hg : 0 < G) (hv : convex G v) : value G v 0 = v 0 := by
  simpa [mix] using value_mix hv hg (le_refl (0:ℝ)) zero_le_one

theorem value_last (hg : 0 < G) (hv : convex G v) : value G v G = v G := by
  have he : ((G-1:ℕ):ℝ)+1 = G := by rw [← Nat.cast_succ,show (G-1).succ=G by omega]
  have h := value_mix hv (show G-1 < G by omega) zero_le_one (le_refl (1:ℝ))
  rw [he,Nat.sub_add_cancel hg] at h
  simpa [mix] using h

end K3.Grid
end

/-! The chord estimate (B.2), in mesh units. A value x=0 is
handled separately, so no positive lower bound on a surviving
proportion is required. -/
noncomputable section
open Finset
namespace K3.Grid

variable {G : ℕ} {v : Row} {x a y : ℝ}

theorem chord_point (hg : 0 < G) (hv : convex G v) (hx : x ≤ G)
    (ha : a ≤ x) (hy : 0 ≤ y) (hy' : y ≤ a) :
    a * value G v (x-y) ≤ (a-y)*value G v x + y*value G v (x-a) := by
  have h0 : 0 ≤ x-y := sub_nonneg.mpr (hy'.trans ha)
  have h1 : x-y ≤ G := by linarith
  let j := index G (x-y)
  have hj : j < G := (index_mem hg h0 h1).1
  have hu := chord_le hv hj (hy.trans (hy'.trans ha)) hx
  have ht := chord_le hv hj (show 0 ≤ x-a by linarith) (show x-a ≤ G by linarith)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hy'))
    (mul_le_mul_of_nonneg_left ht hy))
  change a * chord v j (x-y) ≤ _
  unfold chord
  exact le_of_eq (by ring)

theorem chord_sum {ι : Type*} [Fintype ι] (hg : 0 < G) (hv : convex G v)
    (hx : x ≤ G) (ha : a ≤ x) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hu : ∀ i, d i ≤ a) (hs : ∑ i, d i = x) :
    a * ∑ i, value G v (x-d i) ≤
      ((Fintype.card ι:ℝ)*a-x)*value G v x + x*value G v (x-a) := by
  have h := sum_le_sum (s:=univ) fun i _ => chord_point hg hv hx ha (hd i) (hu i)
  rw [← mul_sum,sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,hs,sum_const,
    card_univ,nsmul_eq_mul] at h
  exact h

def nextTotal (G p l : ℕ) (v : Row) (x : ℝ) :=
  (p:ℝ)*l*value G v x + max x l * (value G v (max 0 (x-l))-value G v x)

theorem chord_total {ι : Type*} [Fintype ι] {l : ℕ} (hg : 0 < G) (hv : convex G v)
    (hx : 0 ≤ x) (hx' : x ≤ G) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hu : ∀ i, d i ≤ l) (hu' : ∀ i, d i ≤ x) (hs : ∑ i, d i = x) :
    (l:ℝ) * ∑ i, value G v (x-d i) ≤ nextTotal G (Fintype.card ι) l v x := by
  rw [nextTotal]
  rcases le_total (l:ℝ) x with h|h
  · rw [max_eq_left h,max_eq_right (sub_nonneg.mpr h)]
    exact (chord_sum hg hv hx' h d hd hu hs).trans_eq (by ring)
  · rw [max_eq_right h,max_eq_left (sub_nonpos.mpr h)]
    rcases eq_or_lt_of_le hx with he|he
    · rw [← he] at hu' ⊢
      have hz (i : ι) : d i = 0 := le_antisymm (hu' i) (hd i)
      simp only [hz,sum_const,card_univ,nsmul_eq_mul,sub_self,mul_zero,add_zero]
      exact le_of_eq (by ring)
    · have ht := chord_sum hg hv hx' le_rfl d hd hu' hs
      rw [sub_self] at ht
      apply le_of_mul_le_mul_left _ he
      exact (show x*((l:ℝ) * ∑ i, value G v (x-d i)) =
          l*(x*∑ i, value G v (x-d i)) by ring).trans_le
        ((mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg l)).trans_eq (by ring))

end K3.Grid
end

/-! The error of linear interpolation in Appendix B.1. The
quantity in 'correction' is to be divided by 4 p l. The same
error is charged to both endpoints of its interval. -/
noncomputable section
namespace K3.Grid

def lag (v : Row) (l j : ℕ) := v (j-l) - v j

def endpoint (p l : ℕ) (v : Row) (j : ℕ) :=
  (p:ℝ)*l*v j + (↑(max j l):ℝ)*lag v l j

def correction (v : Row) (l j : ℕ) :=
  if j < l then 0 else max 0 (lag v l j-lag v l (j+1))

structure Step (G p l : ℕ) (v w : Row) : Prop where
  width : 0 < l
  before : convex G w
  after : convex G v
  left : ∀ j < G, 4*endpoint p l v j + correction v l j ≤ 4*p*(l:ℝ)*w j
  right : ∀ j < G, 4*endpoint p l v (j+1) + correction v l j ≤ 4*p*(l:ℝ)*w (j+1)

variable {G p l j : ℕ} {v w : Row} {u x : ℝ}

theorem low_interval (hv : convex G v) (hj : j < G) (hl : j < l)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    nextTotal G p l v (j+u) = mix u (endpoint p l v j) (endpoint p l v (j+1)) := by
  have he : (j:ℝ)+1 ≤ l := by exact_mod_cast (show j+1 ≤ l from hl)
  have ht : (j:ℝ)+u ≤ l := by linarith
  rw [nextTotal,max_eq_right ht,max_eq_left (sub_nonpos.mpr ht),
    value_zero ((Nat.zero_le _).trans_lt hj) hv,value_mix hv hj hu hu',
    endpoint,endpoint,max_eq_right hl.le,max_eq_right (show j+1 ≤ l from hl),
    lag,lag,Nat.sub_eq_zero_of_le hl.le,Nat.sub_eq_zero_of_le (show j+1 ≤ l from hl)]
  unfold mix
  ring

theorem high_interval (hv : convex G v) (hj : j < G) (hl : l ≤ j)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    nextTotal G p l v (j+u) = mix u (endpoint p l v j) (endpoint p l v (j+1)) +
      u*(1-u)*(lag v l j-lag v l (j+1)) := by
  have ht : (l:ℝ) ≤ (j:ℝ)+u := (Nat.cast_le.mpr hl).trans (le_add_of_nonneg_right hu)
  have he : (j:ℝ)+u-l = (↑(j-l):ℝ)+u := by rw [Nat.cast_sub hl];ring
  have hm : j-l < G := lt_of_le_of_lt (Nat.sub_le _ _) hj
  rw [nextTotal,max_eq_left ht,max_eq_right (sub_nonneg.mpr ht),he,
    value_mix hv hj hu hu',value_mix hv hm hu hu',
    endpoint,endpoint,max_eq_left hl,max_eq_left (by omega : l ≤ j+1),Nat.cast_succ]
  unfold lag mix
  rw [show j+1-l=j-l+1 by omega]
  ring

theorem interval_error (hv : convex G v) (hj : j < G) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    4*nextTotal G p l v (j+u) ≤
      4*mix u (endpoint p l v j) (endpoint p l v (j+1)) + correction v l j := by
  rcases lt_or_ge j l with hl|hl
  · rw [low_interval hv hj hl hu hu',correction,ite_eq_left hl,add_zero]
  rw [high_interval hv hj hl hu hu',correction,ite_eq_right (not_lt.mpr hl)]
  have h0 : 0 ≤ 4*(u*(1-u)) :=
    mul_nonneg (by norm_num) (mul_nonneg hu (sub_nonneg.mpr hu'))
  have h1 : 4*(u*(1-u)) ≤ 1 := by nlinarith only [sq_nonneg (2*u-1)]
  let a := lag v l j-lag v l (j+1)
  have he := (mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) a) h0).trans
    (mul_le_of_le_one_left (le_max_left _ _) h1)
  unfold a at he
  linarith only [he]

theorem Step.bound (h : Step G p l v w) (hg : 0 < G) (hx : 0 ≤ x) (hx' : x ≤ G) :
    nextTotal G p l v x ≤ (p:ℝ)*l*value G w x := by
  obtain ⟨hj,h1,h2⟩ := index_mem hg hx hx'
  let j := index G x
  let u := x - j
  have hu : 0 ≤ u := sub_nonneg.mpr h1
  have hu' : u ≤ 1 := by unfold u j;linarith only [h2]
  have he : (j:ℝ)+u = x := by unfold u;ring
  have ht := interval_error (p:=p) (l:=l) h.after hj hu hu'
  rw [he] at ht
  have hw := value_mix h.before hj hu hu'
  rw [he] at hw
  rw [hw]
  unfold mix at ht ⊢
  linarith only [ht,mul_le_mul_of_nonneg_left (h.left j hj) (sub_nonneg.mpr hu'),
    mul_le_mul_of_nonneg_left (h.right j hj) hu]

end K3.Grid
end

/-! Interpolating the terminal reciprocal and applying one step
to the arithmetic mean of the children. -/
noncomputable section
open Finset
namespace K3.Grid

theorem mix_mono {u a b c d : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hac : a ≤ c) (hbd : b ≤ d) :
    mix u a b ≤ mix u c d :=
  add_le_add (mul_le_mul_of_nonneg_left hac (sub_nonneg.mpr hu'))
    (mul_le_mul_of_nonneg_left hbd hu)

theorem mix_reciprocal {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    1 / mix u a b ≤ mix u (1/a) (1/b) := by
  have hh : 0 < mix u a b := by
    rcases eq_or_lt_of_le hu with he|he
    · rw [← he,mix]; simpa
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu') ha.le) (mul_pos he hb)
  rw [div_le_iff₀ hh]
  have he : mix u (1/a) (1/b)*mix u a b = 1+u*(1-u)*(a-b)^2/(a*b) := by
    unfold mix
    field_simp
    ring
  rw [he]
  apply le_add_of_nonneg_right
  exact div_nonneg (mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hu')) (sq_nonneg _))
    (mul_pos ha hb).le

structure Terminal (G : ℕ) (a b : ℝ) (v : Row) : Prop where
  pos : 0 < a
  inc : 0 ≤ b
  cv : convex G v
  nodes : ∀ j ≤ G, 1 ≤ v j*(a+b*j)

variable {G p l : ℕ} {v w : Row} {a b x : ℝ}

theorem Terminal.bound (h : Terminal G a b v) (hg : 0 < G) (hx : 0 ≤ x) (hx' : x ≤ G) :
    1 / (a+b*x) ≤ value G v x := by
  obtain ⟨hj,h1,h2⟩ := index_mem hg hx hx'
  let j := index G x
  let u := x-j
  have hu : 0 ≤ u := sub_nonneg.mpr h1
  have hu' : u ≤ 1 := by unfold u j;linarith only [h2]
  have he : (j:ℝ)+u = x := by unfold u;ring
  have hf (i : ℕ) : 0 < a+b*i := add_pos_of_pos_of_nonneg h.pos
    (mul_nonneg h.inc (Nat.cast_nonneg i))
  have hv (i : ℕ) (hi : i ≤ G) : 1/(a+b*i) ≤ v i := (div_le_iff₀ (hf i)).mpr (h.nodes i hi)
  have ht := (mix_reciprocal (hf j) (hf (j+1)) hu hu').trans
    (mix_mono hu hu' (hv j hj.le) (hv (j+1) hj))
  rw [← value_mix h.cv hj hu hu',he] at ht
  have hu'' : mix u (a+b*j) (a+b*↑(j+1:ℕ)) = a+b*x := by
    rw [mix,Nat.cast_succ]
    unfold u
    ring
  rwa [hu''] at ht

theorem Step.average {ι : Type*} [Fintype ι] (h : Step G (Fintype.card ι) l v w)
    (hg : 0 < G) (hx : 0 ≤ x) (hx' : x ≤ G) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hu : ∀ i, d i ≤ l) (hs : ∑ i, d i = x) :
    (∑ i, value G v (x-d i)) ≤ (Fintype.card ι:ℝ) * value G w x := by
  have hu' (i : ι) : d i ≤ x := (single_le_sum (f:=d) (fun j _ => hd j)
    (mem_univ i)).trans_eq hs
  have ht := (chord_total hg h.after hx hx' d hd hu hu' hs).trans (h.bound hg hx hx')
  rw [mul_comm (Fintype.card ι:ℝ),mul_assoc] at ht
  exact le_of_mul_le_mul_left ht (Nat.cast_pos.mpr h.width)

end K3.Grid
end

/-! Rescaling a fraction into mesh units. The case of no surviving
positions is included by assigning abscissa 0. -/
noncomputable section
open Finset
open scoped Classical
namespace K3.Seed

def ratio (G M I : ℕ) := (G:ℝ) * M / I

def widthOK (G M I : ℕ) (R : ℕ → ℕ) (k l : ℕ) : Prop :=
  G * M.gcd k * R (M.gcd k) ≤ l*k*I

def gridX (G M I m : ℕ) (x : ZMod m) := ratio G M I * fraction m x

def finalSlope (G M I B : ℕ) := kappa B * (I:ℝ) / (G*M : ℝ)

variable {G M I q m p k l : ℕ} {R : ℕ → ℕ}

theorem ratio_nonneg (G M I : ℕ) : 0 ≤ ratio G M I := by unfold ratio;positivity

theorem ratio_scale (G : ℕ) {M I : ℕ} (hM : 0 < M) (hi : 0 < I) :
    ratio G M I * ((I:ℝ)/M) = G := by
  unfold ratio
  field_simp

theorem gridX_nonneg (G M I m : ℕ) (x : ZMod m) : 0 ≤ gridX G M I m x :=
  mul_nonneg (ratio_nonneg _ _ _) (fraction_nonnegative _)

theorem gridX_le [NeZero q] [NeZero m] (ho : Odd q) (hm : Odd m) (h : q ∣ m)
    (hM : 0 < M) (hd : period q ∣ M) (x : ZMod m) (hi : (mask M (pull h x)).card = I)
    (G : ℕ) : gridX G M I m x ≤ G := by
  by_cases he : I=0
  · simp [he,gridX,ratio]
  · have ht := fraction_decreases ho hm h x
    rw [mask_fraction ho hM hd,hi] at ht
    exact (mul_le_mul_of_nonneg_left ht (ratio_nonneg _ _ _)).trans_eq
      (ratio_scale G hM (Nat.pos_of_ne_zero he))

theorem width_bound (hM : 0 < M) (hk : 0 < k) (h : widthOK G M I R k l) :
    ratio G M I * ((M.gcd k:ℝ)*R (M.gcd k) / ((M:ℝ)*k)) ≤ l := by
  by_cases h0 : I = 0
  · simp [h0,ratio]
  · have h1 : 0 < I := Nat.pos_of_ne_zero h0
    have hv : (G:ℝ) * M.gcd k * R (M.gcd k) ≤ (l:ℝ)*k*I := by
      unfold widthOK at h
      exact_mod_cast h
    unfold ratio
    field_simp
    linarith only [hv]

theorem terminal_comparison [NeZero m] (hg : 0 < G) (hM : 0 < M)
    (I : ℕ) (x : ZMod m) :
    finalSlope G M I m * gridX G M I m x ≤ density m x := by
  by_cases h : I=0
  · rw [h,finalSlope,Nat.cast_zero,mul_zero,zero_div,zero_mul]
    exact density_nonneg _ _
  · have hi := Nat.pos_of_ne_zero h
    rw [finalSlope,gridX,ratio,density_fraction]
    apply le_of_eq
    field_simp

theorem scaled_step [NeZero q] [NeZero m] [Fact p.Prime] (ho : Odd q) (hm : Odd m)
    (hp : Odd p) (h : q ∣ m) (hc : m.Coprime p) (hg : 0 < G) (hM : 0 < M)
    (hd : period q ∣ M) (x : ZMod m) (hi : (mask M (pull h x)).card = I)
    (hr : Loads (mask M (pull h x)) M R) (hw : widthOK G M I R (period p) l)
    {v w : Grid.Row} (hs : Grid.Step G p l v w) :
    average p (fun y => Grid.value G v
      (gridX G M I (m*p) ((ZMod.chineseRemainder hc).symm (x,y)))) ≤
      Grid.value G w (gridX G M I m x) := by
  let d (y : ZMod p) := ratio G M I * deletion m p x y
  have hd' (y) : 0 ≤ d y := mul_nonneg (ratio_nonneg _ _ _) (deletion_nonneg _ _ _ _)
  have hu (y) : d y ≤ l :=
    (mul_le_mul_of_nonneg_left (deletion_bound ho hm hp h hM hd x y hr)
      (ratio_nonneg G M I)).trans (width_bound hM (period_pos _ hp) hw)
  have ht : ∑ y, d y = gridX G M I m x := by
    unfold d gridX
    rw [← mul_sum,deletion_sum hm hp]
  have he : Grid.Step G (Fintype.card (ZMod p)) l v w := by rw [ZMod.card]; exact hs
  have ha := he.average hg (gridX_nonneg _ _ _ _ _) (gridX_le ho hm h hM hd x hi G)
    d hd' hu ht
  rw [ZMod.card] at ha
  simp only [average,gridX,fraction_crt hm hp hc,mul_sub,← mul_sum,one_div]
  apply (inv_mul_le_iff₀ (by exact_mod_cast (NeZero.pos p) : (0:ℝ)<p)).mpr
  exact ha

end K3.Seed
end

/-! A certificate consists of a finite chain of ordinary grid rows,
one row for each stage of the backward calculation. Each implication
is proved on the actual fibres of the Chinese remainder map. -/
noncomputable section
open Finset
open scoped Classical
namespace K3.Seed

inductive Chain (G M I B : ℕ) (R : ℕ → ℕ) : ℕ → Grid.Row → Prop
  | last {v : Grid.Row}
      (t : Grid.Terminal G 0.03465 (finalSlope G M I B) v) : Chain G M I B R B v
  | step {m p l : ℕ} {v w : Grid.Row} (prime : p.Prime) (odd : Odd p) (cop : m.Coprime p)
      (width : widthOK G M I R (period p) l) (rule : Grid.Step G p l v w)
      (tail : Chain G M I B R (m*p) v) : Chain G M I B R m w

variable {G M I B q m : ℕ} {R : ℕ → ℕ} {v : Grid.Row}

def fibre [NeZero m] (h : q ∣ m) (a : ZMod q) (f : ZMod m → ℝ) :=
  average m (fun z => if pull h z = a then f z else 0)

def inverseAt (B : ℕ) (z : ZMod B) := 1 / (density B z + 0.03465)

def estimate (G M I m : ℕ) (v : Grid.Row) (z : ZMod m) :=
  Grid.value G v (gridX G M I m z)

theorem fibre_sum [NeZero m] [NeZero q] (h : q ∣ m) (f : ZMod m → ℝ) :
    ∑ a : ZMod q, fibre h a f = average m f := by
  unfold fibre average
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← mul_sum];simp

theorem fibre_self [NeZero q] (a : ZMod q) (f : ZMod q → ℝ) :
    fibre (dvd_refl q) a f = 1/(q:ℝ) * f a := by
  simp only [fibre,average,pull_self,mul_ite,mul_zero]
  simp

theorem Chain.convex (h : Chain G M I B R m v) : Grid.convex G v := by
  cases h with
  | last t => exact t.cv
  | step _ _ _ _ r _ => exact r.before

theorem Chain.fibre_bound [NeZero q] [NeZero B] (hg : 0 < G) (hM : 0 < M)
    (ho : Odd q) (hd : period q ∣ M) (hb : q ∣ B) (a : ZMod q)
    (hi : (mask M a).card = I) (hr : Loads (mask M a) M R)
    (h : Chain G M I B R m v) :
    ∀ [NeZero m], Odd m → ∀ hq : q ∣ m,
      fibre hb a (inverseAt B) ≤ fibre hq a (estimate G M I m v) := by
  induction h with
  | @last v ht =>
    intro _ hm hq
    apply avg_mono
    intro z
    by_cases hz : pull hb z = a
    · rw [ite_eq_left hz,ite_eq_left hz]
      have hx := gridX_le ho hm hb hM hd z (by rw [hz,hi] : (mask M (pull hb z)).card=I) G
      apply le_trans _ (ht.bound hg (gridX_nonneg _ _ _ _ _) hx)
      have hp := add_pos_of_pos_of_nonneg ht.pos
        (mul_nonneg ht.inc (gridX_nonneg G M I B z))
      apply one_div_le_one_div_of_le hp
      rw [add_comm (density B z)]
      exact add_le_add le_rfl (terminal_comparison hg hM I z)
    · rw [ite_eq_right hz,ite_eq_right hz]
  | @step m p l v w prime odd cop width rule tail ih =>
    intro _ hm hq
    let : Fact p.Prime := ⟨prime⟩
    apply (ih (hm.mul odd) (hq.trans (dvd_mul_right _ _))).trans
    rw [fibre,fibre,avg_crt cop]
    apply avg_mono
    intro x
    by_cases hx : pull hq x = a
    · simp only [pull_crt hq cop,hx,ite_true]
      exact scaled_step ho hm odd hq cop hg hM hd x (by rw [hx,hi]) (by rw [hx];exact hr)
        width rule
    · simp only [pull_crt hq cop,ite_eq_right hx,avg_const,le_refl]

def start (G I : ℕ) := if I=0 then 0 else G

theorem start_height [NeZero q] (ho : Odd q) (hM : 0 < M) (hd : period q ∣ M)
    (a : ZMod q) (hi : (mask M a).card = I) (G : ℕ) :
    gridX G M I q a = (start G I:ℝ) := by
  rw [gridX,mask_fraction ho hM hd,hi,start]
  split
  next he => simp [he,ratio]
  next he => exact ratio_scale G hM (Nat.pos_of_ne_zero he)

theorem Chain.initial [NeZero q] [NeZero B] (hg : 0 < G) (hM : 0 < M)
    (ho : Odd q) (hd : period q ∣ M) (hb : q ∣ B) (a : ZMod q)
    (hi : (mask M a).card = I) (hr : Loads (mask M a) M R)
    (h : Chain G M I B R q v) :
    fibre hb a (inverseAt B) ≤ 1/(q:ℝ)*v (start G I) := by
  have ht := h.fibre_bound hg hM ho hd hb a hi hr ho (dvd_refl _)
  rw [fibre_self,estimate,start_height ho hM hd a hi] at ht
  by_cases he : I = 0
  · simpa only [start,ite_eq_left he,Nat.cast_zero,Grid.value_zero hg h.convex] using ht
  · simpa only [start,ite_eq_right he,Grid.value_last hg h.convex] using ht

end K3.Seed
end
