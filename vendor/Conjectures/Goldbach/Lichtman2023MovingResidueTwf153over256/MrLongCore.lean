import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMeshCore
import Conjectures.Goldbach.RoughSemiprimeJointTenth.SmoothBox

/- Local change for Appendix A. Keep the rectangle estimates for arbitrary reduced targets.
The sum over the moduli and the treatment of fixed classes are proved separately. -/

/-!
Adapted from Goldbach-Proofs contributors' modules
PortWangSieveSbbSameBandPairLowerPremise.HBLong and
RoughSemiprimeJointTenth.SmoothBox, Apache-2.0.
Adapted from the Goldbach-Proofs contributors' module
Conjectures.Goldbach.WeakChenLi2026S2SieveLower.LongFactors
(local alias Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.LongFactors),
goldbach-proofs 64cc7901a8629e7d3865e45143b165b6924d9e6c (Apache-2.0).
Adapted from logtrusoul's Conjectures.Goldbach.RoughSemiprimeJointTenth.LongFactors
in goldbach-proofs, commit 535756d182695a46dcc52db63def774131db933d (Apache-2.0).

We keep the representative J of the signed residue separate from the
coprimality gate W. A divisor of W need not be coprime to the modulus.
-/

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
open Wang2.Pack (Weight save clean)
open BB.Blocks (cut cut_mem smooth smooth_unit unit_kept unroll_smooth outer_smooth
  Tame tau_bound height_bound pairCost simpleCost sum_up mass_card dyadic logs casting)
namespace MR
namespace Long

section
open JointTenth.Box (gate mask plain_one plain_pair error parts height gap error_nn height_pos)
variable {W J H q : ℕ} {A B : Weight}

theorem clean_one (h : 0 < W) (hq : 0 < q) (hJ : J.Coprime q) (u a b : ℕ) :
    |∑ x ∈ Ioc a b, gate W x * hbKernel J q (u*x)| ≤ (W.divisors.card:ℝ)*4 := by
  apply mask h
  intro d i j
  simp only [← mul_assoc]
  exact plain_one hq hJ _ _ _

theorem clean_pair (h : 0 < W) (hq : 0 < q) (hJ : J.Coprime q)
    (u a b c e : ℕ) :
    |∑ x ∈ Ioc a b, gate W x * ∑ y ∈ Ioc c e, gate W y * hbKernel J q (u*(x*y))| ≤
      (W.divisors.card:ℝ)*((W.divisors.card:ℝ)*error q) := by
  apply mask h
  intro d i j
  rw [sum_comm]
  simp only [← mul_sum]
  apply mask h
  intro t v w
  rw [sum_comm]
  simp only [show ∀ x y : ℕ, u*(d*x*(t*y)) = (u*d*t)*(x*y) from fun _ _ => by ring]
  exact plain_pair hq hJ _ _ _ _ _

theorem single (h : 0 < W) (hq : 0 < q) (hJ : J.Coprime q) (u a b : ℕ)
    (hb : b ≤ H) (ha : R3Increasing A) :
    |∑ x ∈ Ioc a b, A x * (gate W x * hbKernel J q (u*x))| ≤ height H*((W.divisors.card:ℝ)*4) :=
  parts hb ha (by positivity) _ (clean_one h hq hJ u)

theorem double (h : 0 < W) (hq : 0 < q) (hJ : J.Coprime q)
    (u a b c d : ℕ) (hb : b ≤ H) (hd : d ≤ H) (ha : R3Increasing A) (hc : R3Increasing B) :
    |∑ x ∈ Ioc a b, A x * (gate W x *
      ∑ y ∈ Ioc c d, B y * (gate W y * hbKernel J q (u*(x*y))))| ≤
      height H*(height H*gap W q) := by
  have hg : 0 ≤ gap W q := by have := error_nn q; unfold gap;positivity
  apply parts hb ha (mul_nonneg (height_pos _).le hg)
  intro i j
  simp only [mul_sum]
  rw [sum_comm]
  have he (x y : ℕ) : gate W x * (B y * (gate W y * hbKernel J q (u*(x*y)))) =
      B y * (gate W x * (gate W y * hbKernel J q (u*(x*y)))) := mul_left_comm ..
  simp_rw [he,← mul_sum]
  apply parts hd hc hg
  intro s t
  rw [sum_comm]
  simpa only [gap,mul_sum] using clean_pair h hq hJ u i j s t

end

variable {H k q a b c d P Q v : ℕ} {ε : ℝ} {z : Shell} {A B V X Y F : Weight}

lemma gate_pos (h : Site ε H z) : 0 < z.W :=
  Nat.mul_pos (by decide) (Int.natAbs_pos.mpr h.ne)

lemma gate_charge [R6Large H] (s : R6Slow H k 1) (h : Site ε H z) :
    R6Up H (z.W.divisors.card:ℝ) r6ι := by
  have hw : R6Up H z.W 2 := ⟨by positivity, by rw [Real.rpow_two]; exact_mod_cast h.gate⟩
  exact (s.tau z.W (hw.raise (by norm_num))).of_le (by positivity)
    (by exact_mod_cast r3Tau_bound (gate_pos h) le_rfl)

lemma simple_charge [R6Large H] (s : R6Slow H k 1) (h : Site ε H z) :
    R6Up H (simpleCost H z.W) (5*r6ι) :=
  ((height_bound s (by have := h.big; omega) le_rfl).times
    ((gate_charge s h).times (r6_cst (by norm_num) (by norm_num)))).raise
      (by norm_num [r6ι])

lemma pair_charge [R6Large H] (s : R6Slow H k 1) (h : Site ε H z)
    (hq : 0 < q) (hq' : q ≤ H) (hcap : R6Up H q (0.598)) :
    R6Up H (pairCost H z.W q) (29904/100000) := by
  have he := height_bound s (m := H) (by have := h.big; omega) le_rfl
  have hs := (tau_bound s hq hq').times hcap.root
  have h₂ := r6_cst (H:=H) (show (0:ℝ) ≤ 2 by norm_num) (by norm_num)
  have hh := (h₂.times (tau_bound s hq hq')).times (height_bound s hq hq')
  have ht := gate_charge s h
  have hv := (h₂.times hs).times (hh.power 2)
  exact (he.times (he.times (ht.times (ht.times hv)))).raise (by norm_num [r6ι])

lemma counted [R6Large H] {A B T : ℝ} {f : ℕ → ℝ} {S : Finset ℕ}
    (s : R6Slow H k 1) (hv : Tame H 5 4 V)
    (hs : ∀ v ∈ S, v ∈ Ioc 0 H)
    (hn : ∀ v ∈ S, V v ≠ 0 → f v ≠ 0 → R6Up H v A)
    (hf : ∀ v ∈ S, |f v| ≤ T) (ht : R6Up H T B) (hab : A+(10*r6ι+B) ≤ 401/1000) :
    R6Up H |∑ v ∈ S, V v*f v| (401/1000) := by
  let U := S.filter (fun v => V v*f v ≠ 0)
  have he : (∑ v ∈ U, V v*f v) = ∑ v ∈ S, V v*f v :=
    sum_subset (filter_subset _ _) fun v h h' =>
      (not_not.mp fun hn => h' (mem_filter.mpr ⟨h,hn⟩))
  rw [← he]
  have hh (v : ℕ) (h : v ∈ U) : 0 < v ∧ R6Up H v A :=
    ⟨(mem_Ioc.mp (hs _ (mem_filter.mp h).1)).1,hn _ (mem_filter.mp h).1 (left_ne_zero_of_mul (mem_filter.mp h).2)
      (right_ne_zero_of_mul (mem_filter.mp h).2)⟩
  refine R6Up.raise (sum_up (mass_card hh) ?_) hab
  intro v h
  have hm := (mem_filter.mp h).1
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (hs _ hm)
  rw [abs_mul]
  exact (Tame.power s hv h₁ h₂).times (ht.of_le (abs_nonneg _) (hf v hm))

def Tractable (H : ℕ) (z : Shell) (F : Weight) : Prop :=
  ∀ J q : ℕ, 0 < q → q ≤ H → J.Coprime q → R6Up H q 0.598 →
    R6Up H |centered H J q F| (401/1000)

lemma mod_size (h : Site ε H z) (hq : q ∈ mods H z) :
    0 < q ∧ q ≤ H ∧ z.J.Coprime q ∧ R6Up H q 0.598 := by
  obtain ⟨hm, hu⟩ := mem_filter.mp hq
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hm
  have hpos : 0 < q := (Nat.zero_le _).trans_lt hlo
  have hD : (q : ℝ) ≤ z.D :=
    (Nat.cast_le.mpr hhi).trans (Nat.floor_le (zero_le_one.trans h.level))
  have hH : q ≤ H := Nat.cast_le.mp (hD.trans h.le)
  have hpow : q ≤ H^10 := hH.trans (Nat.le_self_pow (by decide) _)
  exact ⟨hpos,hH,(h.unit q hpos hpow).mpr hu.symm,by positivity,hD.trans h.cap⟩

lemma full_sum (hu : Wang2.Pack.Unit z.W X)
    (hi : ∀ n, X n ≠ 0 → n < H) (q : ℕ) :
    centered H z.J q X = ∑ n ∈ Ioc 0 H, X n * hbKernel z.J q n := by
  have hs : (Ico 1 H).filter Odd ⊆ Ioc 0 H := by
    intro n hn
    have hh := mem_Ico.mp (mem_filter.mp hn).1
    exact mem_Ioc.mpr ⟨hh.1,hh.2.le⟩
  have he : Even z.W := even_two_mul _
  refine sum_subset hs fun n hn hne => ?_
  have hz : X n = 0 := not_not.mp (fun hv =>
    hne (mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ioc.mp hn).1,hi n hv⟩,hu.odd he n hv⟩))
  rw [hz,zero_mul]

theorem linear_term [R6Large H] (s : R6Slow H k 1) (h : Site ε H z)
    (ha : R3Increasing A) (hv : Tame H 5 4 V) (hu : Wang2.Pack.Unit z.W V)
    (hc : Wang2.Pack.Capped H (125/1000) V) (a b : ℕ) :
    Tractable H z (cut z.lo z.hi (smooth z.W a b A * V)) := by
  intro J q hq _ hj _
  have ht : z.hi < H := by have := h.high; have := h.big; omega
  have hi (n : ℕ) (hn : cut z.lo z.hi (smooth z.W a b A * V) n ≠ 0) : n < H :=
    (mem_Ioc.mp (cut_mem hn).1).2.trans_lt ht
  have hg : Wang2.Pack.Unit z.W (cut z.lo z.hi (smooth z.W a b A * V)) :=
    unit_kept ((smooth_unit z.W a b A).times hu) _
  rw [full_sum (z:={z with J:=J}) hg hi,unroll_smooth ht.le]
  refine counted s hv (fun _ h => h) (fun v _ hn _ => hc v hn) ?_
    (simple_charge s h) (by norm_num [r6ι])
  intro v _
  exact single (gate_pos h) hq hj v _ _
    ((min_le_left ..).trans ((Nat.div_le_self ..).trans ht.le)) ha


lemma flat_product (hu : Wang2.Pack.Unit z.W (X*Y))
    (hi : ∀ x y, X x ≠ 0 → Y y ≠ 0 → x*y < H) (q : ℕ) :
    centered H z.J q (X*Y) =
      ∑ x ∈ Ioc 0 H, X x * ∑ y ∈ Ioc 0 H, Y y * hbKernel z.J q (x*y) := by
  have hin (n : ℕ) (hn : (X*Y) n ≠ 0) : n < H := by
    obtain ⟨x,y,rfl,hx,hy⟩ := Wang2.Pack.mul_item hn
    exact hi x y hx hy
  let g (n : ℕ) := if n < H then hbKernel z.J q n else 0
  have hg (n : ℕ) (hn : H < n) : g n = 0 := by
    simp [g,not_lt.mpr hn.le]
  rw [full_sum hu hin]
  calc
    _ = ∑ n ∈ Ioc 0 H, (X*Y) n * g n := by
      refine sum_congr rfl fun n _ => ?_
      by_cases hz : (X*Y) n = 0
      · rw [hz,zero_mul,zero_mul]
      rw [show g n = _ from ite_eq_left (hin n hz)]
    _ = _ := by
      rw [hb_unfold _ _ _ _ hg]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      by_cases hx : X x = 0
      · simp [hx]
      by_cases hy : Y y = 0
      · simp [hy]
      simp only [g,ite_eq_left (hi _ _ hx hy),mul_assoc]

/-- The logarithms and the coprimality gates stay on both original factors. -/
def rect (z : Shell) (q a b c d P Q : ℕ) (A B : Weight) (v : ℕ) : ℝ :=
  ∑ x ∈ Ioc a b, A x * (JointTenth.Box.gate z.W x *
    ∑ y ∈ Ioc (max (P/v) c) (min (Q/v) d),
      B y * (JointTenth.Box.gate z.W y * hbKernel z.J q (v*(x*y))))

lemma rect_sum (hu : Wang2.Pack.Unit z.W V) (hb : b ≤ H) (hQ : Q ≤ H)
    (hcap : b*Q < H) (a c d P q : ℕ) (A B : Weight) :
    centered H z.J q (smooth z.W a b A * cut P Q (smooth z.W c d B * V)) =
      ∑ v ∈ Ioc 0 H, V v * rect z q a b c d P Q A B v := by
  have hc := (smooth_unit z.W a b A).times
    (unit_kept ((smooth_unit z.W c d B).times hu) (fun n => n ∈ Ioc P Q))
  have he (x y : ℕ) (hx : smooth z.W a b A x ≠ 0)
      (hy : cut P Q (smooth z.W c d B * V) y ≠ 0) : x*y < H :=
    (Nat.mul_le_mul (mem_Ioc.mp (cut_mem hx).1).2 (mem_Ioc.mp (cut_mem hy).1).2).trans_lt hcap
  rw [flat_product (X:=smooth z.W a b A) (Y:=cut P Q (smooth z.W c d B * V)) hc he,outer_smooth hb]
  simp_rw [fun x => unroll_smooth (a:=P) hQ B V (fun y => hbKernel z.J q (x*y)) c d z.W]
  simp only [rect,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [show x*(u*y) = u*(x*y) by ring]
  ring

lemma leftover [R6Large H] {x y : ℕ} (hx : high H < x) (hy : high H < y)
    (h : v*(x*y) ≤ H) : R6Up H v (332/1000) := by
  have ha := (Nat.floor_lt (by positivity : 0 ≤ (H:ℝ)^top)).mp hx
  have hb := (Nat.floor_lt (by positivity : 0 ≤ (H:ℝ)^top)).mp hy
  have hh : (H:ℝ)^(top+top) ≤ ((x*y:ℕ):ℝ) := by
    rw [Real.rpow_add r6_pos,Nat.cast_mul]
    exact mul_le_mul ha.le hb.le (by positivity) (by positivity)
  have hc : R6Up H H 1 := ⟨by positivity,by simp⟩
  have hp := (Real.rpow_pos_of_pos (r6_pos (H:=H)) (top+top)).trans_le hh
  refine ((hc.over hh).raise (b:=332/1000) (by norm_num [top])).of_le (by positivity) ?_
  rw [le_div_iff₀ hp]
  exact_mod_cast h

lemma rect_left [R6Large H] (ha : high H ≤ a) (hc : high H ≤ c) (hq : b*Q ≤ H)
    (hv : 0 < v) (hne : rect z q a b c d P Q A B v ≠ 0) : R6Up H v (332/1000) := by
  obtain ⟨x,hx,hx'⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨y,hy,_⟩ := exists_ne_zero_of_sum_ne_zero
    (right_ne_zero_of_mul (right_ne_zero_of_mul hx'))
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_Ioc.mp hy
  refine leftover (ha.trans_lt hx₁) (hc.trans_lt (lt_of_le_of_lt (le_max_right ..) hy₁)) ?_
  have h' := (Nat.le_div_iff_mul_le hv).mp (hy₂.trans (min_le_left ..))
  rw [show v*(x*y) = x*(y*v) by ring]
  exact (Nat.mul_le_mul hx₂ h').trans hq

theorem pair_term [R6Large H] (s : R6Slow H k 1) (h : Site ε H z)
    (ha : R3Increasing A) (hb : R3Increasing B)
    (hv : Tame H 5 4 V) (hu : Wang2.Pack.Unit z.W V)
    (htail : ShortRest H V)
    (h₁ : high H ≤ a) (h₂ : high H ≤ c) (h₃ : b ≤ H)
    (hQ : Q ≤ H) (ht : b*Q < H) (d P : ℕ) :
    Tractable H z (smooth z.W a b A * cut P Q (smooth z.W c d B * V)) := by
  intro J q hq hq' hL hcap
  erw [rect_sum (z:={z with J:=J}) (q:=q) hu h₃ hQ ht]
  refine counted s hv (fun _ h => h) (fun v h' hn hf =>
    htail v hn (Nat.le_floor ((rect_left (z:={z with J:=J}) h₁ h₂ ht.le
      (mem_Ioc.mp h').1 hf).raise (b:=top) (by norm_num [top])).le)) ?_
    (pair_charge s h hq hq' hcap) (by norm_num [r6ι])
  exact fun v _ => double (gate_pos h) hq hL v _ _ _ _ h₃
    ((min_le_left ..).trans ((Nat.div_le_self ..).trans hQ)) ha hb

lemma active_pair [R6Large H] (h : Site ε H z) (s : R6Slow H k 1)
    (ha : R3Increasing A) (hb : R3Increasing B)
    (hv : Tame H 5 4 V) (hu : Wang2.Pack.Unit z.W V) (htail : ShortRest H V) (W i : ℕ) :
    Tractable H z (piece H W i 0 H z (big H z.W A) (big H z.W B) V) := by
  let r := r3Right H W i
  have hs : 1 < H := lt_of_lt_of_le (by decide) h.big
  have ht : z.hi < H := by have := h.high; omega
  rw [piece,BB.Blocks.cell,big,BB.Blocks.window_smooth hs,BB.Blocks.shift,BB.Blocks.shift,
    show smooth z.W (high H) H B = cut (high H) H (clean z.W B) from rfl,BB.Blocks.cut_cut]
  have hQ : z.hi / r ≤ H := (Nat.div_le_self ..).trans ht.le
  have hh : min r H * (z.hi / r) < H :=
    ((Nat.mul_le_mul_right _ (min_le_left ..)).trans (Nat.mul_div_le z.hi r)).trans_lt ht
  exact pair_term s h ha hb hv hu htail (le_max_right ..) (le_max_right ..)
    (min_le_right ..) hQ hh _ _

end Long

end MR
end
