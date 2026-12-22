import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.WindowRect
import Conjectures.Goldbach.RoughSemiprimeJointTenth.SmoothBox

/- HBLong -/
section

/-!
Adapted from the Goldbach-Proofs contributors' module
Conjectures.Goldbach.WeakChenLi2026S2SieveLower.LongFactors
(local alias Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.LongFactors),
goldbach-proofs 64cc7901a8629e7d3865e45143b165b6924d9e6c (Apache-2.0).
Adapted from logtrusoul's Conjectures.Goldbach.RoughSemiprimeJointTenth.LongFactors
in goldbach-proofs, commit 535756d182695a46dcc52db63def774131db933d (Apache-2.0).
For two wide factors the remaining four small leaves give a support bound
inside the range where the centered kernel is nonzero.
-/

/-! One or two long factors in the prime-power expansion. -/

section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace BB.Blocks
open Wang2.Pack (Weight assess save keep keep_ne clean clean_apply)
open BB.Pack (Ready)

variable {H k L q m : ℕ} {V : Weight}

lemma tau_bound [R6Large H] (s : R6Slow H k 1) (hm : 0 < m) (hh : m ≤ H) :
    R6Up H (m.divisors.card:ℝ) r6ι := by
  have hH : R6Up H H 1 := ⟨by positivity,by simp⟩
  exact (s.tau H (hH.raise (by norm_num))).of_le (by positivity)
    (by exact_mod_cast r3Tau_bound hm hh)

lemma Tame.power [R6Large H] (s : R6Slow H k 1) (h : Tame H 5 4 V) (hm : 0 < m)
    (hh : m ≤ H) : R6Up H |V m| (10*r6ι) :=
  (((s.log.power 5).times ((tau_bound s hm hh).power 4)).raise
    (by norm_num [r6ι])).of_le (abs_nonneg _) (h _ (mem_Ioc.mpr ⟨hm,hh⟩))

lemma height_bound [R6Large H] (s : R6Slow H k 1) (hm : 0 < m) (hh : m ≤ H) :
    R6Up H (JointTenth.Box.height m) (r6ι+r6ι) :=
  (r6_unit H).plus (s.log.of_le (Real.log_natCast_nonneg _)
    (Real.log_le_log (by positivity) (by exact_mod_cast hh))) (by norm_num [r6ι]) le_rfl

def simpleCost (H L : ℕ) := JointTenth.Box.height H*((L.divisors.card:ℝ)*4)
def pairCost (H L q : ℕ) := JointTenth.Box.height H*(JointTenth.Box.height H*JointTenth.Box.gap L q)

lemma simple_charge [R6Large H] (s : R6Slow H k 1) (hL : 0 < L) (hl : L ≤ H) :
    R6Up H (simpleCost H L) (5*r6ι) :=
  ((height_bound s (hL.trans_le hl) le_rfl).times
    ((tau_bound s hL hl).times (r6_cst (by norm_num) (by norm_num)))).raise
      (by norm_num [r6ι])

lemma pair_charge [R6Large H] (s : R6Slow H k 1) (hL : 0 < L) (hl : L ≤ H)
    (hq : 0 < q) (hq' : q ≤ H) (hcap : R6Up H q (0.595)) :
    R6Up H (pairCost H L q) (29754/100000) := by
  have he := height_bound s (hL.trans_le hl) le_rfl
  have hs := (tau_bound s hq hq').times hcap.root
  have h₂ := r6_cst (H:=H) (show (0:ℝ) ≤ 2 by norm_num) (by norm_num)
  have hh := (h₂.times (tau_bound s hq hq')).times (height_bound s hq hq')
  have ht := tau_bound s hL hl
  have hv := (h₂.times hs).times (hh.power 2)
  exact (he.times (he.times (ht.times (ht.times hv)))).raise (by norm_num [r6ι])

lemma sum_up [R6Large H] {S : Finset ℕ} {A B : ℝ} {f : ℕ → ℝ}
    (hc : R6Up H S.card A) (hf : ∀ i ∈ S, R6Up H |f i| B) :
    R6Up H |∑ i ∈ S, f i| (A+B) := by
  refine (hc.times (r6_exact H B)).of_le (abs_nonneg _) ?_
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i hi => (hf i hi).le).trans_eq
    (by simp only [sum_const,nsmul_eq_mul]))

lemma mass_card {S : Finset ℕ} {A : ℝ} (hS : ∀ i ∈ S, 0 < i ∧ R6Up H i A) :
    R6Up H S.card A := by
  refine ⟨by positivity,le_trans ?_ (Nat.floor_le (by positivity))⟩
  have hs : S ⊆ Ioc 0 ⌊(H:ℝ)^A⌋₊ :=
    fun i hi => mem_Ioc.mpr ⟨(hS _ hi).1,Nat.le_floor (hS _ hi).2.le⟩
  exact_mod_cast (card_le_card hs).trans_eq (by simp)

end BB.Blocks

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace BB.Blocks
open Wang2.Pack (Weight assess save keep keep_ne clean clean_apply)
open BB.Pack (Ready)

variable {H k J L q m a : ℕ} {V w F : Weight}

def Tractable (H L : ℕ) (F : Weight) : Prop :=
  ∀ q : ℕ, 0 < q → q ≤ H → L.Coprime q → R6Up H q (0.595) →
    R6Up H |hbCentered L q F| (4046/10000)

lemma tractable_cost [R6Large (2^k)] (s : R6Slow (2^k) k 1) (hw : Ready k L J w)
    (ht : Tractable (2^k) L F) :
    R6Up (2^k) |action (2^k) L w F| (9997/10000) := by
  let H := (2^k:ℕ)
  let S := (Icc 1 H).filter fun d => w d ≠ 0
  let f (d : ℕ) := w d * hbCentered L d F
  have he : action H L w F = ∑ d ∈ S, f d := by
    symm
    refine sum_subset (filter_subset _ _) (fun d hd h => ?_)
    exact mul_eq_zero_of_left (not_not.mp (fun h' => h (mem_filter.mpr ⟨hd,h'⟩))) _
  rw [he]
  have hs : R6Up H S.card (0.595) :=
    mass_card (fun i hi => ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,hw.level i (mem_filter.mp hi).2⟩)
  have hf (i : ℕ) (hi : i ∈ S) : R6Up H |f i| (r6ι+4046/10000) := by
    obtain ⟨he,hn⟩ := mem_filter.mp hi
    obtain ⟨hl,hh⟩ := mem_Icc.mp he
    unfold f;rw [abs_mul]
    exact ((tau_bound s hl hh).of_le (abs_nonneg _) (by simpa using hw.small i)).times
      (ht i hl hh (hw.unit _ hn) (hw.level _ hn))
  exact (sum_up hs hf).raise (by norm_num [r6ι])

theorem saves (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L J : ℕ, ∀ w F : Weight, Ready k L J w → Tractable H L F →
        |action H L w F| ≤ save H a := by
  filter_upwards [dyadic.eventually r6_large,r6_slow 1,logs.eventually_ge_atTop 1,
    casting.eventually (abl_eventually_logPower_mul_le_rpow a (C:=1)
      (by norm_num) (η:=1/10000) (by norm_num))] with k hh hs hl hp H L J w F hw ht
  have : R6Large H := hh
  have he : 0 < Real.log H := zero_lt_one.trans_le hl
  have hv : R6Up H (Real.log H ^ a) (1/10000) := ⟨by positivity, by simpa only [one_mul] using hp⟩
  exact (le_div_iff₀ (by positivity)).mpr
    ((((tractable_cost hs hw ht).times hv).raise (b:=1) (by norm_num)).le.trans_eq
      (Real.rpow_one _))

lemma counted [R6Large H] {A B T : ℝ} {f : ℕ → ℝ} {S : Finset ℕ}
    (s : R6Slow H k 1) (hv : Tame H 5 4 V)
    (hs : ∀ v ∈ S, v ∈ Ioc 0 H)
    (hn : ∀ v ∈ S, V v ≠ 0 → f v ≠ 0 → R6Up H v A)
    (hf : ∀ v ∈ S, |f v| ≤ T) (ht : R6Up H T B) (hab : A+(10*r6ι+B) ≤ 4046/10000) :
    R6Up H |∑ v ∈ S, V v*f v| (4046/10000) := by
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

end BB.Blocks

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace BB.Blocks
open Wang2.Pack (Weight assess save keep keep_ne clean clean_apply)
open BB.Pack (Ready)

variable {k H L a b c d n i W : ℕ} {X Y V : Weight}

def smooth (L a b : ℕ) (A : Weight) := cut a b (clean L A)

lemma smooth_eval (L a b : ℕ) (A : Weight) (n : ℕ) :
    smooth L a b A n =
      if n ∈ Ioc a b then A n*JointTenth.Box.gate L n else 0 := by
  rw [smooth,cut_apply,clean_apply,JointTenth.Box.gate]
  simp only [Nat.coprime_comm (n:=L)]
  split_ifs <;> simp_all

lemma interval_inter (a b c d : ℕ) :
    Ioc a b ∩ Ioc c d = Ioc (max a c) (min b d) := by
  ext; simp only [mem_inter,mem_Ioc,max_lt_iff,le_min_iff]; tauto

lemma cut_cut (a b c d : ℕ) (F : Weight) :
    cut a b (cut c d F) = cut (max a c) (min b d) F := by
  ext n
  simp only [cut_apply,← interval_inter,mem_inter]
  split_ifs <;> tauto

lemma smooth_unit (L a b : ℕ) (A : Weight) : Wang2.Pack.Unit L (smooth L a b A) :=
  fun n hn => Wang2.Pack.clean_unit L A n (cut_mem hn).2

lemma smooth_shift (_h : 0 < i) (a b c d : ℕ) (A : Weight) :
    cut (a/i) (b/i) (smooth L c d A) =
      smooth L (max (a/i) c) (min (b/i) d) A :=
  cut_cut _ _ _ _ _

lemma unit_kept (h : Wang2.Pack.Unit L X) (p : ℕ → Prop) : Wang2.Pack.Unit L (keep p X) :=
  fun n hn => h n (keep_ne hn).2

lemma full_sum (h : Site k L) (hu : Wang2.Pack.Unit L X)
    (hi : ∀ n, X n ≠ 0 → n < L) (q : ℕ) :
    hbCentered L q X = ∑ n ∈ Ioc 0 (2^k), X n * hbKernel L q n := by
  have hs : (Ico 1 L).filter Odd ⊆ Ioc 0 (2^k) := by
    intro n hn
    have hh := mem_Ico.mp (mem_filter.mp hn).1
    exact mem_Ioc.mpr ⟨hh.1,hh.2.le.trans h.high⟩
  refine sum_subset hs fun n hn he => ?_
  have hz : X n = 0 := not_not.mp (fun hv =>
    he (mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ioc.mp hn).1,hi n hv⟩,hu.odd h.even n hv⟩))
  rw [hz,zero_mul]

lemma unroll (hb : b ≤ H) (V X : Weight) (g : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 H, cut a b (X*V) n * g n) =
      ∑ v ∈ Ioc 0 H, V v * ∑ x ∈ Ioc (a/v) (b/v), X x * g (v*x) := by
  let f (n : ℕ) := if n ∈ Ioc a b then g n else 0
  have hf (n : ℕ) (hn : H < n) : f n = 0 := by simp [f,mem_Ioc,not_le.mpr (hb.trans_lt hn)]
  rw [mul_comm X V]
  calc
    _ = ∑ n ∈ Ioc 0 H, (V*X) n * f n :=
      sum_congr rfl fun n _ => by rw [cut_apply];unfold f;split <;> ring
    _ = _ := by
      rw [hb_unfold H V X f hf]
      refine sum_congr rfl fun v hv => ?_
      have hp := (mem_Ioc.mp hv).1
      have he : (Ioc 0 H).filter (fun x => v*x ∈ Ioc a b) = Ioc (a/v) (b/v) := by
        ext x
        rw [mem_filter,← shift_iff hp,and_iff_right_iff_imp]
        intro hx
        exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hx).1,
          (mem_Ioc.mp hx).2.trans ((Nat.div_le_self b v).trans hb)⟩
      simp only [f,mul_ite,mul_zero,← sum_filter,he,mul_assoc,mul_sum]

lemma unroll_smooth (hb : b ≤ H) (A V : Weight) (g : ℕ → ℝ) (c d L : ℕ) :
    (∑ n ∈ Ioc 0 H, cut a b (smooth L c d A * V) n * g n) =
      ∑ v ∈ Ioc 0 H, V v * ∑ x ∈ Ioc (max (a/v) c) (min (b/v) d),
        A x * (JointTenth.Box.gate L x * g (v*x)) := by
  rw [unroll hb]
  refine sum_congr rfl fun v _ => ?_
  rw [← interval_inter,← filter_mem_eq_inter]
  simp only [smooth_eval,ite_mul,zero_mul,sum_filter,mul_assoc]

end BB.Blocks

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace BB.Blocks
open Wang2.Pack (Weight assess save keep keep_ne clean clean_apply)
open BB.Pack (Ready)

variable {k H q L a b c d n i W : ℕ} {A B X Y V : Weight}

lemma core_inside (L : ℕ) (F : Weight) (n : ℕ) (h : core L F n ≠ 0) : n < L := by
  have := core_mem.mp (cut_mem h).1
  omega

lemma hi_lt (h : 0 < L) : hi L < L := by unfold hi;omega

theorem linear_term [R6Large (2^k)] (s : R6Slow (2^k) k 1) (h : Site k L)
    (ha : R3Increasing A) (hv : Tame (2^k) 5 4 V) (hu : Wang2.Pack.Unit L V)
    (hc : Wang2.Pack.Capped (2^k) (125/1000) V) (a b : ℕ) :
    Tractable (2^k) L (core L (smooth L a b A * V)) := by
  intro q hq _ hL _
  have ht := (hi_lt h.pos).le.trans h.high
  rw [full_sum (X:=core L (smooth L a b A * V)) h (unit_kept ((smooth_unit L a b A).times hu) (fun n => n ∈ Ioc (lo L) (hi L))) (core_inside L (smooth L a b A * V)),core,unroll_smooth ht]
  refine counted s hv (fun _ h => h) (fun v _ hn _ => hc v hn) ?_
    (simple_charge s h.pos h.high) (by norm_num [r6ι])
  intro v _
  exact JointTenth.Box.single h.pos hq hL v _ _
    ((min_le_left ..).trans ((Nat.div_le_self ..).trans ht)) ha

lemma flat_product (h : Site k L) (hu : Wang2.Pack.Unit L (X*Y))
    (hi : ∀ x y, X x ≠ 0 → Y y ≠ 0 → x*y < L) (q : ℕ) :
    hbCentered L q (X*Y) =
      ∑ x ∈ Ioc 0 (2^k), X x * ∑ y ∈ Ioc 0 (2^k), Y y * hbKernel L q (x*y) := by
  have hin (n : ℕ) (hn : (X*Y) n ≠ 0) : n < L := by
    obtain ⟨x,y,rfl,hx,hy⟩ := Wang2.Pack.mul_item hn
    exact hi x y hx hy
  let g (n : ℕ) := if n < L then hbKernel L q n else 0
  have hg (n : ℕ) (hn : 2^k < n) : g n = 0 := by
    simp [g,not_lt.mpr (h.high.trans hn.le)]
  rw [full_sum h hu hin]
  calc
    _ = ∑ n ∈ Ioc 0 (2^k), (X*Y) n * g n := by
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

lemma outer_smooth (hb : b ≤ H) (L : ℕ) (A : Weight) (g : ℕ → ℝ) :
    (∑ x ∈ Ioc 0 H, smooth L a b A x * g x) =
      ∑ x ∈ Ioc a b, A x * (JointTenth.Box.gate L x * g x) := by
  have hs : Ioc a b ⊆ Ioc 0 H := Ioc_subset_Ioc (Nat.zero_le _) hb
  rw [← sum_subset hs]
  · exact sum_congr rfl fun x hx => by rw [smooth_eval,ite_eq_left hx,mul_assoc]
  · exact fun x _ hx => by simp [smooth_eval,hx]

end BB.Blocks

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace BB.Blocks
open Wang2.Pack (Weight assess save keep keep_ne clean clean_apply)
open BB.Pack (Ready)

variable {k H q L a b c d P Q n i W v : ℕ} {A B X Y V : Weight}

/-- The logarithms and unit indicators remain at the original two factors. -/
def rect (L q a b c d P Q : ℕ) (A B : Weight) (v : ℕ) : ℝ :=
  ∑ x ∈ Ioc a b, A x * (JointTenth.Box.gate L x *
    ∑ y ∈ Ioc (max (P/v) c) (min (Q/v) d),
      B y * (JointTenth.Box.gate L y * hbKernel L q (v*(x*y))))

lemma rect_sum (h : Site k L) (hu : Wang2.Pack.Unit L V) (hb : b ≤ 2^k) (hQ : Q ≤ 2^k)
    (hcap : b*Q < L) (a c d P q : ℕ) (A B : Weight) :
    hbCentered L q (smooth L a b A * cut P Q (smooth L c d B * V)) =
      ∑ v ∈ Ioc 0 (2^k), V v * rect L q a b c d P Q A B v := by
  have hc := (smooth_unit L a b A).times
    (unit_kept ((smooth_unit L c d B).times hu) (fun n => n ∈ Ioc P Q))
  have he (x y : ℕ) (hx : smooth L a b A x ≠ 0)
      (hy : cut P Q (smooth L c d B * V) y ≠ 0) : x*y < L :=
    (Nat.mul_le_mul (mem_Ioc.mp (cut_mem hx).1).2 (mem_Ioc.mp (cut_mem hy).1).2).trans_lt hcap
  rw [flat_product (X:=smooth L a b A) (Y:=cut P Q (smooth L c d B * V)) h hc he,outer_smooth hb]
  simp_rw [fun x => unroll_smooth (a:=P) hQ B V (fun y => hbKernel L q (x*y)) c d L]
  simp only [rect,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [show x*(u*y) = u*(x*y) by ring]
  ring

def top : ℝ := 404/1000
def high (H : ℕ) := ⌊(H:ℝ)^top⌋₊

/-- When no middle leaf is present, the product of four remaining leaves
is either small or contains another wide factor. -/
def ShortRest (H : ℕ) (V : Weight) : Prop :=
  ∀ v : ℕ, V v ≠ 0 → v ≤ high H → R6Up H v (100/1000)

lemma leftover [R6Large H] {x y : ℕ} (hx : high H < x) (hy : high H < y)
    (h : v*(x*y) ≤ H) : R6Up H v (192/1000) := by
  have ha := (Nat.floor_lt (by positivity : 0 ≤ (H:ℝ)^top)).mp hx
  have hb := (Nat.floor_lt (by positivity : 0 ≤ (H:ℝ)^top)).mp hy
  have hh : (H:ℝ)^(top+top) ≤ ((x*y:ℕ):ℝ) := by
    rw [Real.rpow_add r6_pos,Nat.cast_mul]
    exact mul_le_mul ha.le hb.le (by positivity) (by positivity)
  have hc : R6Up H H 1 := ⟨by positivity,by simp⟩
  have hp := (Real.rpow_pos_of_pos (r6_pos (H:=H)) (top+top)).trans_le hh
  refine ((hc.over hh).raise (b:=192/1000) (by norm_num [top])).of_le (by positivity) ?_
  rw [le_div_iff₀ hp]
  exact_mod_cast h

lemma rect_left [R6Large H] (ha : high H ≤ a) (hc : high H ≤ c) (hq : b*Q ≤ H)
    (hv : 0 < v) (hne : rect L q a b c d P Q A B v ≠ 0) : R6Up H v (192/1000) := by
  obtain ⟨x,hx,hx'⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨y,hy,_⟩ := exists_ne_zero_of_sum_ne_zero
    (right_ne_zero_of_mul (right_ne_zero_of_mul hx'))
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_Ioc.mp hy
  refine leftover (ha.trans_lt hx₁) (hc.trans_lt (lt_of_le_of_lt (le_max_right ..) hy₁)) ?_
  have h' := (Nat.le_div_iff_mul_le hv).mp (hy₂.trans (min_le_left ..))
  rw [show v*(x*y) = x*(y*v) by ring]
  exact (Nat.mul_le_mul hx₂ h').trans hq

theorem pair_term [R6Large (2^k)] (s : R6Slow (2^k) k 1) (h : Site k L)
    (ha : R3Increasing A) (hb : R3Increasing B)
    (hv : Tame (2^k) 5 4 V) (hu : Wang2.Pack.Unit L V)
    (htail : ShortRest (2^k) V)
    (h₁ : high (2^k) ≤ a) (h₂ : high (2^k) ≤ c) (h₃ : b ≤ 2^k)
    (hQ : Q ≤ 2^k) (ht : b*Q < L) (d P : ℕ) :
    Tractable (2^k) L (smooth L a b A * cut P Q (smooth L c d B * V)) := by
  intro q hq hq' hL hcap
  rw [rect_sum h hu h₃ hQ ht]
  refine counted s hv (fun _ h => h) (fun v h' hn hf =>
    htail v hn (Nat.le_floor ((rect_left h₁ h₂ (ht.le.trans h.high)
      (mem_Ioc.mp h').1 hf).raise (b:=top) (by norm_num [top])).le)) ?_
    (pair_charge s h.pos h.high hq hq' hcap) (by norm_num [r6ι])
  exact fun v _ => JointTenth.Box.double h.pos hq hL v _ _ _ _ h₃
    ((min_le_left ..).trans ((Nat.div_le_self ..).trans hQ)) ha hb

end BB.Blocks

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace BB.Blocks
open Wang2.Pack (Weight assess save keep keep_ne clean clean_apply)
open BB.Pack (Ready)

variable {k H L J W i a b c d n q : ℕ} {w A B V X Y : Weight}

def big (H L : ℕ) := smooth L (high H) H

lemma window_smooth (hH : 1 < H) (W i L a b : ℕ) (A : Weight) :
    window H W i (smooth L a b A) =
      smooth L (max (r3Left (r3Base H W i)) a) (min (r3Right H W i) b) A := by
  have he : window H W i = cut (r3Left (r3Base H W i)) (r3Right H W i) := by
    rw [window,cut,r3_fiber_Ioc hH]
  rw [he,smooth,cut_cut];rfl

lemma active_pair [R6Large (2^k)] (h : Site k L) (s : R6Slow (2^k) k 1)
    (ha : R3Increasing A) (hb : R3Increasing B)
    (hv : Tame (2^k) 5 4 V) (hu : Wang2.Pack.Unit L V) (htail : ShortRest (2^k) V) (W i : ℕ) :
    Tractable (2^k) L (piece (2^k) W i 0 (2^k) L (big (2^k) L A) (big (2^k) L B) V) := by
  let r := r3Right (2^k) W i
  rw [piece,cell,big,window_smooth h.scale,shift,shift,show smooth L (high (2^k)) (2^k) B = cut (high (2^k)) (2^k) (clean L B) from rfl,cut_cut]
  have hQ : hi L / r ≤ 2^k := (Nat.div_le_self ..).trans ((hi_lt h.pos).le.trans h.high)
  have hh : min r (2^k) * (hi L / r) < L :=
    ((Nat.mul_le_mul_right _ (min_le_left ..)).trans
      (Nat.mul_div_le (hi L) r)).trans_lt (hi_lt h.pos)
  exact pair_term s h ha hb hv hu htail (le_max_right ..) (le_max_right ..) (min_le_right ..) hQ hh _ _

lemma cut_full_congr (h : L ≤ H) (w X Y : Weight) :
    probe H L w (cut 0 H X * Y) = probe H L w (X*Y) := by
  apply action_congr
  intro n hn
  simp only [core,cut_apply]
  congr 1
  refine mul_congr fun d hd => ?_
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have he := (Nat.le_of_dvd hl (Nat.dvd_of_mem_divisors hd)).trans (hu.le.trans h)
  exact (cut_apply.trans (ite_eq_left (mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,he⟩)))

theorem wide_saving (p : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L J, Site k L → ∀ w : Weight, Ready k L J w →
      ∀ A B V : Weight, R3Increasing A → R3Increasing B →
      Tame H 1 0 A → Tame H 1 0 B → Tame H 5 4 V → Wang2.Pack.Unit L V →
      ShortRest H V → |probe H L w (big H L A * big H L B * V)| ≤ save H p := by
  filter_upwards [dyadic.eventually r6_large,r6_slow 1,site_mesh p,saves (pay p)]
    with k hh hs hm he H L J h w hw A B V ha hb hx hy hv hu htail
  have : R6Large H := hh
  rw [← cut_full_congr h.high]
  refine use_cells h hw hm (Or.inl rfl) (large_edge (by omega))
    ((hx.kept _).kept _) ((hy.kept _).kept _) hv ?_
  intro i
  exact he L J w _ hw (active_pair h hs ha hb hv hu htail _ i)

theorem single_saving (p : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L J, Site k L → ∀ w : Weight, Ready k L J w →
      ∀ A V : Weight, R3Increasing A → Tame H 5 4 V → Wang2.Pack.Unit L V →
      Wang2.Pack.Capped H (125/1000) V → ∀ a b : ℕ,
      |probe H L w (smooth L a b A * V)| ≤ save H p := by
  filter_upwards [dyadic.eventually r6_large,r6_slow 1,saves p]
    with k hh hs he H L J h w hw A V ha hv hu hc a b
  have : R6Large H := hh
  exact he L J w _ hw (linear_term hs h ha hv hu hc a b)

end BB.Blocks

end
end

end
