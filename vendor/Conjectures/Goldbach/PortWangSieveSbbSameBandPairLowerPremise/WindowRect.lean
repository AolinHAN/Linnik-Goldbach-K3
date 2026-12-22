import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.PackExpansion

/- Window -/
section

/-!
Adapted from Conjectures.Goldbach.RoughSemiprimeJointTenth.SparseWindows in
goldbach-proofs 535756d182695a46dcc52db63def774131db933d (Apache 2.0).
Adapted also from WeakChenLi2026S2SieveLower.SparseWindows, Goldbach-Proofs
64cc7901a8629e7d3865e45143b165b6924d9e6c (Apache-2.0).
The outer cutoff here is closed at 999 L / 1000. This leaves room for
the smooth completion of the long factor after the mesh is sliced.
-/

section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace BB.Blocks
open Wang2.Pack (Weight assess save keep keep_ne clean clean_apply)
open BB.Pack (Ready)

def cut (a b : ℕ) := keep fun n => n ∈ Ioc a b
def lo (L : ℕ) := L/100000
def hi (L : ℕ) := 999*L/1000
def core (L : ℕ) := cut (lo L) (hi L)

def window (H W i : ℕ) := keep fun n => n ∈ r3Fiber H W i
def shift (H W i a b : ℕ) := cut (a/r3Right H W i) (b/r3Right H W i)
def cell (H W i a b P Q : ℕ) (X Y V : Weight) : Weight :=
  window H W i X * shift H W i P Q (shift H W i a b Y * V)
def tiles (H W a b P Q : ℕ) (X Y V : Weight) : Weight :=
  ∑ i ∈ range (r3Count H W), cell H W i a b P Q X Y V

variable {H W i a b P Q n x y z : ℕ} {F X Y V : Weight}

lemma core_mem {L n : ℕ} : n ∈ Ioc (lo L) (hi L) ↔ L < 100000*n ∧ 1000*n ≤ 999*L := by
  rw [mem_Ioc,lo,hi]
  omega

lemma cut_apply : cut a b F n = if n ∈ Ioc a b then F n else 0 := by
  simp [cut,keep]

lemma window_apply :
    window H W i F n = if n ∈ r3Fiber H W i then F n else 0 := by simp [window,keep]

lemma window_mem (h : window H W i F n ≠ 0) : n ∈ r3Fiber H W i ∧ F n ≠ 0 := keep_ne h

lemma cut_mem (h : cut a b F n ≠ 0) : n ∈ Ioc a b ∧ F n ≠ 0 := keep_ne h

lemma shift_iff (hh : 0 < x) :
    y ∈ Ioc (a/x) (b/x) ↔ x*y ∈ Ioc a b := by
  simp only [mem_Ioc,Nat.div_lt_iff_lt_mul hh,Nat.le_div_iff_mul_le hh,mul_comm x]

lemma shift_apply (hp : 0 < r3Right H W i) :
    shift H W i a b F n = if r3Right H W i*n ∈ Ioc a b then F n else 0 := by
  simp only [shift,cut_apply,shift_iff hp]

lemma shift_mem (hp : 0 < r3Right H W i) (h : shift H W i a b F n ≠ 0) :
    r3Right H W i*n ∈ Ioc a b ∧ F n ≠ 0 :=
  ⟨(shift_iff hp).mp (cut_mem h).1,(cut_mem h).2⟩

lemma right_window (hH : 1 < H) (hx : x ∈ r3Fiber H W i) :
    0 < x ∧ x ≤ r3Right H W i ∧ (r3Right H W i:ℝ) ≤ (1+r3Rho H W)*(x:ℝ) := by
  have hx' := (mem_Ioc.mp (mem_filter.mp hx).1).1
  have hw := (mem_Ioc.mp ((r3_fiber_Ioc hH W i) ▸ hx :
    x ∈ Ioc (r3Left (r3Base H W i)) (r3Right H W i)))
  have hr : r3Right H W i ∈ r3Fiber H W i :=
    (r3_fiber_Ioc hH W i).symm ▸ mem_Ioc.mpr ⟨hw.1.trans_le hw.2,le_rfl⟩
  have ht := r3_grid_point hH W _ (mem_filter.mp hr).1
  have he := ht.2.2.2
  rw [(mem_filter.mp hr).2] at he
  exact ⟨hx',hw.2,he.trans (mul_le_mul_of_nonneg_left
    (((r3_bin_eq_iff hH W hx' i).mp (mem_filter.mp hx).2).1)
    (add_nonneg zero_le_one (r3_rho_nonneg ..)))⟩

lemma stays (hH : 1 < H) (hn : n ∈ Ico 1 H) (hx : x ∈ r3Fiber H W i)
    (hd : x*y ∣ n) (ha : n ∉ r3Wall H W a) :
    x*y ≤ a ↔ r3Right H W i * y ≤ a := by
  have hv := right_window hH hx
  refine ⟨fun e => le_of_not_gt fun hh => ha (r3_wall_cross hn hd e hh hv.2.2 ?_),
    fun h => (Nat.mul_le_mul_right y hv.2.1).trans h⟩
  exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (r3_rho_nonneg ..))

def walls (H W a b P Q : ℕ) :=
  (r3Wall H W a ∪ r3Wall H W b) ∪ (r3Wall H W P ∪ r3Wall H W Q)

lemma stays_both (hH : 1 < H) (hn : n ∈ Ico 1 H) (hx : x ∈ r3Fiber H W i)
    (hd : x*y ∣ n) (ha : n ∉ r3Wall H W a ∪ r3Wall H W b) :
    x*y ∈ Ioc a b ↔ r3Right H W i * y ∈ Ioc a b := by
  have he := stays hH hn hx hd (fun e => ha (mem_union_left _ e) : n ∉ r3Wall H W a)
  rw [mem_Ioc,mem_Ioc,← not_le,he,not_le,
    stays hH hn hx hd (fun e => ha (mem_union_right _ e) : n ∉ r3Wall H W b)]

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

variable {H W i a b P Q n x y z : ℕ} {F X Y V : Weight}

lemma eval_sum {ι : Type*} (s : Finset ι) (f : ι → Weight) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [sum_insert hi,ih]

lemma cut_sum {ι : Type*} (s : Finset ι) (f : ι → Weight) (a b : ℕ) :
    cut a b (∑ i ∈ s, f i) = ∑ i ∈ s, cut a b (f i) := by
  ext n
  by_cases h : n ∈ Ioc a b <;> simp [cut_apply,h]

lemma mul_congr {X' : Weight} (h : ∀ d ∈ n.divisors, X d = X' d) :
    (X*Y) n = (X'*Y) n := by
  rw [Dyadic2k.RI.convolution_apply,Dyadic2k.RI.convolution_apply]
  exact sum_congr rfl fun i hi => by rw [h i hi]

lemma join_dvd (h : x ∈ n.divisors) (h' : y ∈ x.divisors) : y ∈ n.divisors :=
  Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors h').trans (Nat.dvd_of_mem_divisors h),
    (Nat.mem_divisors.mp h).2⟩

lemma windows_eq (hn : n ∈ Ioc 0 H) (W : ℕ) (F : Weight) :
    (∑ i ∈ range (r3Count H W), window H W i F) n = F n := by
  rw [eval_sum,sum_eq_single_of_mem _ (mem_range.mpr (r3_bin_lt W hn))]
  · simp [window_apply,r3Fiber,hn]
  intro i _ hi
  simp [window_apply,r3Fiber,Ne.symm hi]

lemma slide (hH : 1 < H) (hn : n ∈ Ico 1 H) (hs : x ∈ n.divisors)
    (hb : n ∉ r3Wall H W a ∪ r3Wall H W b) :
    (window H W i X * shift H W i a b Y) x = cut a b (window H W i X * Y) x := by
  rw [cut_apply,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  have he (t : ℕ × ℕ) (ht : t ∈ x.divisorsAntidiagonal) :
      window H W i X t.1 * shift H W i a b Y t.2 =
        if x ∈ Ioc a b then window H W i X t.1 * Y t.2 else 0 := by
    by_cases hv : window H W i X t.1 = 0
    · simp [hv]
    have hm := (window_mem hv).1
    have hp := right_window hH hm
    have hh := (Nat.mem_divisorsAntidiagonal.mp ht).1
    have hd : t.1*t.2 ∣ n := hh ▸ Nat.dvd_of_mem_divisors hs
    have hr := stays_both hH hn hm hd hb
    rw [hh] at hr
    rw [shift_apply (hp.1.trans_le hp.2.1)]
    simp only [← hr,mul_ite,mul_zero]
  rw [sum_congr rfl he]
  by_cases hy : x ∈ Ioc a b <;> simp [hy]

lemma cell_match (hH : 1 < H) (hn : n ∈ Ico 1 H)
    (hw : n ∉ walls H W a b P Q) (i : ℕ) :
    cell H W i a b P Q X Y V n =
      cut P Q (cut a b (window H W i X * Y) * V) n := by
  have h₀ : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n,by have := mem_Ico.mp hn;omega⟩
  have ha : n ∉ r3Wall H W a ∪ r3Wall H W b := fun h => hw (mem_union_left _ h)
  have hp : n ∉ r3Wall H W P ∪ r3Wall H W Q := fun h => hw (mem_union_right _ h)
  rw [cell,slide hH hn h₀ hp,← mul_assoc,cut_apply,cut_apply]
  congr 1
  exact mul_congr fun x hx => slide hH hn hx ha

lemma tiles_match (hH : 1 < H) (hn : n ∈ Ico 1 H)
    (hw : n ∉ walls H W a b P Q) :
    tiles H W a b P Q X Y V n = cut P Q (cut a b (X * Y) * V) n := by
  rw [tiles,eval_sum]
  simp_rw [cell_match hH hn hw]
  rw [← eval_sum,← cut_sum,← sum_mul,← cut_sum,← sum_mul,cut_apply,cut_apply]
  congr 1
  refine mul_congr fun x hx => ?_
  rw [cut_apply,cut_apply]
  congr 1
  refine mul_congr fun y hy => windows_eq (mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hy,?_⟩) _ _
  exact (Nat.le_of_dvd (mem_Ico.mp hn).1 (Nat.dvd_of_mem_divisors (join_dvd hx hy))).trans
    (mem_Ico.mp hn).2.le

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

variable {H W i a b P Q n x y z : ℕ} {F G X Y V : Weight}
open private Goldbach.Dyadic2k.HighModulus.r3_conv_bound from
  Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part008

def Tame (H b j : ℕ) (F : Weight) : Prop :=
  ∀ n ∈ Ioc 0 H, |F n| ≤ (Real.log H)^b*(n.divisors.card:ℝ)^j

def mag (F : Weight) : Weight where
  toFun n := |F n|
  map_zero' := by simp

lemma mag_apply (F : Weight) (n : ℕ) : mag F n = |F n| := rfl
lemma Tame.mag_bound (h : Tame H a b F) : Tame H a b (mag F) :=
  fun n hn => by simpa [mag_apply] using h n hn

lemma Tame.mul (h : Tame H a b F) (h' : Tame H x y G) : Tame H (a+x) (b+y+1) (F*G) := by
  intro n hn
  rw [pow_add]
  have hl := Real.log_natCast_nonneg H
  exact Goldbach.Dyadic2k.HighModulus.r3_conv_bound hn (by positivity) (by positivity) h h'

lemma Tame.increase {c d : ℕ} (h : Tame H a b F) (hl : 1 ≤ Real.log H) (ha : a ≤ c)
    (hb : b ≤ d) : Tame H c d F := by
  intro n hn
  have ht : 1 ≤ (n.divisors.card:ℝ) := by
    exact_mod_cast card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (mem_Ioc.mp hn).1.ne'⟩
  exact (h _ hn).trans (mul_le_mul (pow_le_pow_right₀ hl ha)
    (pow_le_pow_right₀ ht hb) (by positivity) (by have := zero_le_one.trans hl; positivity))

lemma keep_abs (p : ℕ → Prop) (F : Weight) (n : ℕ) :
    |keep p F n| ≤ |F n| := by
  change |if p n then F n else 0| ≤ _
  split
  · rfl
  simp

lemma Tame.kept (h : Tame H a b F) (p : ℕ → Prop) : Tame H a b (keep p F) :=
  fun n hn => (keep_abs _ _ _).trans (h n hn)

lemma prod_abs {X' Y' : Weight}
    (hX : ∀ n, |X n| ≤ X' n) (hY : ∀ n, |Y n| ≤ Y' n) (n : ℕ) :
    |(X*Y) n| ≤ (X'*Y') n := by
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hX _) (hY _) (abs_nonneg _) ((abs_nonneg _).trans (hX _))

lemma cell_bound (H W i a b P Q : ℕ) (X Y V : Weight) (n : ℕ) :
    |cell H W i a b P Q X Y V n| ≤ (window H W i (mag X) * (mag Y * mag V)) n := by
  apply prod_abs
  · intro j
    rw [window_apply,window_apply,mag_apply]
    split <;> simp
  intro j
  exact (keep_abs _ _ j).trans (prod_abs (X':=mag Y) (Y':=mag V)
    (fun t => keep_abs _ _ t) (fun t => le_rfl) j)

lemma tiles_bound (hn : n ∈ Ioc 0 H) :
    |tiles H W a b P Q X Y V n| ≤ (mag X * (mag Y * mag V)) n := by
  rw [tiles,eval_sum]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun j _ =>
    cell_bound H W j a b P Q X Y V n)).trans_eq ?_)
  rw [← eval_sum,← sum_mul]
  refine mul_congr fun x hx => windows_eq (mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hx,?_⟩) _ _
  exact (Nat.le_of_dvd (mem_Ioc.mp hn).1 (Nat.dvd_of_mem_divisors hx)).trans (mem_Ioc.mp hn).2

lemma tame_tiles {u v r s t j : ℕ} (hX : Tame H u v X) (hY : Tame H r s Y)
    (hV : Tame H t j V) :
    Tame H (u+(r+t)) (v+(s+j+1)+1) (tiles H W a b P Q X Y V) :=
  fun n hn => (tiles_bound hn).trans ((le_abs_self _).trans
    ((hX.mag_bound.mul (hY.mag_bound.mul hV.mag_bound)) n hn))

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

def action (H L : ℕ) (w F : Weight) :=
  assess H w (fun d => hbCentered L d F)

def probe (H L : ℕ) (w F : Weight) := action H L w (core L F)

structure Site (k L : ℕ) : Prop where
  even : Even L
  low : 2^k ≤ 2*L
  high : L ≤ 2^k
  big : 8 ≤ L

def Saving (J : ℕ) (T : ℕ → ℕ → Weight → ℝ) : Prop :=
  ∀ a : ℕ, ∀ᶠ k : ℕ in atTop, let H := (2^k : ℕ)
    ∀ L, Site k L → ∀ w, Ready k L J w → |T H L w| ≤ save H a

def Good (J : ℕ) (F : ℕ → ℕ → Weight) := Saving J fun H L w => probe H L w (F H L)

variable {H k J L a b d : ℕ} {w F G : Weight} {T U : ℕ → ℕ → Weight → ℝ}

lemma Site.pos (h : Site k L) : 0 < L := lt_of_lt_of_le (by decide) h.big
lemma Site.scale (h : Site k L) : 1 < 2^k := by have := h.high;have := h.big;omega

theorem dyadic : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

theorem casting : Tendsto (fun k : ℕ => ((2^k:ℕ):ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp dyadic

theorem logs : Tendsto (fun k : ℕ => Real.log ((2^k:ℕ):ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp casting

lemma save_nonneg (H a : ℕ) : 0 ≤ save H a := by
  have := Real.log_natCast_nonneg H
  unfold save;positivity

lemma save_scale (hl : 0 < Real.log H) (a b : ℕ) :
    (Real.log H)^b * save H (a+b) = save H a := by
  rw [save,save,pow_add]
  field_simp

lemma save_mono (hl : 1 ≤ Real.log H) (h : a ≤ b) : save H b ≤ save H a := by
  have := zero_lt_one.trans_le hl
  unfold save;gcongr

lemma save_join (hl : 2 ≤ Real.log H) (a : ℕ) :
    save H (a+1)+save H (a+1) ≤ save H a := by
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right hl (save_nonneg _ _)).trans_eq
    (by simpa using save_scale (by linarith : 0 < Real.log H) a 1)

lemma sum_save {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hl : 0 < Real.log H)
    (hc : (s.card:ℝ) ≤ (Real.log H)^b)
    (hf : ∀ i ∈ s, |f i| ≤ save H (a+b)) : |∑ i ∈ s, f i| ≤ save H a := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (save_nonneg _ _)).trans_eq (save_scale hl _ _)

lemma Saving.add (hs : Saving J T) (ht : Saving J U) :
    Saving J (fun H L w => T H L w + U H L w) := by
  intro a
  filter_upwards [hs (a+1),ht (a+1),logs.eventually_ge_atTop 2] with k h h' hl H L hh w hw
  exact (abs_add_le ..).trans ((add_le_add (h L hh w hw) (h' L hh w hw)).trans (save_join hl a))

lemma Saving.sub (hs : Saving J T) (ht : Saving J U) :
    Saving J (fun H L w => T H L w - U H L w) := by
  intro a
  filter_upwards [hs (a+1),ht (a+1),logs.eventually_ge_atTop 2] with k h h' hl H L hh w hw
  exact (abs_sub ..).trans ((add_le_add (h L hh w hw) (h' L hh w hw)).trans (save_join hl a))

lemma action_add (H L : ℕ) (w F G : Weight) :
    action H L w (F+G) = action H L w F + action H L w G := by
  simp only [action,assess,hbCentered,add_apply,add_mul,mul_add,
    sum_add_distrib]

lemma action_sub (H L : ℕ) (w F G : Weight) :
    action H L w (F-G) = action H L w F - action H L w G := by
  simp only [action,assess,hbCentered,sub_apply,sub_mul,mul_sub,
    sum_sub_distrib]

lemma action_sum {ι : Type*} (s : Finset ι) (f : ι → Weight) (H L : ℕ) (w : Weight) :
    action H L w (∑ i ∈ s, f i) = ∑ i ∈ s, action H L w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [action,assess,hbCentered]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,action_add,ih]

lemma action_congr (h : ∀ n ∈ Ico 1 L, F n = G n) : action H L w F = action H L w G := by
  unfold action assess hbCentered
  refine sum_congr rfl fun d _ => congrArg (w d * ·) ?_
  exact sum_congr rfl fun n hn => by rw [h _ (mem_filter.mp hn).1]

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

variable {H k L J a n : ℕ} {w F G : Weight}

lemma small_level [R6Large (2^k)] (h : Site k L) (hw : Ready k L J w)
    (hn : w n ≠ 0) : n ≤ L := by
  have hz := (r6_cst (H:=2^k) (show (0:ℝ) ≤ 2 by norm_num) (by norm_num)).times (hw.level n hn)
  have h₂ : 2*n ≤ 2^k := by
    exact_mod_cast (hz.raise (b:=1) (by norm_num [r6ι])).le.trans_eq (Real.rpow_one _)
  have := h.low
  omega

def precision (D a : ℕ) := (8+a+2*D)*2

lemma sparse_price {D : ℕ} {x y v t : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hxy : y ≤ x)
    (ht : 16 ≤ t) (_hv : 0 ≤ v) (hb : v ≤ x/t^(precision D a)) {z : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ t) :
    4*((1:ℝ)+1)*(2*t^7)*Real.sqrt (v*y)*(1+z)^D ≤ x/t^a := by
  have hp : 0 < t := by linarith
  have hs : Real.sqrt (v*y) ≤ x / t^(8+a+2*D) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,(mul_le_mul hb hxy hy (by positivity)).trans_eq ?_⟩
    rw [precision,pow_mul,div_pow]
    ring
  have hj : (1+z)^D ≤ t^(2*D) := by
    rw [pow_mul];exact pow_le_pow_left₀ (by positivity) (by nlinarith) D
  calc
    _ = 16*t^7*Real.sqrt (v*y)*(1+z)^D := by ring
    _ ≤ t*t^7*(x / t^(8+a+2*D))*t^(2*D) := by gcongr
    _ = _ := by rw [pow_add,pow_add];field_simp

def thinPower (a : ℕ) := precision (r3Loss 1 6) a

lemma sparse [R6Large (2^k)] (h : Site k L) (hw : Ready k L J w)
    (hl : 16 ≤ Real.log ((2^k:ℕ):ℝ)) (hF : Tame (2^k) 7 6 F) (hG : Tame (2^k) 7 6 G)
    (V : Finset ℕ) (hv : (V.card:ℝ) ≤ save (2^k) (thinPower a))
    (he : ∀ n ∈ Ico 1 L, n ∉ V → F n = G n) :
    |action (2^k) L w F - action (2^k) L w G| ≤ save (2^k) a := by
  let H := (2^k:ℕ)
  let S := (Icc 1 H).filter (fun r => w r ≠ 0)
  let U := ((Ico 1 L).filter Odd).filter (· ∈ V)
  have hs : S ⊆ Ioc 0 L := fun r hr => mem_Ioc.mpr
    ⟨(mem_Icc.mp (mem_filter.mp hr).1).1,small_level h hw (mem_filter.mp hr).2⟩
  have hu : U ⊆ Ico 1 L := (filter_subset _ _).trans (filter_subset _ _)
  have ht : (U.card:ℝ) ≤ save H (thinPower a) :=
    (Nat.cast_le.mpr (card_le_card (show U ⊆ V from fun _ hu => (mem_filter.mp hu).2))).trans hv
  have h₁ : 16 ≤ Real.log H := hl
  have h₂ : 0 < Real.log H := by linarith
  have hw' (r : ℕ) (_ : r ∈ S) : |w r| ≤ (1+1:ℝ)*(r.divisors.card:ℝ)^1 :=
    (hw.small r).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hf (n) (hn : n ∈ U) : |(F-G) n| ≤ (2*(Real.log H)^7)*(n.divisors.card:ℝ)^6 := by
    obtain ⟨p,m⟩ := mem_Ico.mp (hu hn)
    have hh := mem_Ioc.mpr (show 0 < n ∧ n ≤ H from ⟨p,m.le.trans h.high⟩)
    rw [sub_apply]
    exact (abs_sub ..).trans ((add_le_add (hF _ hh) (hG _ hh)).trans_eq (by unfold H;ring))
  have hc (d : ℕ) : hbCentered L d (F-G) = ∑ n ∈ U, (F-G) n * hbKernel L d n := by
    symm
    refine sum_subset (filter_subset _ _) (fun n hn hnot => ?_)
    have hn' : n ∉ V := fun e => hnot (mem_filter.mpr ⟨hn,e⟩)
    rw [sub_apply,he n (mem_filter.mp hn).1 hn',sub_self,zero_mul]
  have hid : action H L w (F-G) = weightedError S w (fun d =>
      ∑ n ∈ U, (F-G) n * hbKernel L d n) := by
    simp only [action,assess,hc,weightedError]
    symm
    exact sum_subset (filter_subset _ _) (fun d hd hd' => by
      rw [not_not.mp (fun hn => hd' (mem_filter.mpr ⟨hd,hn⟩)),zero_mul])
  rw [← action_sub,hid]
  have hp : (0:ℝ) < L := by exact_mod_cast h.pos
  have hLH : (L:ℝ) ≤ H := by exact_mod_cast h.high
  exact (r3_sparse_finite (J:=1) (b:=6) (M:=2*Real.log H^7)
    h.pos hs hu hw' (by positivity) hf).trans
    (sparse_price (hp.trans_le hLH) hp.le hLH h₁ (by positivity) ht
      (Real.log_natCast_nonneg L) (Real.log_le_log hp hLH))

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

def edge (H C : ℕ) : Prop := C = 0 ∨ (H:ℝ)^(20/1000:ℝ) ≤ C

variable {H k L W C a b p P Q : ℕ}

lemma large_edge [R6Large H] (h : H ≤ 400000*C) : edge H C := by
  have ht₀ := (r6_cst (H:=H) (show (0:ℝ) ≤ 64 by norm_num) le_rfl).power 4
  have he := (ht₀.of_le (show (0:ℝ) ≤ 400000 by norm_num) (by norm_num)).times
    (r6_exact H (20/1000))
  have ht := (he.raise (b:=1) (by norm_num [r6ι])).le.trans_eq (Real.rpow_one _)
  exact Or.inr (by linarith [show (H:ℝ) ≤ 400000*C by exact_mod_cast h])

lemma Site.edges [R6Large (2^k)] (h : Site k L) :
    edge (2^k) (lo L) ∧ edge (2^k) (hi L) := by
  have := h.big;have := h.low
  constructor
  · by_cases hz : lo L = 0
    · exact Or.inl hz
    · apply large_edge
      unfold lo at hz ⊢
      omega
  · apply large_edge
    unfold hi
    omega

lemma edge_floor [hh : R6Large H] {u : ℝ} (hu : 24/1000 ≤ u) : edge H ⌊(H:ℝ)^u⌋₊ := by
  have hp : 1 ≤ (H:ℝ)^(20/1000:ℝ) := Real.one_le_rpow hh.large.le (by norm_num)
  have he := (r6_cst (H:=H) (show (0:ℝ) ≤ 2 by norm_num) (by norm_num)).times (r6_exact H (20/1000))
  have ht := (he.raise (b:=u) (by unfold r6ι;linarith)).le
  exact Or.inr (by linarith [Nat.lt_floor_add_one ((H:ℝ)^u)])

structure Mesh (H W : ℕ) : Prop where
  large : 64 ≤ Real.log H
  small : (Real.log H)^W ≤ (H:ℝ)^(20/1000:ℝ)
  ratio : r3Rho H W ≤ 1/4

lemma meshes (W : ℕ) (hw : 1 ≤ W) : ∀ᶠ k : ℕ in atTop, Mesh (2^k) W := by
  filter_upwards [logs.eventually_ge_atTop 64,
    casting.eventually (abl_eventually_logPower_mul_le_rpow W (C:=1) (by norm_num)
      (η:=20/1000) (by norm_num))] with k hl he
  refine ⟨hl,by simpa using he,?_⟩
  let x := Real.log ((2^k:ℕ):ℝ)
  have hp : 64 ≤ x := hl
  have hh := pow_le_pow_right₀ (by linarith : 1 ≤ x) hw
  change (x^W)⁻¹ ≤ 1/4
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma wall_card (h : Mesh H W) (hc : edge H C) :
    ((r3Wall H W C).card:ℝ) ≤ 16*r3Rho H W*H := by
  rcases hc with rfl|hc
  · have hz : r3Wall H W 0 = ∅ := by
      refine eq_empty_of_forall_notMem fun n hn => ?_
      obtain ⟨_,d,hd,_,hz⟩ := mem_filter.mp hn
      exact (Nat.pos_of_mem_divisors hd).not_ge hz
    rw [hz,card_empty,Nat.cast_zero]
    have := r3_rho_nonneg H W
    positivity
  refine r3_wall_card_finite H W C (by linarith [h.ratio]) ?_
  rw [r3Rho,← div_eq_inv_mul]
  have hl : 0 < Real.log H := by linarith [h.large]
  exact (one_le_div (by positivity)).mpr (h.small.trans hc)

lemma union_bound (A B : Finset ℕ) {x y : ℝ} (ha : (A.card:ℝ) ≤ x) (hb : (B.card:ℝ) ≤ y) :
    ((A ∪ B).card:ℝ) ≤ x+y :=
  (by exact_mod_cast card_union_le A B :
    ((A ∪ B).card:ℝ) ≤ (A.card:ℝ)+(B.card:ℝ)).trans (add_le_add ha hb)

lemma walls_card (h : Mesh H (p+1))
    (ha : edge H a) (hb : edge H b) (hm : edge H P) (hn : edge H Q) :
    ((walls H (p+1) a b P Q).card:ℝ) ≤ save H p := by
  refine (union_bound _ _ (union_bound _ _ (wall_card h ha) (wall_card h hb))
    (union_bound _ _ (wall_card h hm) (wall_card h hn))).trans ?_
  have he : 16*r3Rho H (p+1)*H = 16*save H (p+1) := by rw [r3Rho,save];ring
  rw [he,show ∀ x : ℝ, 16*x+16*x+(16*x+16*x)=64*x from fun _ => by ring]
  exact (mul_le_mul_of_nonneg_right h.large (save_nonneg ..)).trans_eq
    (by simpa using save_scale (by linarith [h.large] : 0 < Real.log H) p 1)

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

variable {H k J L a b p W i : ℕ} {w X Y V : Weight}

def meshFor (p : ℕ) := thinPower (p+1) + 1
def pay (p : ℕ) := p+1+(meshFor p+2)
def piece (H W i a b L : ℕ) (X Y V : Weight) :=
  cell H W i a b (lo L) (hi L) X Y V

lemma site_mesh (p : ℕ) : ∀ᶠ k : ℕ in atTop, Mesh (2^k) (meshFor p) :=
  meshes _ (by unfold meshFor; omega)

lemma use_cells [R6Large (2^k)] (h : Site k L) (hw : Ready k L J w)
    (hp : Mesh (2^k) (meshFor p)) (ha : edge (2^k) a) (hb : edge (2^k) b)
    (hx : Tame (2^k) 1 0 X) (hy : Tame (2^k) 1 0 Y) (hv : Tame (2^k) 5 4 V)
    (hc : ∀ i : ℕ, |action (2^k) L w
      (piece (2^k) (meshFor p) i a b L X Y V)| ≤ save (2^k) (pay p)) :
    |probe (2^k) L w (cut a b (X*Y)*V)| ≤ save (2^k) p := by
  let H := (2^k:ℕ)
  let W := meshFor p
  let z := tiles H W a b (lo L) (hi L) X Y V
  have hl : 64 ≤ Real.log H := hp.large
  have h₁ : Tame H 7 6 (core L (cut a b (X*Y)*V)) :=
    (((hx.mul hy).kept _).mul hv).kept _
  have h₂ : Tame H 7 6 z := tame_tiles hx hy hv
  have hd : |probe H L w (cut a b (X*Y)*V) - action H L w z| ≤ save H (p+1) := by
    refine sparse h hw (by linarith [hp.large]) h₁ h₂ _ (walls_card hp ha hb
      h.edges.1 h.edges.2) (fun n hn hn' => ?_)
    exact (tiles_match h.scale (Ico_subset_Ico_right h.high hn) hn').symm
  have ht : |action H L w z| ≤ save H (p+1) := by
    unfold z tiles
    rw [action_sum]
    have hcard : ((range (r3Count H W)).card:ℝ) ≤ (Real.log H)^(W+2) := by
      rw [card_range]
      exact r3_count_le (by linarith) W
    exact sum_save _ _ (by linarith) hcard (fun i _ => hc i)
  have hx' (x y : ℝ) : |x| ≤ |x-y|+|y| := by
    simpa only [sub_add_cancel] using abs_add_le (x-y) y
  exact (hx' _ (action H L w z)).trans
    ((add_le_add hd ht).trans (save_join (by linarith : 2 ≤ Real.log H) p))

end BB.Blocks

end
end

end

/- WindowRect -/
section

/-!
Changing the dyadic left endpoint after the medium interval is fixed.
The factor 999/1000 leaves enough room to round up half the largest
member of the long support.
-/

open Goldbach.Dyadic2k.HighModulus Finset
open Wang2.Pack (Weight Active Thin)
open JointTenth.Variance (Physical)
open scoped Classical
noncomputable section
namespace BB.Blocks

lemma active_rect {H L M N : ℕ} {B A : Weight} [R6Large H]
    (hl : 1000 ≤ Real.log H) (hlo : (H:ℝ)^(20/1000:ℝ) ≤ N)
    (hsq : 1600000*N*N ≤ H) (hp : Physical H 2 M N B A)
    (ha : Active A) (hv : Active B) (hb : Thin B)
    (h : ∀ n m, A n ≠ 0 → B m ≠ 0 →
      H ≤ 400000*m*n ∧ m*n < L ∧ 1000*(m*n) ≤ 999*L) :
    ∃ M' : ℕ, Physical H 2 M' N B A ∧ H ≤ 10000000*M'*N ∧
      ∀ n, A n ≠ 0 → 2002*M'*n ≤ 1000*L := by
  obtain ⟨n,hn⟩ := ha
  obtain ⟨x,hx⟩ := hv
  let S := (Ioc M (2*M)).filter (fun w => B w ≠ 0)
  have hS : S.Nonempty := ⟨x,mem_filter.mpr ⟨hp.left _ hx,hx⟩⟩
  let w := S.max' hS
  obtain ⟨hwI,hw⟩ := mem_filter.mp (S.max'_mem hS)
  have hw' : B w ≠ 0 := hw
  have hw₀ : M < w := (mem_Ioc.mp hwI).1
  have hw₁ : w ≤ 2*M := (mem_Ioc.mp hwI).2
  have hmax (y : ℕ) (hy : B y ≠ 0) : y ≤ w :=
    S.le_max' y (mem_filter.mpr ⟨hp.left _ hy,hy⟩)
  let M' := (w+1)/2
  have hwupper : w ≤ 2*M' := by unfold M'; omega
  have hM' : M' ≤ M := by unfold M'; omega
  have hN : 1000000 ≤ N := by
    have h₀ := ((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 64) le_rfl).power 4).raise
      (b:=20/1000) (by norm_num [r6ι])
    exact_mod_cast ((show (1000000:ℝ) ≤ 64^4 by norm_num).trans (h₀.le.trans hlo))
  have hn₂ := (mem_Ioc.mp (hp.right _ hn)).2
  have h₁ := (h _ _ hn hw').1
  have hsize : H ≤ 1600000*M'*N :=
    h₁.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 400000 hwupper) hn₂).trans_eq (by ring))
  have hM : N ≤ M' := by
    have hs := Nat.le_of_mul_le_mul_right (hsq.trans hsize) (by omega : 0 < N)
    omega
  have hbig : H ≤ 10000000*M'*N :=
    hsize.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  refine ⟨M',⟨hp.short,hM,?_,(Nat.mul_le_mul_right N hM').trans hp.upper,hp.half,
    ?_,hp.right,hp.inside,hp.rough,hp.longWeight,hp.shortWeight⟩,hbig,?_⟩
  · have hreal : (H:ℝ) ≤ 1600000*M'*N := by exact_mod_cast hsize
    have hlog : (400000:ℝ) ≤ (Real.log H)^2 := by nlinarith
    refine hreal.trans ?_
    rw [show (1600000:ℝ)*M'*N = 4*(M':ℝ)*N*400000 by ring]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  · intro y hy
    have hthin := hb w y hw' hy
    have hyw := hmax y hy
    rw [mem_Ioc]
    unfold M'
    omega
  intro z hz
  have hhi := (h _ _ hz hw').2.2
  have hcut : 999*(2002*M') ≤ 1000000*w := by
    unfold M'
    omega
  have hmul := Nat.mul_le_mul_right z hcut
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 999)
  linarith only [hhi,hmul]

end BB.Blocks
end

end
