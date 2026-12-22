import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.HBLong
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.PackMedium
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.WindowRect

/- HBMedium -/
section

/-!
Adapted from the Goldbach-Proofs contributors' module
Conjectures.Goldbach.WeakChenLi2026S2SieveLower.MediumFactors
(local alias Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.MediumFactors),
goldbach-proofs 64cc7901a8629e7d3865e45143b165b6924d9e6c (Apache-2.0).
Adapted from logtrusoul's Conjectures.Goldbach.RoughSemiprimeJointTenth.MediumFactors,
goldbach-proofs 535756d182695a46dcc52db63def774131db933d (Apache-2.0).
For the interval (L / 100000, 999 * L / 1000], the support of a nonzero window
forces H ≤ 400000 m n. The short factor starts at H ^ 0.024,
so the uniform rough-coefficient estimate is used at H ^ 0.020.
-/

/-! Splitting off the small smooth part of an intermediate factor. -/

section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace BB.Blocks
open Wang2.Pack (Weight assess save keep keep_ne clean clean_apply)
open BB.Pack (Ready)

open Wang2.Variance

def Cancel (H u : ℕ) (g : ℕ → ℂ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    (q:ℝ) ≤ (Real.log H)^u → ∀ j a b : ℕ, 0 < j → (j:ℝ) ≤ (H:ℝ)^3 →
    (H:ℝ)^(20/1000:ℝ) ≤ a → a ≤ b → b ≤ H →
    ‖coprimeCharacterMoment χ j (Ioc a b) g‖ ≤ (b:ℝ)/(2*(Real.log H)^u)

def Interval (L N Y : ℕ) (A : Weight) (g : ℕ → ℂ) : Prop :=
  ∀ n, (A n:ℂ) = hbMasked L (fun i => if i ∈ Ioc N Y then g i else 0) n

variable {N Y H u L k : ℕ} {A : Weight} {g : ℕ → ℂ}

lemma mask_eq (h : Interval L N Y A g) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b X Z : ℕ) :
    coprimeCharacterMoment χ b (Ioc X Z) (fun n => (A n:ℂ)) =
      coprimeCharacterMoment χ (b*L) (Ioc (max X N) (min Z Y)) g := by
  rw [show (fun n => (A n:ℂ)) = hbMasked L (fun i => if i ∈ Ioc N Y then g i else 0)
      from funext h,hb_mask_twist,← abl_Ioc_inter_Ioc]
  simp only [coprimeCharacterMoment,ite_mul,zero_mul,← sum_filter]
  congr 1
  ext
  simp only [mem_filter,mem_inter]
  tauto

lemma Cancel.masked (h : Cancel H u g) (hL : 0 < L) (hh : L ≤ H)
    (hN : (H:ℝ)^(20/1000:ℝ) ≤ N) (hY : Y ≤ 2*N) (hy : Y ≤ H)
    (ha : Interval L N Y A g) :
    R4ShortAt H N u 2 u (fun n => (A n:ℂ)) := by
  intro q _ χ hc hq b X Z hb hb'
  rw [mask_eq ha]
  have hp := Real.log_natCast_nonneg H
  have hr : ((b*L:ℕ):ℝ) ≤ (H:ℝ)^3 := by
    rw [Nat.cast_mul,show (3:ℕ)=2+1 by rfl,pow_succ]
    exact mul_le_mul hb' (Nat.cast_le.mpr hh) (by positivity) (by positivity)
  by_cases hz : max X N ≤ min Z Y
  · refine (h q χ hc hq (b*L) _ _ (Nat.mul_pos hb hL) hr
      (hN.trans (Nat.cast_le.mpr (le_max_right ..))) hz ((min_le_right ..).trans hy)).trans ?_
    refine (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr
      ((min_le_right ..).trans hY)) (by positivity)).trans_eq ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [coprimeCharacterMoment,Ioc_eq_empty_of_le (le_of_not_ge hz)]
  simp only [filter_empty,sum_empty,norm_zero]
  positivity

lemma cancelling_kinds (hgrh : DirichletGRH) (u : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ f : ℕ → ℝ, R4Kind f →
      Cancel (2^k) u (r4RoughCoefficient (2^k) f) := by
  obtain ⟨C,hC,h⟩ := grh_abl_roughMasked_interval_uniform hgrh
    (η:=20/1000) (by norm_num) u 3 (u+1)
  filter_upwards [casting.eventually h,logs.eventually_ge_atTop (2*C),
    casting.eventually_ge_atTop 1] with k hh hl h₁ f hf q _ χ hc hq j a b hj hj' ha hab hb
  let H := (2^k:ℕ)
  have hp : 1 ≤ (H:ℝ) := h₁
  have ht : 2*C ≤ Real.log H := hl
  have hu : 0 < Real.log H := by linarith
  have h₃ : (b:ℝ) ≤ (H:ℝ)^3 :=
    (Nat.cast_le.mpr hb).trans (le_self_pow₀ hp (by decide))
  have hr := hh q χ hc hq j a b hj hj' ha hab h₃
  have hx : C*(b:ℝ)/(Real.log H)^(u+1) ≤ (b:ℝ)/(2*(Real.log H)^u) := by
    rw [pow_succ]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) b)]
  rcases hf.rough H with he|he|he
  · rw [he];exact hr.1.trans hx
  · rw [he];exact hr.2.1.trans hx
  · rw [he];exact hr.2.2.trans hx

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

open Wang2.Variance

structure Short (H L N : ℕ) (A : Weight) (g : ℕ → ℂ) : Prop where
  min : 4 ≤ N
  cap : 2*N ≤ H
  mid : BB.Pack.middle H N
  interval : ∃ Y, Y ≤ 2*N ∧ Interval L N Y A g
  rough : ∀ n, A n ≠ 0 → ∀ p ∈ r3Primes H, ¬p ∣ n
  tame : Tame H 1 0 A

variable {H L N k J a : ℕ} {A : Weight} {g : ℕ → ℂ}

lemma Short.support (h : Short H L N A g) (n : ℕ) (hn : A n ≠ 0) :
    n ∈ Ioc N (2*N) ∧ L.Coprime n := by
  obtain ⟨Y,hY,hi⟩ := h.interval
  have hp : (A n:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [hi n,hbMasked] at hp
  split at hp
  · rename_i h'
    split at hp
    · rename_i h''
      exact ⟨Ioc_subset_Ioc_right hY h'',h'.symm⟩
    contradiction
  contradiction

lemma Short.weights (h : Short H L N A g) (n : ℕ) : |A n| ≤ Real.log H := by
  by_cases hp : A n = 0
  · simpa [hp] using Real.log_natCast_nonneg H
  have hz := mem_Ioc.mp (h.support _ hp).1
  simpa using h.tame n (mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hz.1,hz.2.trans h.cap⟩)

lemma Short.energy (h : Short H L N A g) (hl : 1 ≤ Real.log H) (r : ℕ) :
    (∑ n ∈ Ioc N (2*N), ‖hbMasked r (fun i => (A i:ℂ)) n‖^2) ≤
      (N:ℝ)*(Real.log H)^527 := by
  have hm (n : ℕ) : ‖hbMasked r (fun i => (A i:ℂ)) n‖ ≤ Real.log H := by
    rw [hbMasked]
    split
    · simpa using h.weights n
    simpa using zero_le_one.trans hl
  refine (sum_le_sum (fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hm n) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*N-N=N by omega]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide)) (by positivity)

lemma Short.lower [R6Large H] (h : Short H L N A g) :
    (H:ℝ)^(20/1000:ℝ) ≤ N :=
  (r6_mono (by linarith only [h.mid.1] : (20:ℝ)/1000 ≤ r6Log H N)).trans_eq
    (r6_log_eq (show 0 < N by have := h.min;omega))

def request (J a : ℕ) := r4BdhCut (2*J+2) (r4ZeroBudget J a)

theorem budget (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L N : ℕ, Site k L → ∀ (A : Weight) (g : ℕ → ℂ),
        Short H L N A g → Cancel H (request J a) g → Budget J a H N A := by
  let η : ℝ := 1/1000000
  have hη : 0 < η := by unfold η; norm_num
  filter_upwards [dyadic.eventually r6_large,logs.eventually_ge_atTop 2,
    logs.eventually_ge_atTop (3*(8:ℝ)),
    logs.eventually_ge_atTop (2*((8:ℝ)^2+4*(1+(2*Real.pi)^2))),
    casting.eventually ((tendsto_rpow_atTop hη).eventually_ge_atTop (8:ℝ)),
    casting.eventually (abl_eventually_logPower_mul_le_rpow (request J a)
      (C:=1) (by norm_num) hη)] with k hH hl hk hc hk' ht H L N h A g ha hg
  have : R6Large H := hH
  obtain ⟨Y,hY,hi⟩ := ha.interval
  have hsw := hg.masked h.pos h.high ha.lower hY (hY.trans ha.cap) hi
  have hn := ha.min
  have hh := ha.cap
  exact hsw.bdh (K:=8) (by omega) (by omega) (by decide)
    (ha.energy (by linarith : 1 ≤ Real.log H)) hl
    (by simpa only [Nat.cast_ofNat] using hk) (by simpa only [Nat.cast_ofNat] using hc)
    (by simpa only [H,η,Nat.cast_ofNat] using hk') (by simpa only [H,η,request,one_mul] using ht)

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

open Wang2.Variance FIGold

structure Body (H L : ℕ) (B A : Weight) : Prop where
  live : ∀ n m, A n ≠ 0 → B m ≠ 0 → H ≤ 400000*m*n ∧ m*n < L ∧ 1000*(m*n) ≤ 999*L
  tame : Tame H 7 7 B

variable {N Y H M L k : ℕ} {A B : Weight} {g : ℕ → ℂ}

lemma Short.square [R6Large H] (h : Short H L N A g) : 1600000*N*N ≤ H := by
  have hn : 0 < N := by have := h.min;omega
  have h₁ := ((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 64) le_rfl).power 4).of_le
    (by norm_num : (0:ℝ) ≤ 1600000) (by norm_num)
  have h₂ := r6_up (H:=H) hn
  exact_mod_cast ((((h₁.times h₂).times h₂).raise (b:=1)
    (by unfold r6ι;linarith only [h.mid.2])).le.trans_eq (Real.rpow_one _))

lemma Body.m_range [R6Large H] (h : Short H L N A g) (hh : Body H L B A)
    {n m : ℕ} (hn : A n ≠ 0) (hm : B m ≠ 0) : N < m := by
  have he := (h.square.trans (hh.live _ _ hn hm).1).trans
    (Nat.mul_le_mul_left _ (mem_Ioc.mp (h.support _ hn).1).2)
  have hN := h.min
  rw [show 400000*m*(2*N) = 800000*m*N by ring] at he
  have hh' := Nat.le_of_mul_le_mul_right he (by omega : 0 < N)
  omega

lemma relax (_hl : 1 ≤ Real.log H) {d n : ℕ} (ht : Tame H d d A) (hn : n ∈ Ioc 0 H) :
    |A n| ≤ (Real.log H*(n.divisors.card:ℝ))^d := by
  rw [mul_pow]
  exact ht n hn

lemma Body.rect [R6Large H] (s : Site k L) (he : H = 2^k) (hl : 1000 ≤ Real.log H)
    (h : Short H L N A g) (hh : Body H L B A)
    (hb : Wang2.Pack.Thin B) (ha : Wang2.Pack.Active A) (hv : Wang2.Pack.Active B) :
    ∃ M, Physical H 2 M N B A := by
  obtain ⟨n,hn⟩ := ha
  obtain ⟨m,_,hm,hm'⟩ := hb.tight.box hv
  obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp (h.support n hn).1
  have hc := Body.m_range h hh hn hm
  have ht := (hh.live _ _ hn hm)
  have hv : L ≤ H := he.symm ▸ s.high
  have hp := h.min
  have hi : ∀ x, B x ≠ 0 → x ∈ Ioc (m-1) (2*(m-1)) := by
    intro x hx
    have hu := hb x m hx hm
    have hl' := (hm' _ hx).1
    rw [mem_Ioc]
    omega
  have hu : (m-1)*N ≤ H :=
    (Nat.mul_le_mul (Nat.sub_le _ _) hn₁.le).trans (ht.2.1.le.trans hv)
  have hn' : 0 < N := by omega
  have h₀ : 1 ≤ Real.log H := by linarith
  refine ⟨m-1,h.min,by omega,?_,hu,?_,hi,fun x hx => (h.support _ hx).1,
    fun _ _ hx hy => (hh.live _ _ hx hy).2.1.trans_le hv,h.rough,?_,?_⟩
  · have hq := ht.1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 400000
      (show m ≤ 2*(m-1) by omega)) hn₂)
    have hq' : (H:ℝ) ≤ 400000*(2*((m-1:ℕ):ℝ))*(2*N) := by exact_mod_cast hq
    have hr : 400000 ≤ (Real.log H)^2 := by nlinarith
    exact hq'.trans (by
      rw [show (400000:ℝ)*(2*((m-1:ℕ):ℝ))*(2*N) = 4*((m-1:ℕ):ℝ)*N*400000 by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · exact ((r6_up hn').raise (b:=1/2) (by linarith only [h.mid.2])).le
  · intro x
    by_cases hx : B x = 0
    · rw [hx,abs_zero];have := zero_le_one.trans h₀;positivity
    have hxt := (hh.live _ _ hn hx).2.1
    exact relax h₀ hh.tame (mem_Ioc.mpr ⟨Wang2.Pack.pos hx,
      (Nat.le_mul_of_pos_right x (Wang2.Pack.pos hn)).trans (hxt.le.trans hv)⟩)
  intro x
  by_cases hx : A x = 0
  · rw [hx,abs_zero];have := zero_le_one.trans h₀;positivity
  have hx' := (mem_Ioc.mp (h.support _ hx).1).2
  exact relax h₀ (h.tame.increase h₀ (by decide) (by decide))
    (mem_Ioc.mpr ⟨Wang2.Pack.pos hx,hx'.trans h.cap⟩)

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

open Wang2.Variance FIGold
variable {k H L J a N : ℕ} {A B w : Weight} {g : ℕ → ℂ}

lemma body_slice (h : Body H L B A) (i : ℕ) : Body H L (Wang2.Pack.slice i B) A :=
  ⟨fun n m hn hm => h.live n m hn (keep_ne hm).2,h.tame.kept _⟩

lemma slice_action (h : L ≤ 2^k) (w A B : Weight) :
    action (2^k) L w (A*B) =
      ∑ i ∈ Wang2.Pack.slabs k, action (2^k) L w (Wang2.Pack.slice i B * A) := by
  rw [← action_sum,← sum_mul,mul_comm A]
  apply action_congr
  intro n hn
  symm
  refine mul_congr fun x hx => ?_
  rw [eval_sum]
  have he := mem_Ico.mp hn
  exact Wang2.Pack.slice_sum ((Nat.le_of_dvd he.1 (Nat.dvd_of_mem_divisors hx)).trans
    (he.2.le.trans h)) B

lemma inactive {J : ℕ} (h : ¬ Wang2.Pack.Active A) :
    |action H L w (A*B)| ≤ save H J := by
  have he : A = 0 := by
    ext n
    exact not_not.mp (fun hn => h ⟨n,hn⟩)
  simpa only [he,zero_mul,action,assess,hbCentered,zero_apply,sum_const_zero,
    mul_zero,abs_zero] using save_nonneg H J

def fee (J a : ℕ) := request (Wang2.Pack.Index J) (Wang2.Pack.pay J (a+2))

theorem medium_save (hGood : BB.Move.GoodPay BB.Rates.Contract) (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ (w : Weight), Ready k L J w →
      ∀ (N : ℕ) (A B : Weight) (g : ℕ → ℂ), Short H L N A g →
      Cancel H (fee J a) g → Body H L B A →
      |action H L w (A*B)| ≤ save H a := by
  filter_upwards [BB.Pack.medium hGood J 2 (a+2),budget (Wang2.Pack.Index J) (Wang2.Pack.pay J (a+2)),
    logs.eventually_ge_atTop 1000,Wang2.Pack.k_log,dyadic.eventually r6_large]
    with k hp hq hl hc hh H L h w hw N A B g hs hg hb
  have : R6Large H := hh
  have h₁ : 1000 ≤ Real.log H := hl
  by_cases ha : Wang2.Pack.Active A
  · have hu := hq L N h A g hs hg
    have hv : ((Wang2.Pack.slabs k).card:ℝ) ≤ (Real.log H)^2 := by
      rw [Wang2.Pack.slabs,card_range]
      push_cast
      exact hc
    rw [slice_action h.high]
    refine sum_save _ _ (by linarith) hv fun i _ => ?_
    by_cases hv' : Wang2.Pack.Active (Wang2.Pack.slice i B)
    · have h' := body_slice hb i
      obtain ⟨M,hm⟩ := Body.rect h rfl h₁ hs h' (Wang2.Pack.slice_thin i B) ha hv'
      obtain ⟨M',hm',hsize,hfit⟩ := active_rect h₁ hs.lower hs.square hm ha hv'
        (Wang2.Pack.slice_thin i B) h'.live
      exact hp L h.even h.low h.high M' N (Wang2.Pack.slice i B) A hm'
        (fun n m hn hm => (h'.live n m hn hm).2.1) (fun n hn => (hs.support n hn).2)
        hsize hfit hu hs.mid w hw
    exact inactive hv'
  exact inactive ha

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

def bottom : ℝ := 25/1000
def low (H : ℕ) := ⌊(H:ℝ)^bottom⌋₊

def raw (H : ℕ) (f : ℕ → ℝ) : Weight :=
  ⟨fun n => roughMask (r3Primes H : Set ℕ) n * f n, by simp⟩

def dust (H : ℕ) (f : ℕ → ℝ) : Weight :=
  ⟨fun n => if (n:ℝ) ≤ r3Y H then smoothMask (r3Primes H : Set ℕ) n * f n else 0, by simp⟩

def rough (H L : ℕ) (f : ℕ → ℝ) := clean L (raw H f)
def fine (H L : ℕ) (f : ℕ → ℝ) := clean L (dust H f)

variable {H L W i N n p : ℕ} {f : ℕ → ℝ}

lemma raw_apply (H : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    raw H f n = roughMask (r3Primes H : Set ℕ) n * f n := rfl

lemma dust_apply (H : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    dust H f n = if (n:ℝ) ≤ r3Y H then smoothMask (r3Primes H : Set ℕ) n * f n else 0 := rfl

lemma raw_avoids (hn : rough H L f n ≠ 0) (hp : p ∈ r3Primes H) : ¬ p ∣ n := by
  have hx := (keep_ne hn).2
  rw [raw_apply,roughMask_apply] at hx
  split at hx
  · rename_i h
    exact fun hd => h.2 _ (Nat.mem_primesLE.mp hp).2 hd hp
  simp at hx

lemma fine_small (hn : fine H L f n ≠ 0) : (n:ℝ) ≤ r3Y H := by
  have hx := (keep_ne hn).2
  rw [dust_apply] at hx
  split at hx
  · assumption
  contradiction

lemma rough_tame (hl : 1 ≤ Real.log H) (hf : R4Kind f) (L : ℕ) :
    Tame H 1 0 (rough H L f) := by
  apply Tame.kept
  intro n hn
  have := hf.bound hl hn
  rw [raw_apply,roughMask_apply]
  split <;> simp [this,Real.log_natCast_nonneg]

lemma fine_tame (hl : 1 ≤ Real.log H) (hf : R4Kind f) (L : ℕ) :
    Tame H 1 0 (fine H L f) := by
  apply Tame.kept
  intro n hn
  have := hf.bound hl hn
  rw [dust_apply,smoothMask_apply]
  split_ifs <;> simp [this,Real.log_natCast_nonneg]

def left (H W i : ℕ) := r3Left (r3Base H W i)

lemma window_interval (hh : 1 < H) (L W i : ℕ) (f : ℕ → ℝ) :
    Interval L (left H W i) (r3Right H W i) (window H W i (rough H L f))
      (r4RoughCoefficient H f) := by
  intro n
  simp only [window_apply,r3_fiber_Ioc hh,rough,clean_apply,hbMasked,raw_apply,r4RoughCoefficient,
    Nat.coprime_comm (m:=n)]
  unfold left
  split_ifs <;> simp

lemma middle_range [hh : R6Large H] (hl : (H:ℝ)^(0.024:ℝ) ≤ N)
    (hu : (N:ℝ) ≤ (H:ℝ)^(0.4045:ℝ)) :
    4 ≤ N ∧ 2*N ≤ H ∧ BB.Pack.middle H N := by
  have hb : 64 ≤ (N:ℝ) :=
    (hh.small.trans (r6_mono (by norm_num [r6ι] : r6ι ≤ 0.024))).trans hl
  have hn : 4 ≤ N := by exact_mod_cast (by linarith : (4:ℝ) ≤ N)
  have he := r6_log_eq (H:=H) (show 0 < N by omega)
  have hr := (r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times
    (show R6Up H N (0.4045) from ⟨by positivity,hu⟩)
  exact ⟨hn,by exact_mod_cast (hr.raise (b:=1) (by norm_num [r6ι])).le.trans_eq (Real.rpow_one _),r6_exp_le (hl.trans_eq he.symm),r6_exp_le (he.le.trans hu)⟩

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

variable {H L k W i n m y : ℕ} {V X Y : Weight} {f g : ℕ → ℝ}

lemma mesh_right (hh : 1 < H) (hp : Mesh H W) (hx : n ∈ r3Fiber H W i) :
    n ≤ r3Right H W i ∧ 4*r3Right H W i ≤ 5*n := by
  have he := right_window hh hx
  refine ⟨he.2.1,?_⟩
  have ht := he.2.2.trans (mul_le_mul_of_nonneg_right
    (add_le_add (le_refl (1:ℝ)) hp.ratio) (by positivity))
  exact_mod_cast (by linarith : (4:ℝ)*r3Right H W i ≤ 5*n)

lemma mesh_body (h : Site k L) (he : H = 2^k) (hp : Mesh H W) (a b i : ℕ)
    (X : Weight) (hy : Tame H 1 0 Y) (hv : Tame H 5 4 V) :
    Body H L (shift H W i (lo L) (hi L) (shift H W i a b Y * V)) (window H W i X) := by
  refine ⟨?_,(((hy.kept _).mul hv).kept _).increase (by linarith [hp.large])
    (by decide) (by decide)⟩
  intro n m hn hm
  have hr := mesh_right (show 1 < H by rw [he];exact h.scale) hp (window_mem hn).1
  have hh := core_mem.mp (shift_mem ((Wang2.Pack.pos hn).trans_le hr.1) hm).1
  rw [mul_comm (r3Right _ _ _) m] at hh
  have h₁ := Nat.mul_le_mul_left m hr.2
  simp only [show m*(4*r3Right H W i) = 4*(m*r3Right H W i) by ring,
    show m*(5*n)=5*(m*n) by ring] at h₁
  have h₂ := Nat.mul_le_mul_left m hr.1
  have hh' : H ≤ 2*L := he.symm ▸ h.low
  rw [mul_assoc]
  omega

lemma mesh_scale [hh : R6Large H] (hp : Mesh H W) (hx : n ∈ r3Fiber H W i)
    (hy : 0 < y) (ht : (y:ℝ) ≤ r3Y H) (ha : r3Right H W i*y ∈ Ioc (low H) (high H)) :
    4 ≤ left H W i ∧ 2*left H W i ≤ H ∧ BB.Pack.middle H (left H W i) ∧
    r3Right H W i ≤ 2*left H W i := by
  have hh' : 1 < H := by exact_mod_cast hh.large
  have hx' : left H W i < n ∧ n ≤ r3Right H W i := by
    rw [r3_fiber_Ioc hh',mem_Ioc] at hx
    exact hx
  have ht' : left H W i+1 ∈ r3Fiber H W i := by
    rw [r3_fiber_Ioc hh',mem_Ioc]
    change left H W i < _ ∧ _
    omega
  have hc := (mesh_right hh' hp ht').2
  have h₁ := ((Nat.floor_lt (by positivity : 0 ≤ (H:ℝ)^bottom)).mp (mem_Ioc.mp ha).1)
  rw [Nat.cast_mul] at h₁
  have h₂ := (((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).times
    (r6_exact H (0.024))).times (show R6Up H y (1/1000000) from ⟨by positivity,ht⟩)).raise
      (b:=bottom) (by norm_num [r6ι,bottom])
  have hr := lt_of_mul_lt_mul_right (h₂.le.trans_lt h₁) (by positivity)
  have h₃ : 64 ≤ (H:ℝ)^(0.024:ℝ) := hh.small.trans (r6_mono (by norm_num [r6ι]))
  have h₄ : (4:ℝ)*r3Right H W i ≤ 5*((left H W i:ℝ)+1) := by exact_mod_cast hc
  have hn : (H:ℝ)^(0.024:ℝ) ≤ left H W i := by linarith
  have h₅ := (hx'.1.le.trans hx'.2).trans ((Nat.le_mul_of_pos_right _ hy).trans
    (mem_Ioc.mp ha).2)
  have hu := ((Nat.cast_le (α:=ℝ) |>.mpr h₅).trans (Nat.floor_le
    (by positivity : 0 ≤ (H:ℝ)^top))).trans (r6_mono (show top ≤ 0.4045 by norm_num [top]))
  obtain ⟨hN,hc',hm⟩ := middle_range hn hu
  exact ⟨hN,hc',hm,by omega⟩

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

variable {H L k W i : ℕ} {V : Weight} {f g : ℕ → ℝ}

def rest (H L W i : ℕ) (g : ℕ → ℝ) (V : Weight) :=
  shift H W i (lo L) (hi L) (shift H W i (low H) (high H) (fine H L g) * V)

lemma medium_short [hh : R6Large H] (h : Mesh H W) (hf : R4Kind f)
    (ha : Wang2.Pack.Active (window H W i (rough H L f))) (hb : Wang2.Pack.Active (rest H L W i g V)) :
    Short H L (left H W i) (window H W i (rough H L f)) (r4RoughCoefficient H f) := by
  obtain ⟨n,hn⟩ := ha
  obtain ⟨m,hm⟩ := hb
  have hh' : 1 < H := by exact_mod_cast hh.large
  have hx := (window_mem hn).1
  have hr := (Wang2.Pack.pos hn).trans_le (mesh_right hh' h hx).1
  obtain ⟨y,z,_,hy,_⟩ := Wang2.Pack.mul_item (shift_mem hr hm).2
  obtain ⟨ht,hy'⟩ := shift_mem hr hy
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mesh_scale h hx (Wang2.Pack.pos hy') (fine_small hy') ht
  exact ⟨h₁,h₂,h₃,⟨_,h₄,window_interval hh' L W i f⟩,
    fun _ h' _ hp => raw_avoids (window_mem h').2 hp,
    (rough_tame (by linarith [h.large]) hf L).kept _⟩

theorem pair_saving (hgrh : DirichletGRH) (hGood : BB.Move.GoodPay BB.Rates.Contract) (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ (w : Weight), Ready k L J w →
      ∀ (f g : ℕ → ℝ) (V : Weight), R4Kind f → R4Kind g → Tame H 5 4 V →
        |probe H L w (cut (low H) (high H) (rough H L f * fine H L g) * V)| ≤ save H a := by
  filter_upwards [medium_save hGood J (pay a),cancelling_kinds hgrh (fee J (pay a)),
    site_mesh a,dyadic.eventually r6_large] with k hs hc hp hh H L h w hw f g V hf hg hv
  have : R6Large H := hh
  have hl : 1 ≤ Real.log H := by have : 64 ≤ Real.log H := hp.large;linarith
  have hx := rough_tame hl hf L
  have hy := fine_tame hl hg L
  refine use_cells h hw hp (edge_floor (by norm_num [bottom] : 24/1000 ≤ bottom))
    (edge_floor (by norm_num [top] : 24/1000 ≤ top)) hx hy hv fun i => ?_
  let A := window H (meshFor a) i (rough H L f)
  let B := rest H L (meshFor a) i g V
  change |action H L w (A*B)| ≤ _
  by_cases ha : Wang2.Pack.Active A
  · by_cases hb : Wang2.Pack.Active B
    · exact hs L h w hw _ _ _ _ (medium_short hp hf ha hb) (hc f hf)
        (mesh_body h rfl hp _ _ _ _ hy hv)
    rw [mul_comm A]
    exact inactive hb
  exact inactive ha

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

open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
open ArithmeticFunction (log)

inductive Kind
  | plain | mob | loga
  deriving DecidableEq

def basic : Kind → Weight
  | .plain => ζ
  | .mob => μ
  | .loga => log

def coeff : Kind → ℕ → ℝ
  | .plain => r3U
  | .mob => r3Mu
  | .loga => r3Log

lemma coeff_kind (i : Kind) : R4Kind (coeff i) := by
  cases i <;> simp [R4Kind,coeff]

lemma basic_eval (i : Kind) {n : ℕ} (hn : 0 < n) : basic i n = coeff i n := by
  cases i <;> simp [basic,coeff,hn.ne',r3U,r3Mu,r3Log]

lemma basic_tame {H : ℕ} (hl : 1 ≤ Real.log H) (i : Kind) : Tame H 1 0 (basic i) := by
  intro n hn
  rw [basic_eval i (mem_Ioc.mp hn).1,pow_one,pow_zero,mul_one]
  exact (coeff_kind i).bound hl hn

def separated (H L : ℕ) (f g : ℕ → ℝ) :=
  cut (low H) (high H) (rough H L f * fine H L g)

lemma unsplit (H : ℕ) (f g : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    (raw H f * dust H g) n =
      if (r3S H n:ℝ) ≤ r3Y H then f (r3T H n) * g (r3S H n) else 0 := by
  obtain ⟨_,_,_,he,hs,ht⟩ := r3_factors H hn
  rw [ArithmeticFunction.mul_apply,sum_eq_single (r3T H n,r3S H n)]
  · simp only [raw_apply,dust_apply,hs,ht,one_mul,mul_ite,mul_zero]
  · rintro ⟨t,s⟩ hp hne
    have he' : s*t = n := (mul_comm _ _).trans (Nat.mem_divisorsAntidiagonal.mp hp).1
    simp only [raw_apply,dust_apply]
    by_contra hh
    have ht' : roughMask (r3Primes H : Set ℕ) t = 1 := by
      rw [roughMask_apply] at hh ⊢
      split
      · rfl
      rename_i h
      simp only [ite_eq_right h,zero_mul,ne_eq,not_true_eq_false] at hh
    have hs' : smoothMask (r3Primes H : Set ℕ) s = 1 := by
      rw [smoothMask_apply] at hh ⊢
      split
      · rfl
      rename_i h
      simp only [ite_eq_right h,zero_mul,ite_self,mul_zero,ne_eq,not_true_eq_false] at hh
    obtain ⟨h₁,h₂⟩ := r3_factor_unique hs' ht'
    rw [he'] at h₁ h₂
    exact hne (Prod.ext h₂.symm h₁.symm)
  exact fun h => False.elim (h (Nat.mem_divisorsAntidiagonal.mpr
    ⟨(mul_comm _ _).trans he,hn.ne'⟩))

lemma separated_eval (H L : ℕ) (f g : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    separated H L f g n =
      if n ∈ Ioc (low H) (high H) then if L.Coprime n then
        if (r3S H n:ℝ) ≤ r3Y H then f (r3T H n) * g (r3S H n) else 0 else 0 else 0 := by
  rw [separated,rough,fine,← Wang2.Pack.clean_mul,cut_apply,clean_apply,unsplit _ _ _ hn]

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

open scoped ArithmeticFunction.Moebius

def centralLeaf (H L : ℕ) (i : Kind) := smooth L (low H) (high H) (basic i)

lemma central_tame {H : ℕ} (hl : 1 ≤ Real.log H) (L : ℕ) (i : Kind) :
    Tame H 1 0 (centralLeaf H L i) := ((basic_tame hl i).kept _).kept _

lemma restore (H L : ℕ) (i : Kind) :
    r3Clean H (centralLeaf H L i) = match i with
      | .plain => separated H L r3U r3U
      | .mob => separated H L r3Mu r3Mu
      | .loga => separated H L r3Log r3U + separated H L r3U r3Log := by
  ext n
  by_cases hn : 0 < n
  · change centralLeaf H L i n *
      ablSmallSmoothFactorMass (r3Primes H : Set ℕ) (r3Y H) n = _
    rw [r3_small_mass H hn,centralLeaf,smooth,cut_apply,clean_apply,basic_eval i hn]
    obtain ⟨_,hs,ht,he,_⟩ := r3_factors H hn
    have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (r3_factor_coprime H hn)
    rw [he] at hm
    have hg := Real.log_mul (show (r3S H n:ℝ) ≠ 0 by positivity)
      (show (r3T H n:ℝ) ≠ 0 by positivity)
    rw [← Nat.cast_mul,he] at hg
    cases i <;> simp only [coeff,add_apply,separated_eval _ _ _ _ hn,
      r3U,r3Mu,r3Log,hm,hg,Int.cast_mul] <;> split_ifs <;> ring
  have : n = 0 := by omega
  simp [this]

lemma keep_add (p : ℕ → Prop) (F G : Weight) :
    keep p (F+G) = keep p F + keep p G := by
  ext n
  change (if p n then (F+G) n else 0) = _
  rw [add_apply,add_apply]
  change _ = (if p n then F n else 0)+(if p n then G n else 0)
  split <;> simp

lemma keep_sub (p : ℕ → Prop) (F G : Weight) :
    keep p (F-G) = keep p F - keep p G := by
  ext n
  change (if p n then (F-G) n else 0) = _
  rw [sub_apply,sub_apply]
  change _ = (if p n then F n else 0)-(if p n then G n else 0)
  split <;> simp

lemma probe_add (H L : ℕ) (w F G : Weight) :
    probe H L w (F+G) = probe H L w F + probe H L w G := by
  simp only [probe,core,cut,keep_add,action_add]

lemma probe_sub (H L : ℕ) (w F G : Weight) :
    probe H L w (F-G) = probe H L w F - probe H L w G := by
  simp only [probe,core,cut,keep_sub,action_sub]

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

variable {H L k J a : ℕ} {V w F G : Weight}

lemma rare_near (hl : 1 ≤ Real.log H) (hf : Tame H 1 0 F) (hv : Tame H 5 4 V) :
    Tame H 7 6 (core L (F*V)) ∧ Tame H 7 6 (core L (r3Clean H F*V)) ∧
    ∀ n ∈ Ioc 0 H, n ∉ r3Rare H → (core L (F*V)) n = (core L (r3Clean H F*V)) n := by
  have hp := zero_le_one.trans hl
  have he := r3_clean_near hp (A:=F) (fun n hn => by simpa using hf n hn)
  have hu : Tame H 1 0 (r3Clean H F) := fun n hn => by simpa using (he.2 n hn).2.1
  have ht : r3Near H ((Real.log H)^5) 4 V V :=
    ⟨by positivity,fun n hn => ⟨hv _ hn,hv _ hn,fun _ => rfl⟩⟩
  refine ⟨((hf.mul hv).kept _).increase hl (by decide) (by decide),
    ((hu.mul hv).kept _).increase hl (by decide) (by decide),fun n hn hx => ?_⟩
  rw [core,cut_apply,cut_apply,((he.mul ht).2 n hn).2.2 hx]

lemma rare_shift [R6Large (2^k)] (h : Site k L) (hw : Ready k L J w)
    (hl : 16 ≤ Real.log ((2^k:ℕ):ℝ)) (hf : Tame (2^k) 1 0 F) (hv : Tame (2^k) 5 4 V)
    (hc : ((r3Rare (2^k)).card:ℝ) ≤ save (2^k) (thinPower a)) :
    |probe (2^k) L w (F*V) - probe (2^k) L w (r3Clean (2^k) F*V)| ≤ save (2^k) a := by
  obtain ⟨h₁,h₂,hh⟩ := rare_near (L:=L) (by linarith) hf hv
  exact sparse h hw hl h₁ h₂ _ hc fun n hn => hh n (mem_Ioc.mpr
    ⟨(mem_Ico.mp hn).1,(mem_Ico.mp hn).2.le.trans h.high⟩)

lemma restored_saving (hgrh : DirichletGRH) (hGood : BB.Move.GoodPay BB.Rates.Contract) (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ (w : Weight), Ready k L J w →
      ∀ (i : Kind) (V : Weight), Tame H 5 4 V →
        |probe H L w (r3Clean H (centralLeaf H L i)*V)| ≤ save H a := by
  filter_upwards [pair_saving hgrh hGood J (a+1),logs.eventually_ge_atTop 2]
    with k hs hl H L h w hw i V hv
  have hp (f g : ℕ → ℝ) (hf : R4Kind f) (hg : R4Kind g) :
      |probe H L w (separated H L f g * V)| ≤ save H (a+1) := hs L h w hw _ _ V hf hg hv
  have hu : R4Kind r3U := Or.inl rfl
  have hm : R4Kind r3Mu := Or.inr (Or.inl rfl)
  have hg : R4Kind r3Log := Or.inr (Or.inr rfl)
  have he : 2 ≤ Real.log H := hl
  have hc := save_mono (by linarith : 1 ≤ Real.log H) (Nat.le_succ a)
  rw [restore]
  cases i
  · exact (hp _ _ hu hu).trans hc
  · exact (hp _ _ hm hm).trans hc
  · change |probe H L w ((_+_)*V)| ≤ _
    rw [add_mul,probe_add]
    exact (abs_add_le ..).trans ((add_le_add (hp _ _ hg hu) (hp _ _ hu hg)).trans
      (save_join he _))

theorem medium_leaf_saving (hgrh : DirichletGRH) (hGood : BB.Move.GoodPay BB.Rates.Contract) (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ (w : Weight), Ready k L J w →
      ∀ (i : Kind) (V : Weight), Tame H 5 4 V →
        |probe H L w (centralLeaf H L i * V)| ≤ save H a := by
  filter_upwards [restored_saving hgrh hGood J (a+1),logs.eventually_ge_atTop 16,
    dyadic.eventually r6_large,dyadic.eventually (r3_rare_card (thinPower (a+1)))]
    with k hs hl hh hc H L h w hw i V hv
  have : R6Large H := hh
  have he : 16 ≤ Real.log H := hl
  have hm := rare_shift (a:=a+1) h hw hl (central_tame (by linarith) L i) hv hc
  have ht := hs L h w hw i V hv
  exact (by simpa only [sub_add_cancel] using
    (abs_add_le _ _).trans ((add_le_add hm ht).trans (save_join (by linarith : 2 ≤ Real.log H) a)))

end BB.Blocks

end
end

end
