import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrCellDefs
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrAction

/- Local change for Appendix A. Thread P through the short-variable reduction.
Expose the variance estimate for a single short interval. -/

/-!
Adapted from the Goldbach-Proofs contributors' HBMedium in
Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise (Apache-2.0).
The original sources include the contributors' WeakChenLi2026S2SieveLower.MediumFactors
(64cc7901a8629e7d3865e45143b165b6924d9e6c, Apache-2.0) and logtrusoul's
RoughSemiprimeJointTenth.MediumFactors (535756d182695a46dcc52db63def774131db933d,
Apache-2.0).
-/

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (Weight save)
open JointTenth.Variance (Budget)
open BB.Blocks (Short Interval request mask_eq dyadic casting logs Tame Body relax)
open scoped Classical

namespace MR.Mid
variable {P : ℕ → Shell → Prop}

variable {ε : ℝ} {x : Shell} {H L N Y u : ℕ} {A B : Weight} {g : ℕ → ℂ}

/-- The modulus of the extra mask includes both the BDH modulus and the moving gate. -/
private def Cancel (H u : ℕ) (g : ℕ → ℂ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    (q:ℝ) ≤ (Real.log H)^u → ∀ j a b : ℕ, 0 < j → (j:ℝ) ≤ (H:ℝ)^4 →
    (H:ℝ)^(20/1000:ℝ) ≤ a → a ≤ b → b ≤ H →
    ‖coprimeCharacterMoment χ j (Ioc a b) g‖ ≤ (b:ℝ)/(2*(Real.log H)^u)

private lemma Cancel.masked (h : Cancel H u g) (hL : 0 < L) (hh : L ≤ H^2)
    (hN : (H:ℝ)^(20/1000:ℝ) ≤ N) (hY : Y ≤ 2*N) (hy : Y ≤ H)
    (ha : Interval L N Y A g) :
    R4ShortAt H N u 2 u (fun n => (A n:ℂ)) := by
  intro q _ χ hc hq b X Z hb hb'
  rw [mask_eq ha]
  have hp := Real.log_natCast_nonneg H
  have hr : ((b*L:ℕ):ℝ) ≤ (H:ℝ)^4 := by
    rw [Nat.cast_mul, show (4:ℕ) = 2 + 2 by rfl, pow_add]
    exact mul_le_mul hb' (by exact_mod_cast hh) (by positivity) (by positivity)
  by_cases hz : max X N ≤ min Z Y
  · refine (h q χ hc hq (b*L) _ _ (Nat.mul_pos hb hL) hr
      (hN.trans (Nat.cast_le.mpr (le_max_right ..))) hz ((min_le_right ..).trans hy)).trans ?_
    refine (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr
      ((min_le_right ..).trans hY)) (by positivity)).trans_eq ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [coprimeCharacterMoment,Ioc_eq_empty_of_le (le_of_not_ge hz)]
  simp only [filter_empty,sum_empty,norm_zero]
  positivity

private lemma cancelling_kinds (hgrh : DirichletGRH) (u : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ f : ℕ → ℝ, R4Kind f →
      Cancel (2^k) u (r4RoughCoefficient (2^k) f) := by
  obtain ⟨C,hC,h⟩ := grh_abl_roughMasked_interval_uniform hgrh
    (η:=20/1000) (by norm_num) u 4 (u+1)
  filter_upwards [casting.eventually h,logs.eventually_ge_atTop (2*C),
    casting.eventually_ge_atTop 1] with k hh hl h₁ f hf q _ χ hc hq j a b hj hj' ha hab hb
  let H := (2^k:ℕ)
  have hp : 1 ≤ (H:ℝ) := h₁
  have ht : 2*C ≤ Real.log H := hl
  have hu : 0 < Real.log H := by linarith
  have h₃ : (b:ℝ) ≤ (H:ℝ)^4 :=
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

theorem budget (hgrh : DirichletGRH) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ x : Shell, Site ε H x → ∀ (N : ℕ) (A : Weight) (f : ℕ → ℝ),
        Short H x.W N A (r4RoughCoefficient H f) → R4Kind f → Budget 1 a H N A := by
  let η : ℝ := 1/1000000
  have hη : 0 < η := by unfold η; norm_num
  filter_upwards [dyadic.eventually r6_large,logs.eventually_ge_atTop 2,
    logs.eventually_ge_atTop (3*(8:ℝ)),
    logs.eventually_ge_atTop (2*((8:ℝ)^2+4*(1+(2*Real.pi)^2))),
    casting.eventually ((tendsto_rpow_atTop hη).eventually_ge_atTop (8:ℝ)),
    casting.eventually (abl_eventually_logPower_mul_le_rpow (request 1 a)
      (C:=1) (by norm_num) hη),cancelling_kinds hgrh (request 1 a)]
    with k hH hl hk hc hk' ht hg H x h N A f ha hf
  have : R6Large H := hH
  obtain ⟨Y,hY,hi⟩ := ha.interval
  have hw : 0 < x.W := Nat.mul_pos (by decide : 0 < 2) (Int.natAbs_pos.mpr h.ne)
  have hsw := (hg f hf).masked hw h.gate ha.lower hY (hY.trans ha.cap) hi
  have hn := ha.min
  have hh := ha.cap
  exact hsw.bdh (K:=8) (by omega) (by omega) (by decide)
    (ha.energy (by linarith : 1 ≤ Real.log H)) hl
    (by simpa only [Nat.cast_ofNat] using hk) (by simpa only [Nat.cast_ofNat] using hc)
    (by simpa only [H,η,Nat.cast_ofNat] using hk') (by simpa only [H,η,request,one_mul] using ht)

private lemma upper_index [R6Large H] (h : Short H L N A g) (hh : Body H H B A)
    {n m : ℕ} (hn : A n ≠ 0) (hm : B m ≠ 0) : N < m := by
  have he := (h.square.trans (hh.live _ _ hn hm).1).trans
    (Nat.mul_le_mul_left _ (mem_Ioc.mp (h.support _ hn).1).2)
  have hN := h.min
  rw [show 400000*m*(2*N) = 800000*m*N by ring] at he
  have hh' := Nat.le_of_mul_le_mul_right he (by omega : 0 < N)
  omega

/-- The support uses the shell size, whereas the coprimality mask uses the moving residue. -/
private lemma make_rect [R6Large H] (hl : 1000 ≤ Real.log H)
    (h : Short H x.W N A g) (hnhi : r6Log H N ≤ 0.334) (hh : Body H H B A)
    (hb : Wang2.Pack.Thin B) (ha : Wang2.Pack.Active A) (hv : Wang2.Pack.Active B) :
    ∃ M, Rect H M N x B A := by
  obtain ⟨n,hn⟩ := ha
  obtain ⟨m,_,hm,hm'⟩ := hb.tight.box hv
  obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp (h.support n hn).1
  have hc := upper_index h hh hn hm
  have ht := (hh.live _ _ hn hm)
  have hp := h.min
  have hi : ∀ x, B x ≠ 0 → x ∈ Ioc (m-1) (2*(m-1)) := by
    intro x hx
    have hu := hb x m hx hm
    have hl' := (hm' _ hx).1
    rw [mem_Ioc]
    omega
  have hu : (m-1)*N ≤ H :=
    (Nat.mul_le_mul (Nat.sub_le _ _) hn₁.le).trans ht.2.1.le
  have hn' : 0 < N := by omega
  have h₀ : 1 ≤ Real.log H := by linarith
  have hq := ht.1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 400000
    (show m ≤ 2*(m-1) by omega)) hn₂)
  have hml : H ≤ 10000000*(m-1)*N := by
    rw [show 400000*(2*(m-1))*(2*N) = 1600000*(m-1)*N by ring] at hq
    exact hq.trans (Nat.mul_le_mul_right N
      (Nat.mul_le_mul_right (m-1) (by decide : 1600000 ≤ 10000000)))
  refine ⟨m-1, ?_, hml, h.mid.1, hnhi, fun n hn => (h.support n hn).2, h.weights⟩
  refine ⟨h.min,by omega,?_,hu,?_,hi,fun _ hx => (h.support _ hx).1,
    fun _ _ hx hy => (hh.live _ _ hx hy).2.1,h.rough,?_,?_⟩
  · have hq' : (H:ℝ) ≤ 400000*(2*((m-1:ℕ):ℝ))*(2*N) := by exact_mod_cast hq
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
      (Nat.le_mul_of_pos_right x (Wang2.Pack.pos hn)).trans hxt.le⟩)
  intro x
  by_cases hx : A x = 0
  · rw [hx,abs_zero];have := zero_le_one.trans h₀;positivity
  have hx' := (mem_Ioc.mp (h.support _ hx).1).2
  exact relax h₀ (h.tame.increase h₀ (by decide) (by decide))
    (mem_Ioc.mpr ⟨Wang2.Pack.pos hx,hx'.trans h.cap⟩)

private lemma slice_action (k : ℕ) (x : Shell) (A B : Weight) :
    action (2^k) x (A*B) =
      ∑ i ∈ Wang2.Pack.slabs k, action (2^k) x (A * Wang2.Pack.slice i B) := by
  rw [← action_sum,← Finset.mul_sum,mul_comm A,mul_comm A]
  apply action_congr
  intro n hn
  symm
  refine BB.Blocks.mul_congr fun d hd => ?_
  rw [BB.Blocks.eval_sum]
  have he := mem_Ico.mp hn
  exact Wang2.Pack.slice_sum ((Nat.le_of_dvd he.1 (Nat.dvd_of_mem_divisors hd)).trans
    he.2.le) B

lemma inactive {a : ℕ} (h : ¬ Wang2.Pack.Active A) :
    |action H x (A*B)| ≤ save H a := by
  have he : A = 0 := by
    ext n
    exact not_not.mp (fun hn => h ⟨n,hn⟩)
  simpa only [he,zero_mul,action_zero,abs_zero] using BB.Blocks.save_nonneg H a

theorem action_short (hgrh : DirichletGRH) (hmed : MediumBound ε P) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ x : Shell, Site ε H x → P H x → ∀ (N : ℕ) (A B : Weight) (f : ℕ → ℝ),
      Short H x.W N A (r4RoughCoefficient H f) → r6Log H N ≤ 0.334 →
      R4Kind f → Body H H B A → |action H x (A*B)| ≤ save H a := by
  obtain ⟨u,hu⟩ := hmed (a+2)
  filter_upwards [hu,budget (ε:=ε) hgrh u,logs.eventually_ge_atTop 1000,Wang2.Pack.k_log,
    dyadic.eventually r6_large] with k hp hq hl hc hh H x h hP N A B f hs hn hf hb
  have : R6Large H := hh
  have h₁ : 1000 ≤ Real.log H := hl
  by_cases ha : Wang2.Pack.Active A
  · have hbdh := hq x h N A f hs hf
    have hv : ((Wang2.Pack.slabs k).card:ℝ) ≤ (Real.log H)^2 := by
      rw [Wang2.Pack.slabs,card_range]
      push_cast
      exact hc
    rw [slice_action]
    refine BB.Blocks.sum_save _ _ (by linarith) hv fun i _ => ?_
    by_cases hv' : Wang2.Pack.Active (Wang2.Pack.slice i B)
    · obtain ⟨M,hm⟩ := make_rect h₁ hs hn (BB.Blocks.body_slice hb i)
        (Wang2.Pack.slice_thin i B) ha hv'
      exact hp x h hP M N (Wang2.Pack.slice i B) A hm hbdh
    rw [mul_comm A]
    exact inactive hv'
  exact inactive ha

end MR.Mid
end
