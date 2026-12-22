import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMediumRect
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMesh

/- Local change for Appendix A. Carry P through the smooth and rough factor split and use the restricted sparse-set bound. -/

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
open Wang2.Pack (Weight save clean_apply)
open BB.Blocks (Mesh Tame Body Short low bottom shift cut window shift_mem window_mem
  mesh_right raw_avoids left rough fine fine_small rough_tame fine_tame window_interval
  dyadic logs edge_floor Kind basic_eval basic_tame smooth coeff cut_apply unsplit
  save_mono save_join)
open scoped Classical

namespace MR
variable {P : ℕ → Shell → Prop}
namespace Mid

variable {ε : ℝ} {x : Shell} {H W i : ℕ} {V Y : Weight} {f g : ℕ → ℝ}

/-- In every active cell, replacing the short factor by the right endpoint
only increases the product, by a factor of at most five quarters. -/
private lemma mesh_body (h : Site ε H x) (hp : Mesh H W) (a b i : ℕ)
    (X : Weight) (hy : Tame H 1 0 Y) (hv : Tame H 5 4 V) :
    Body H H (shift H W i x.lo x.hi (shift H W i a b Y * V)) (window H W i X) := by
  refine ⟨?_,(((hy.kept _).mul hv).kept _).increase (by linarith [hp.large])
    (by decide) (by decide)⟩
  intro n m hn hm
  have hr := mesh_right (show 1 < H by have := h.big; omega) hp (window_mem hn).1
  have hh := mem_Ioc.mp (shift_mem ((Wang2.Pack.pos hn).trans_le hr.1) hm).1
  rw [mul_comm (r3Right _ _ _) m] at hh
  have h₁ := Nat.mul_le_mul_left m hr.2
  simp only [show m*(4*r3Right H W i) = 4*(m*r3Right H W i) by ring,
    show m*(5*n)=5*(m*n) by ring] at h₁
  have h₂ := Nat.mul_le_mul_left m hr.1
  have hlo := h.low
  have hhi := h.high
  rw [mul_assoc]
  omega

private def rest (H W i : ℕ) (x : Shell) (g : ℕ → ℝ) (V : Weight) :=
  shift H W i x.lo x.hi (shift H W i (low H) (high H) (fine H x.W g) * V)

private lemma medium_short [hh : R6Large H] (h : Mesh H W) (hf : R4Kind f)
    (ha : Wang2.Pack.Active (window H W i (rough H x.W f)))
    (hb : Wang2.Pack.Active (rest H W i x g V)) :
    Short H x.W (left H W i) (window H W i (rough H x.W f)) (r4RoughCoefficient H f) ∧
      r6Log H (left H W i) ≤ 0.334 := by
  obtain ⟨n,hn⟩ := ha
  obtain ⟨m,hm⟩ := hb
  have hh' : 1 < H := by exact_mod_cast hh.large
  have hx := (window_mem hn).1
  have hr := (Wang2.Pack.pos hn).trans_le (mesh_right hh' h hx).1
  obtain ⟨y,z,_,hy,_⟩ := Wang2.Pack.mul_item (shift_mem hr hm).2
  obtain ⟨ht,hy'⟩ := shift_mem hr hy
  have htop : high H ≤ BB.Blocks.high H :=
    Nat.floor_mono (r6_mono (by norm_num [top,BB.Blocks.top] : top ≤ BB.Blocks.top))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := BB.Blocks.mesh_scale h hx (Wang2.Pack.pos hy') (fine_small hy')
    (Ioc_subset_Ioc_right htop ht)
  refine ⟨⟨h₁,h₂,h₃,⟨_,h₄,window_interval hh' x.W W i f⟩,
    fun _ h' _ hp => raw_avoids (window_mem h').2 hp,
    (rough_tame (by linarith [h.large]) hf x.W).kept _⟩,?_⟩
  have hx' : left H W i < n ∧ n ≤ r3Right H W i := by
    rw [r3_fiber_Ioc hh',mem_Ioc] at hx
    exact hx
  have hle := (hx'.1.le.trans hx'.2).trans ((Nat.le_mul_of_pos_right _ (Wang2.Pack.pos hy')).trans
    (mem_Ioc.mp ht).2)
  have hlog := r6_log_eq (H:=H) (show 0 < left H W i by omega)
  apply r6_exp_le (H:=H)
  rw [hlog]
  exact ((Nat.cast_le (α:=ℝ) |>.mpr hle).trans
    (Nat.floor_le (by positivity : 0 ≤ (H:ℝ)^top))).trans
    (r6_mono (show top ≤ 0.334 by norm_num [top]))

private theorem pair_saving (hgrh : DirichletGRH) (hmed : MediumBound ε P)
    (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ x : Shell, Site ε H x → P H x →
      ∀ (f g : ℕ → ℝ) (V : Weight), R4Kind f → R4Kind g → Tame H 5 4 V →
        |probe H x (cut (low H) (high H) (rough H x.W f * fine H x.W g) * V)| ≤ save H a := by
  filter_upwards [action_short hgrh hmed (pay a), sparse (a+1), site_mesh a,
    dyadic.eventually r6_large] with k hs hsp hp hh H x h hP f g V hf hg hv
  have : R6Large H := hh
  have hl : 1 ≤ Real.log H := by have : 64 ≤ Real.log H := hp.large;linarith
  have hx := rough_tame hl hf x.W
  have hy := fine_tame hl hg x.W
  refine use_cells h hsp hp (edge_floor (by norm_num [bottom] : 24/1000 ≤ bottom))
    (edge_floor (by norm_num [top] : 24/1000 ≤ top)) hx hy hv fun i => ?_
  let A := window H (meshFor a) i (rough H x.W f)
  let B := rest H (meshFor a) i x g V
  change |action H x (A*B)| ≤ _
  by_cases ha : Wang2.Pack.Active A
  · by_cases hb : Wang2.Pack.Active B
    · obtain ⟨hshort,hhi⟩ := medium_short hp hf ha hb
      exact hs x h hP _ _ _ _ hshort hhi hf (mesh_body h hp _ _ _ _ hy hv)
    rw [mul_comm A]
    exact inactive hb
  exact inactive ha

private def separated (H L : ℕ) (f g : ℕ → ℝ) :=
  cut (low H) (high H) (rough H L f * fine H L g)

private lemma separated_eval (H L : ℕ) (f g : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    separated H L f g n =
      if n ∈ Ioc (low H) (high H) then if L.Coprime n then
        if (r3S H n:ℝ) ≤ r3Y H then f (r3T H n) * g (r3S H n) else 0 else 0 else 0 := by
  rw [separated,rough,fine,← Wang2.Pack.clean_mul,cut_apply,clean_apply,unsplit _ _ _ hn]

open scoped ArithmeticFunction.Moebius

private lemma central_tame {H : ℕ} (hl : 1 ≤ Real.log H) (L : ℕ) (i : Kind) :
    Tame H 1 0 (centralLeaf H L i) := ((basic_tame hl i).kept _).kept _

/-- The logarithmic leaf has two terms, one for each side of the factorization. -/
private lemma restore (H L : ℕ) (i : Kind) :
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

private lemma rare_near {F : Weight} (hl : 1 ≤ Real.log H) (hf : Tame H 1 0 F)
    (hv : Tame H 5 4 V) :
    Tame H 7 6 (cut x.lo x.hi (F*V)) ∧ Tame H 7 6 (cut x.lo x.hi (r3Clean H F*V)) ∧
    ∀ n ∈ Ico 1 H, n ∉ r3Rare H →
      (cut x.lo x.hi (F*V)) n = (cut x.lo x.hi (r3Clean H F*V)) n := by
  have hp := zero_le_one.trans hl
  have he := r3_clean_near hp (A:=F) (fun n hn => by simpa using hf n hn)
  have hu : Tame H 1 0 (r3Clean H F) := fun n hn => by simpa using (he.2 n hn).2.1
  have ht : r3Near H ((Real.log H)^5) 4 V V :=
    ⟨by positivity,fun n hn => ⟨hv _ hn,hv _ hn,fun _ => rfl⟩⟩
  refine ⟨((hf.mul hv).kept _).increase hl (by decide) (by decide),
    ((hu.mul hv).kept _).increase hl (by decide) (by decide),fun n hn hx => ?_⟩
  have hn' : n ∈ Ioc 0 H := mem_Ioc.mpr ⟨(mem_Ico.mp hn).1,(mem_Ico.mp hn).2.le⟩
  rw [cut_apply,cut_apply,((he.mul ht).2 n hn').2.2 hx]

private lemma restored_saving (hgrh : DirichletGRH) (hmed : MediumBound ε P)
    (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ x : Shell, Site ε H x → P H x → ∀ (i : Kind) (V : Weight), Tame H 5 4 V →
        |probe H x (r3Clean H (centralLeaf H x.W i)*V)| ≤ save H a := by
  filter_upwards [pair_saving hgrh hmed (a+1),logs.eventually_ge_atTop 2]
    with k hs hl H x h hP i V hv
  have hp (f g : ℕ → ℝ) (hf : R4Kind f) (hg : R4Kind g) :
      |probe H x (separated H x.W f g * V)| ≤ save H (a+1) := hs x h hP _ _ V hf hg hv
  have hu : R4Kind r3U := Or.inl rfl
  have hm : R4Kind r3Mu := Or.inr (Or.inl rfl)
  have hg : R4Kind r3Log := Or.inr (Or.inr rfl)
  have he : 2 ≤ Real.log H := hl
  have hc := save_mono (by linarith : 1 ≤ Real.log H) (Nat.le_succ a)
  rw [restore]
  cases i
  · exact (hp _ _ hu hu).trans hc
  · exact (hp _ _ hm hm).trans hc
  · change |probe H x ((_+_)*V)| ≤ _
    rw [add_mul,probe_add]
    exact (abs_add_le ..).trans ((add_le_add (hp _ _ hg hu) (hp _ _ hu hg)).trans
      (save_join he _))

end Mid

open Mid in
theorem medium_leaf_saving {ε : ℝ} (hgrh : DirichletGRH) (h : MediumBound ε P) : MidBound ε P := by
  intro a
  filter_upwards [restored_saving hgrh h (a+1),logs.eventually_ge_atTop 2,
    sparse (a+1),dyadic.eventually (r3_rare_card (thinPower (a+1)))]
    with k hs hl hsp hc H x hx hP i V hv
  have he : 2 ≤ Real.log H := hl
  have h₁ : 1 ≤ Real.log H := by linarith
  obtain ⟨hu,hw,hh⟩ := rare_near (x:=x) h₁ (central_tame h₁ x.W i) hv
  have hm : |probe H x (centralLeaf H x.W i * V) -
      probe H x (r3Clean H (centralLeaf H x.W i) * V)| ≤ save H (a+1) :=
    on_support hsp hx hu hw _ hc hh
  have ht := hs x hx hP i V hv
  simpa only [H,sub_add_cancel] using
    (abs_add_le _ _).trans ((add_le_add hm ht).trans (save_join he a))

end MR
end
