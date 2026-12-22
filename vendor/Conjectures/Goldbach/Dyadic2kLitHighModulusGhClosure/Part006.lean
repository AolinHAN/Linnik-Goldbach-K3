import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part005


/- Source module HBClosure

-/
section
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.zeta
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def hbPairError (H r : ℕ) : ℝ :=
  ∑ x ∈ Ioc 0 H, ∑ y ∈ Ioc 0 H,
    log x * truncatedMoebius (Nat.sqrt H) y * hbMask H r (x*y)

def hbQuadError (H r : ℕ) : ℝ :=
  ∑ x ∈ Ioc 0 H, ∑ y ∈ Ioc 0 H, ∑ z ∈ Ioc 0 H, ∑ w ∈ Ioc 0 H,
    log x * truncatedMoebius (Nat.sqrt H) y *
      ((ζ : ArithmeticFunction ℝ) z * truncatedMoebius (Nat.sqrt H) w *
         hbMask H r ((x*y)*(z*w)))

theorem hb_exact_tuples (S : Finset ℕ) (H : ℕ) (c : ℕ → ℝ) :
    weightedError S c (progressionError H) =
     2 * weightedError S c (hbPairError H) - weightedError S c (hbQuadError H) +
       weightedError S c (hbMass H) := by
  rw [weightedError_eq_hbTwo]
  dsimp only
  have hp : (fun r => hbCentered H r (log * truncatedMoebius (Nat.sqrt H))) =
      hbPairError H := funext fun r => hb_masked_pair H r _ _
  have hq : (fun r => hbCentered H r ((log * truncatedMoebius (Nat.sqrt H)) *
      ((ζ : ArithmeticFunction ℝ) * truncatedMoebius (Nat.sqrt H)))) =
      hbQuadError H := funext fun r => hb_masked_quad H r _ _ _ _
  rw [hp,hq]

def HBTupleSaving (F : ℕ → ℕ → ℝ) : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ c : ℕ → ℝ,
      ((∀ r ∈ highModuli k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
        HasRequiredSplittings J k c) →
      |weightedError (highModuliAbove (49999/100000) k) c (F (2 ^ k))| ≤ ε * scale k

theorem hbClosure (hp : HBTupleSaving hbPairError) (hq : HBTupleSaving hbQuadError) :
    DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
      ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ c : ℕ → ℝ,
        ((∀ r ∈ highModuli k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
          HasRequiredSplittings J k c) →
        |weightedError (highModuli k) c (progressionError (2 ^ k))| ≤ ε * scale k := by
  apply highModulusClosure_of_subrootTail (α := 49999/100000) (by norm_num) (by norm_num)
  intro hg J ε hε
  have he : 0 < ε / 4 := by positivity
  obtain ⟨K,hK⟩ := eventually_atTop.1
    ((((hp hg J _ he).and (hq hg J _ he)).and (hbMass_saving hg J he)).and
      (eventually_ge_atTop 64))
  refine ⟨K,(hK K le_rfl).2,?_⟩
  intro k hk c hc
  let H : ℕ := 2^k
  let S := highModuliAbove (49999/100000) k
  have hH : (1 : ℝ) ≤ (H : ℝ) := by
    unfold H
    exact_mod_cast (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2))
  have hv : ⌊(H:ℝ) ^ (499/1000:ℝ)⌋₊ ≤ ⌊(H:ℝ) ^ (49999/100000:ℝ)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH (by norm_num))
  have hw : ⌊(H:ℝ) ^ (14/25:ℝ)⌋₊ ≤ H := by
    have h := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH (show (14/25:ℝ) ≤ 1 by norm_num))
    simpa using h
  have hs : S ⊆ Ioc 0 H := by
    intro r hr
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hr).1
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt h₁,h₂.trans hw⟩
  have hsub : S ⊆ highModuli k := by
    intro r hr
    obtain ⟨hr,ho⟩ := mem_filter.mp hr
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hv.trans_lt h₁,h₂⟩,ho⟩
  obtain ⟨⟨⟨h₂,h₄⟩,hm⟩,_⟩ := hK k hk
  have h₁ := abs_le.mp (h₂ c hc)
  have h₃ := abs_le.mp (h₄ c hc)
  have h₅ := abs_le.mp (hm S c hs (fun r hr => hc.1 _ (hsub hr)))
  rw [hb_exact_tuples, abs_le]
  dsimp only [S] at h₅
  constructor <;> linarith only [h₁.1,h₁.2,h₃.1,h₃.2,h₅.1,h₅.2]

  
def Frozen : Prop :=
  (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ c : ℕ → ℝ, let H : ℕ := 2 ^ k; let scale : ℝ := (H : ℝ) / Real.log (H : ℝ); let D : ℕ := ⌊(H : ℝ) ^ (14 / 25 : ℝ)⌋₊; let T : ℕ := ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊; let progErr := fun r : ℕ => ((Finset.Ico 1 H).filter (fun n => Odd n ∧ n % r = H % r)).sum (fun n => ArithmeticFunction.vonMangoldt n) - (H : ℝ) / (Nat.totient r : ℝ); let highErr : ℝ := ((Finset.Ioc T D).filter (fun r => Odd r)).sum (fun r => c r * progErr r); ((∀ r : ℕ, T < r → r ≤ D → Odd r → |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧ (∀ x : ℝ, 332 / 1000 ≤ x → x ≤ 14 / 25 → ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ), Finset.univ.sum (fun i => |b i|) ≤ (1 + (k : ℝ)) ^ J ∧ (∀ (i : Fin N) (n : ℕ), |α i n| ≤ (n.divisors.card : ℝ) ^ J ∧ |β i n| ≤ (n.divisors.card : ℝ) ^ J) ∧ (∀ (i : Fin N) (n : ℕ), (⌊(H : ℝ) ^ x⌋₊ < n → α i n = 0) ∧ (⌊(H : ℝ) ^ (14 / 25 - x : ℝ)⌋₊ < n → β i n = 0)) ∧ ∀ r : ℕ, T < r → r ≤ D → Odd r → c r = Finset.univ.sum (fun i => b i * r.divisors.sum (fun d => α i d * β i (r / d))))) → |highErr| ≤ ε * scale

theorem frozen_of_two_tuple_bounds
    (hp : HBTupleSaving hbPairError) (hq : HBTupleSaving hbQuadError) : Frozen := by
  simpa only [Frozen, DirichletGRH, highModuli, oddInterval, HasRequiredSplittings,
    divisorConvolution, weightedError, progressionError, scale,
    Finset.mem_filter, Finset.mem_Ioc, and_imp] using hbClosure hp hq

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module FourierBox

-/
section
namespace Dyadic2k.RI

open Finset

private noncomputable def Ex (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private theorem Ex_add (x y : ℝ) : Ex (x + y) = Ex x * Ex y := by
  unfold Ex
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem norm_Ex (x : ℝ) : ‖Ex x‖ = 1 := by
  simp [Ex, Complex.norm_exp, Complex.mul_re]

private theorem stdAddChar_mul_eq_Ex (q : ℕ) [NeZero q] (j n : ℕ) :
    ZMod.stdAddChar ((n : ZMod q) * (j : ZMod q)) = Ex ((n : ℝ) * ((j : ℝ) / q)) := by
  rw [← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  unfold Ex
  congr 1
  push_cast
  ring

private theorem chord_distance {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    4 * min x (1-x) ≤ ‖Ex x - 1‖ := by
  unfold Ex
  rw [mul_comm (_:ℂ) Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*Real.pi*x/2 = Real.pi*x by ring,Real.norm_eq_abs]
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx)
    (by nlinarith only [mul_le_mul_of_nonneg_left hx1 Real.pi_pos.le])
  rw [abs_of_nonneg (mul_nonneg (by norm_num) hsin)]
  have near (t : ℝ) (ht : 0 ≤ t) (h : t ≤ 1/2) : 2*t ≤ Real.sin (Real.pi*t) := by
    have h₁ := Real.mul_le_sin (mul_nonneg Real.pi_pos.le ht)
      (by nlinarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le] : Real.pi*t ≤ Real.pi/2)
    convert h₁ using 1; field_simp
  by_cases h : x ≤ 1/2
  · rw [min_eq_left (by linarith)]; linarith [near x hx h]
  · have hn := near (1-x) (by linarith) (by linarith)
    rw [show Real.pi*(1-x)=Real.pi-Real.pi*x by ring,Real.sin_pi_sub] at hn
    rw [min_eq_right (by linarith)]; linarith
private theorem residue_geometric {q b : ℕ} (hb : 0<b) (hbq : b<q) (T : ℕ) :
    ‖∑ m ∈ Finset.Ico 1 (1+T), Ex ((m:ℝ)*((b:ℝ)/q))‖ ≤
        (q:ℝ)*((b:ℝ)⁻¹+((q-b:ℕ):ℝ)⁻¹) := by
  let x := (b:ℝ)/q
  let z := Ex x
  let S := ∑ m ∈ Finset.Ico 1 (1+T), z^m
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hq : (0:ℝ) < q := by exact_mod_cast (by omega : 0<q)
  have hbq' : (b:ℝ)<q := by exact_mod_cast hbq
  have h1 : x ≤ 1 := (div_le_one hq).mpr hbq'.le
  have hx : 0 ≤ x := div_nonneg hp.le hq.le
  have hz : ‖z‖=1 := norm_Ex _
  have hpows (n : ℕ) : Ex ((n:ℝ)*x) = z^n := by
    induction n with
    | zero => simp [Ex]
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,Ex_add,ih,pow_succ]
  have hsum : ‖S‖ * ‖z-1‖ ≤ 2 := by
    rw [←norm_mul]; dsimp only [S]
    rw [geom_sum_Ico_mul z (by omega : 1≤1+T)]
    exact (norm_sub_le ..).trans (by norm_num [hz])
  have hd := chord_distance hx h1
  have hbound := (mul_le_mul_of_nonneg_left hd (norm_nonneg S)).trans hsum
  have hcast : ((q-b:ℕ):ℝ) = (q:ℝ)-b := Nat.cast_sub hbq.le
  change ‖∑ m ∈ Finset.Ico 1 (1+T), Ex ((m:ℝ)*x)‖ ≤ _
  simp only [hpows]; change ‖S‖ ≤ _
  rw [hcast,mul_add]
  by_cases h : x ≤ 1-x
  · rw [min_eq_left h] at hbound
    have hh : ‖S‖*4*(b:ℝ)/(q:ℝ) ≤ 2 := by convert hbound using 1; dsimp [x]; ring
    have hb' := (div_le_iff₀ hq).mp hh
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [←div_eq_mul_inv,le_div_iff₀ hp]
    nlinarith only [hb',mul_nonneg (norm_nonneg S) hp.le]
  · rw [min_eq_right (by linarith)] at hbound
    have hdpos : 0 < (q:ℝ)-b := by linarith
    have he : 1-x = ((q:ℝ)-b)/q := by dsimp [x]; field_simp
    rw [he] at hbound
    have hh : ‖S‖*4*((q:ℝ)-b)/(q:ℝ) ≤ 2 := by convert hbound using 1; ring
    have hh' := (div_le_iff₀ hq).mp hh
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [←div_eq_mul_inv,le_div_iff₀ hdpos]
    nlinarith only [hh',mul_nonneg (norm_nonneg S) hdpos.le]

private noncomputable def rowMode (q T : ℕ) [NeZero q] (j : ZMod q) : ℂ :=
  ∑ k ∈ Finset.Ico 1 (1+T), ZMod.stdAddChar ((k:ZMod q)*j)
private noncomputable def modeBound (q k : ℕ) : ℝ :=
  if k=0 then q else (q:ℝ)*((k:ℝ)⁻¹+((q-k:ℕ):ℝ)⁻¹)
private theorem row_mode_bound {q T : ℕ} [NeZero q] (hT : T<q) (j : ZMod q) :
    ‖rowMode q T j‖ ≤ modeBound q j.val := by
  by_cases h : j.val=0
  · have hz : j=0 := by rw [←ZMod.natCast_zmod_val j,h]; simp
    simp [rowMode,modeBound,hz]; exact_mod_cast hT.le
  · have he (k : ℕ) : ZMod.stdAddChar ((k:ZMod q)*j) =
        Ex ((k:ℝ)*(j.val/q)) := by
      simpa only [ZMod.natCast_zmod_val] using
        stdAddChar_mul_eq_Ex q j.val k
    unfold rowMode; simp_rw [he]
    simpa only [modeBound,ite_eq_right h] using residue_geometric (Nat.pos_of_ne_zero h) j.val_lt T
private theorem row_mode_inversion {q T n : ℕ} [NeZero q] (hT : T<q) (hn : 0<n) (hnq : n<q) :
    (∑ j : ZMod q, rowMode q T j * ZMod.stdAddChar (-((n:ZMod q)*j))) =
      if n≤T then (q:ℂ) else 0 := by
  classical
  unfold rowMode; simp only [Finset.sum_mul]; rw [Finset.sum_comm]
  have single {k : ℕ} (hk : k∈Finset.Ico 1 (1+T)) :
      (∑ j : ZMod q, ZMod.stdAddChar ((k:ZMod q)*j)*ZMod.stdAddChar (-((n:ZMod q)*j))) =
        if k=n then (q:ℂ) else 0 := by
    have hphase (j : ZMod q) : (k:ZMod q)*j + -(n*j) = j*((k:ZMod q)-n) := by ring
    simp_rw [←AddChar.map_add_eq_mul,hphase]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),ZMod.card]
    have hkq : k<q := by obtain ⟨_,hh⟩ := Finset.mem_Ico.mp hk; omega
    have he : ((k:ZMod q)-(n:ZMod q))=0 ↔ k=n := by
      rw [sub_eq_zero]
      constructor
      · intro h
        simpa only [ZMod.val_natCast_of_lt hkq,ZMod.val_natCast_of_lt hnq] using congrArg ZMod.val h
      · exact fun h => congrArg (fun i : ℕ => (i:ZMod q)) h
    simp only [he]; split <;> simp
  rw [Finset.sum_congr rfl (fun k hk => single hk)]
  by_cases hb : n≤T
  · simp [hb,Finset.mem_Ico,hn.ne',show n<1+T by omega]
  · simp [hb,Finset.mem_Ico,show ¬n<1+T by omega]
private theorem mode_total {q : ℕ} [NeZero q] :
    (∑ j : ZMod q, modeBound q j.val) ≤ (q:ℝ)*(3+2*Real.log q) := by
  classical
  have hq : 0<q := NeZero.pos _
  have hu : (∑ j : ZMod q, modeBound q j.val) = ∑ k ∈ Finset.range q, modeBound q k := by
    apply Finset.sum_bij' (s:=Finset.univ) (t:=Finset.range q)
      (fun (j : ZMod q) _ => j.val) (fun (k : ℕ) _ => (k:ZMod q))
    · exact fun j _ => Finset.mem_range.mpr j.val_lt
    · simp
    · exact fun j _ => ZMod.natCast_zmod_val j
    · exact fun k hk => ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
    · simp
  let I := Finset.Icc 1 (q-1)
  have hi : (Finset.range q).erase 0 = I := by ext k; simp only [Finset.mem_erase,Finset.mem_range,I,Finset.mem_Icc]; omega
  have href : (∑ k ∈ I, ((q-k:ℕ):ℝ)⁻¹) = ∑ k ∈ I, (k:ℝ)⁻¹ := by
    apply Finset.sum_bij' (fun k _ => q-k) (fun k _ => q-k)
    all_goals first | (intro k hk; obtain ⟨_,_⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩) |
      (intro k hk; have := (Finset.mem_Icc.mp hk).2; omega) | (intro _ _; rfl)
  have hsum : (∑ k ∈ I, (k:ℝ)⁻¹) ≤ 1+Real.log q := by
    have hh := harmonic_le_one_add_log q
    rw [harmonic_eq_sum_Icc] at hh; push_cast at hh
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (Nat.sub_le _ _))
      (fun k _ _ => by positivity)).trans hh
  have hs : (∑ k ∈ I, modeBound q k) = (q:ℝ)*((∑ k ∈ I,(k:ℝ)⁻¹)+(∑ k ∈ I,((q-k:ℕ):ℝ)⁻¹)) := by
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => ite_eq_right (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)
  rw [hu,←Finset.sum_erase_add _ _ (Finset.mem_range.mpr hq),hi,hs,href]
  simp only [modeBound,ite_true]
  nlinarith only [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α:=ℝ) q)]

noncomputable def boxPhase {q : ℕ} [NeZero q] (j : ZMod q) (v : ℕ) : ℂ :=
  ZMod.stdAddChar (-((v:ZMod q)*j))
private theorem box_phase_add {q : ℕ} [NeZero q] (j : ZMod q) (u v : ℕ) :
    boxPhase j (u+v)=boxPhase j u*boxPhase j v := by
  unfold boxPhase; rw [Nat.cast_add,add_mul,neg_add,AddChar.map_add_eq_mul]
open Finset in
private theorem box_phase_sum {q : ℕ} [NeZero q] {ι : Type*} (S : Finset ι) (j : ZMod q) (v : ι → ℕ) :
    boxPhase j (∑ i∈S,v i)=∏ i∈S,boxPhase j (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [boxPhase]
  | @insert i S hi ih => rw [sum_insert hi,prod_insert hi,box_phase_add,ih]
open Finset in
theorem box_cut_fourier {q T : ℕ} [NeZero q] (hT : T+1<q) :
    ∃ w : ZMod q → ℂ,(∑ j,‖w j‖)≤3+2*Real.log q ∧
      ∀ n : ℕ,n+1<q → (if n≤T then (1:ℂ) else 0)=∑ j,w j*boxPhase j n := by
  classical
  let w := fun j : ZMod q => rowMode q (T+1) j*boxPhase j 1/(q:ℂ)
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hc : (q:ℂ)≠0 := by exact_mod_cast (NeZero.ne q)
  have hnorm (j : ZMod q) (n : ℕ) : ‖boxPhase j n‖=1 := by simp [boxPhase,ZMod.stdAddChar_apply]
  refine ⟨w,?_,?_⟩
  · have hh (j : ZMod q) : ‖w j‖ ≤ modeBound q j.val/q := by
      simp only [w,norm_div,norm_mul,hnorm,mul_one,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (row_mode_bound hT j) hq.le
    apply (sum_le_sum (fun j _ => hh j)).trans; rw [←sum_div]
    apply (div_le_iff₀ hq).mpr; simpa only [mul_comm (q:ℝ)] using mode_total (q:=q)
  · intro n hn
    have hh := row_mode_inversion (q:=q) (T:=T+1) (n:=n+1) hT (by omega) hn
    change (∑ j,rowMode q (T+1) j*boxPhase j (n+1))=_ at hh
    simp_rw [box_phase_add] at hh
    have he : (∑ j,w j*boxPhase j n)=((∑ j,rowMode q (T+1) j*(boxPhase j n*boxPhase j 1))/(q:ℂ)) := by
      rw [sum_div]; apply sum_congr rfl; intro j _; dsimp only [w]; ring
    rw [he,hh]; by_cases h : n≤T <;> simp [h,hc]
open Finset in
theorem multiple_box_cuts {q : ℕ} [NeZero q] {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (T : κ → ℕ) (hT : ∀ k,T k+1<q) :
    ∃ W : (κ → ZMod q) → ℂ,(∑ a,‖W a‖)≤(3+2*Real.log q)^Fintype.card κ ∧
    ∀ v : κ → ι → ℕ,(∀ k,(∑ i,v k i)+1<q) →
      (∏ k,if (∑ i,v k i)≤T k then (1:ℂ) else 0)=
        ∑ a,W a*(∏ i,∏ k,boxPhase (a k) (v k i)) := by
  classical
  choose w hw hrep using fun k => box_cut_fourier (hT k)
  let W := fun a : κ → ZMod q => ∏ k,w k (a k)
  have hq := Real.log_nonneg (by exact_mod_cast (NeZero.pos q) : (1:ℝ)≤q)
  refine ⟨W,?_,?_⟩
  · simp only [W,norm_prod]
    have hf := prod_univ_sum (fun _ : κ => (univ : Finset (ZMod q))) (fun k j => ‖w k j‖)
    rw [Fintype.piFinset_univ] at hf; rw [←hf]
    apply le_trans (prod_le_prod₀ (fun k _ => sum_nonneg (fun j _ => norm_nonneg _)) (fun k _ => hw k))
    simp
  · intro v hv
    have he (k : κ) := hrep k _ (hv k)
    simp_rw [he,box_phase_sum]
    rw [prod_univ_sum,Fintype.piFinset_univ]; apply sum_congr rfl; intro a _
    dsimp only [W]; rw [prod_mul_distrib]; congr 1; exact prod_comm

end Dyadic2k.RI
end

/- Source module ReciprocalPhase

-/
section
open Finset NormedSpace

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

  
def ProductTestBound {ι X Y : Type*} (I : Finset ι) (S : Finset X) (coord : ι → X → Y)
    (w : X → ℂ) (C : ℝ) : Prop :=
  ∀ f : ι → Y → ℂ, (∀ i ∈ I, ∀ y, ‖f i y‖ ≤ 1) →
    ‖∑ x ∈ S, w x * ∏ i ∈ I, f i (coord i x)‖ ≤ C

theorem ProductTestBound.nonneg {ι X Y : Type*} {I : Finset ι} {S : Finset X}
    {coord : ι → X → Y} {w : X → ℂ} {C : ℝ} (h : ProductTestBound I S coord w C) : 0 ≤ C :=
  (norm_nonneg _).trans (h (fun _ _ => 1) (by simp))

set_option maxHeartbeats 500000 in
theorem ProductTestBound.exp_monomial {ι X Y : Type*} {I : Finset ι} {S : Finset X}
    {coord : ι → X → Y} {w : X → ℂ} {C : ℝ} (h : ProductTestBound I S coord w C)
    (z : ℂ) (f : ι → Y → ℂ) (hf : ∀ i ∈ I, ∀ y, ‖f i y‖ ≤ 1) :
    ProductTestBound I S coord (fun x => w x * Complex.exp (z * ∏ i ∈ I, f i (coord i x)))
      (Real.exp ‖z‖ * C) := by
  intro g hg
  let u (n : ℕ) : ℂ :=
    (z ^ n / (n.factorial : ℂ)) *
      ∑ x ∈ S, w x * ∏ i ∈ I, (f i (coord i x)) ^ n * g i (coord i x)
  let v (n : ℕ) : ℝ := ‖z‖ ^ n / (n.factorial : ℝ) * C
  have hnorm (n : ℕ) : ‖u n‖ ≤ v n := by
    have hb := h (fun i y => (f i y) ^ n * g i y) (by
      intro i hi y
      rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (hf i hi y))
        (norm_nonneg _)).trans (by simpa using hg i hi y))
    simpa [u, v, norm_mul, norm_div, norm_pow] using
      (mul_le_mul_of_nonneg_left hb (norm_nonneg (z ^ n / (n.factorial : ℂ))))
  have hVbase : HasSum (fun n : ℕ => ‖z‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖z‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact expSeries_div_hasSum_exp _
  have hV : HasSum v (Real.exp ‖z‖ * C) := hVbase.mul_right C
  let term (x : X) (n : ℕ) : ℂ := ((z * ∏ i ∈ I, f i (coord i x)) ^ n / (n.factorial : ℂ)) *
    (w x * ∏ i ∈ I, g i (coord i x))
  let value (x : X) : ℂ :=
    Complex.exp (z * ∏ i ∈ I, f i (coord i x)) * (w x * ∏ i ∈ I, g i (coord i x))
  have hrow (x : X) : HasSum (term x) (value x) := by
    unfold term value
    rw [Complex.exp_eq_exp_ℂ]
    exact (expSeries_div_hasSum_exp (z * ∏ i ∈ I, f i (coord i x))).mul_right
      (w x * ∏ i ∈ I, g i (coord i x))
  have hrows (T : Finset X) : HasSum (fun n => ∑ x ∈ T, term x n) (∑ x ∈ T, value x) := by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert x T hx ih => simpa only [sum_insert hx] using (hrow x).add ih
  have hu : HasSum u (∑ x ∈ S, (w x * Complex.exp (z * ∏ i ∈ I, f i (coord i x))) *
      ∏ i ∈ I, g i (coord i x)) := by
    convert hrows S using 1
    · funext n
      dsimp only [u]
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      unfold term
      rw [prod_mul_distrib, mul_pow, ← prod_pow]
      ring
    · apply sum_congr rfl
      intro x _
      unfold value
      ring
  change ‖(∑ x ∈ S, (w x * Complex.exp (z * ∏ i ∈ I, f i (coord i x))) *
    ∏ i ∈ I, g i (coord i x))‖ ≤ Real.exp ‖z‖ * C
  rw [← hu.tsum_eq]
  have hsum : Summable (fun n => ‖u n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm hV.summable
  calc
    _ ≤ ∑' n, ‖u n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n, v n := hsum.tsum_le_tsum hnorm hV.summable
    _ = _ := hV.tsum_eq

set_option maxHeartbeats 700000 in
 
 
theorem ProductTestBound.exp_product_on_cell {ι X Y : Type*} [DecidableEq ι]
    {I : Finset ι} {S : Finset X} {coord : ι → X → Y} {w : X → ℂ} {C : ℝ}
    (h : ProductTestBound I S coord w C) {z : ℂ} (hz : z.re = 0)
    (f : ι → Y → ℝ) (a : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ i ∈ I, ∀ y, |f i y| ≤ 1) (ha : ∀ i ∈ I, |a i| ≤ 1)
    (hclose : ∀ x ∈ S, ∀ i ∈ I, |f i (coord i x) - a i| ≤ δ) :
    ProductTestBound I S coord (fun x => w x * Complex.exp (z * (∏ i ∈ I, f i (coord i x) : ℝ)))
      (Real.exp ((I.card : ℝ) * ‖z * (δ : ℂ)‖) * C) := by
  let u (J : Finset ι) (i : ι) (y : Y) : ℝ := if i ∈ J then f i y else a i
  let p (J : Finset ι) (x : X) : ℝ := ∏ i ∈ I, u J i (coord i x)
  have hu (J : Finset ι) (i : ι) (hi : i ∈ I) (y : Y) : |u J i y| ≤ 1 := by
    unfold u
    split
    · exact hf i hi y
    · exact ha i hi
  have hind (J : Finset ι) (hJ : J ⊆ I) :
      ProductTestBound I S coord (fun x => w x * Complex.exp (z * (p J x : ℂ)))
        (Real.exp ((J.card : ℝ) * ‖z * (δ : ℂ)‖) * C) := by
    induction J using Finset.induction_on with
    | empty =>
      intro g hg
      have hb := h g hg
      have he : ‖Complex.exp (z * ((∏ i ∈ I, a i : ℝ) : ℂ))‖ = 1 := by
        rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hz]
        simp
      change ‖∑ x ∈ S, (w x * Complex.exp (z * (p ∅ x : ℂ))) * ∏ i ∈ I, g i (coord i x)‖ ≤ _
      simp only [p, u, notMem_empty, ite_false, card_empty, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul]
      rw [show (∑ x ∈ S, (w x * Complex.exp (z * ((∏ i ∈ I, a i : ℝ) : ℂ))) *
          ∏ i ∈ I, g i (coord i x)) =
          (∑ x ∈ S, w x * ∏ i ∈ I, g i (coord i x)) * Complex.exp (z * ((∏ i ∈ I, a i : ℝ) : ℂ)) by
        rw [sum_mul]
        apply sum_congr rfl
        intro x _
        ring]
      rwa [norm_mul, he, mul_one]
    | insert j J hj ih =>
      have hjI : j ∈ I := hJ (mem_insert_self _ _)
      have hJI : J ⊆ I := fun i hi => hJ (mem_insert_of_mem hi)
      let v (i : ι) (y : Y) : ℝ :=
        if i = j then
          if |f i y - a i| ≤ δ then (f i y - a i) / δ else 0
        else u J i y
      have hv (i : ι) (hi : i ∈ I) (y : Y) : ‖(v i y : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        unfold v
        split
        · split
          · next hb =>
            rw [abs_div, abs_of_pos hδ]
            exact (div_le_one hδ).mpr hb
          · simp
        · exact hu J i hi y
      have hp (x : X) (hx : x ∈ S) :
          p (insert j J) x = p J x + δ * ∏ i ∈ I, v i (coord i x) := by
        let common := ∏ i ∈ I.erase j, u J i (coord i x)
        have hab (F : ι → ℝ) : (∏ i ∈ I, F i) = (∏ i ∈ I.erase j, F i) * F j :=
          (prod_erase_mul I F hjI).symm
        have hnew : p (insert j J) x = common * f j (coord j x) := by
          dsimp only [p, common]
          rw [hab]
          have heq : (∏ i ∈ I.erase j, u (insert j J) i (coord i x)) =
              ∏ i ∈ I.erase j, u J i (coord i x) := by
            apply prod_congr rfl
            intro i hi
            simp [u, mem_insert, (mem_erase.mp hi).1]
          rw [heq]
          simp [u]
        have hold : p J x = common * a j := by
          dsimp only [p, common]
          rw [hab]
          simp [u, hj]
        have hm : (∏ i ∈ I, v i (coord i x)) = common * ((f j (coord j x) - a j) / δ) := by
          rw [hab]
          have heq : (∏ i ∈ I.erase j, v i (coord i x)) = common := by
            apply prod_congr rfl
            intro i hi
            simp [v, (mem_erase.mp hi).1]
          rw [heq]
          simp [v, hclose x hx j hjI]
        rw [hnew, hold, hm]
        field_simp [hδ.ne']
        ring
      have hb := (ih hJI).exp_monomial (z * (δ : ℂ)) (fun i y => (v i y : ℂ)) hv
      intro g hg
      have hs := hb g hg
      have hsum :
          (∑ x ∈ S, (w x * Complex.exp (z * (p (insert j J) x : ℂ))) * ∏ i ∈ I, g i (coord i x)) =
          ∑ x ∈ S, ((w x * Complex.exp (z * (p J x : ℂ))) *
            Complex.exp ((z * (δ : ℂ)) * ∏ i ∈ I, (v i (coord i x) : ℂ))) *
            ∏ i ∈ I, g i (coord i x) := by
        apply sum_congr rfl
        intro x hx
        rw [hp x hx]
        push_cast
        rw [mul_add, Complex.exp_add, mul_assoc z (δ : ℂ)]
        ring
      rw [hsum]
      refine hs.trans_eq ?_
      rw [card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring
  have hprod (x : X) : p I x = ∏ i ∈ I, f i (coord i x) := by
    unfold p
    apply prod_congr rfl
    intro i hi
    simp [u, hi]
  simpa only [hprod] using hind I (fun _ hi => hi)

set_option maxHeartbeats 900000 in
 
 
theorem ProductTestBound.exp_product {ι X Y : Type*} [Fintype ι]
    {S : Finset X} {coord : ι → X → Y} {w : X → ℂ} {C : ℝ}
    (h : ProductTestBound univ S coord w C) {z : ℂ} (hz : z.re = 0)
    (f : ι → Y → ℝ) (hf : ∀ i y, 0 ≤ f i y ∧ f i y ≤ 1)
    {m : ℕ} (hm : 0 < m) (hzm : ‖z‖ ≤ (m : ℝ)) :
    ProductTestBound univ S coord (fun x => w x * Complex.exp (z * (∏ i, f i (coord i x) : ℝ)))
      (((m + 1 : ℕ) : ℝ) ^ Fintype.card ι * (Real.exp (Fintype.card ι : ℝ) * C)) := by
  classical
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  let δ : ℝ := 1 / (m : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let slot (i : ι) (y : Y) : Fin (m + 1) :=
    ⟨⌊(m : ℝ) * f i y⌋₊, Nat.lt_succ_of_le (by
      calc
        _ ≤ ⌊(m : ℝ)⌋₊ := Nat.floor_mono (by nlinarith [(hf i y).2, mul_nonneg hm₀.le (sub_nonneg.mpr (hf i y).2)])
        _ = m := Nat.floor_natCast m)⟩
  let tag (x : X) (i : ι) := slot i (coord i x)
  let cell (j : ι → Fin (m + 1)) : Finset X := S.filter (fun x => tag x = j)
  let center (j : ι → Fin (m + 1)) (i : ι) := ((j i).val : ℝ) / m
  have hcenter (j : ι → Fin (m + 1)) (i : ι) : |center j i| ≤ 1 := by
    have hi := (j i).isLt
    have hle : ((j i).val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ hi
    rw [abs_of_nonneg (by dsimp [center]; positivity)]
    exact (div_le_one hm₀).mpr hle
  have hclose (j : ι → Fin (m + 1)) (x : X) (hx : x ∈ cell j) (i : ι) :
      |f i (coord i x) - center j i| ≤ δ := by
    have ht := congrFun (mem_filter.mp hx).2 i
    dsimp only [tag] at ht
    have hc₀ : center j i ≤ f i (coord i x) := by
      unfold center
      rw [← ht]
      apply (div_le_iff₀ hm₀).mpr
      change (⌊(m : ℝ) * f i (coord i x)⌋₊ : ℝ) ≤ _
      simpa only [mul_comm] using Nat.floor_le (mul_nonneg hm₀.le (hf i (coord i x)).1)
    rw [abs_of_nonneg (sub_nonneg.mpr hc₀)]
    apply (le_div_iff₀ hm₀).mpr
    have hh : (m : ℝ) * f i (coord i x) < ((slot i (coord i x)).val : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [ht] at hh
    dsimp only [center]
    rw [sub_mul, div_mul_cancel₀ _ hm₀.ne', mul_comm (f i (coord i x))]
    linarith only [hh]
  have hcell (j : ι → Fin (m + 1)) : ProductTestBound univ (cell j) coord w C := by
    intro g hg
    let b (i : ι) (y : Y) := if slot i y = j i then g i y else 0
    have hb (i : ι) (hi : i ∈ (univ : Finset ι)) (y : Y) : ‖b i y‖ ≤ 1 := by
      unfold b
      split
      · exact hg i hi y
      · simp
    have heq (x : X) :
        (if tag x = j then w x * ∏ i, g i (coord i x) else 0) = w x * ∏ i, b i (coord i x) := by
      by_cases hx : tag x = j
      · rw [ite_eq_left hx]
        congr 1
        apply prod_congr rfl
        intro i _
        exact (ite_eq_left (congrFun hx i)).symm
      · rw [ite_eq_right hx]
        obtain ⟨i, hi⟩ := not_forall.mp (fun hh => hx (funext hh))
        have hzero : b i (coord i x) = 0 := ite_eq_right hi
        rw [Finset.prod_eq_zero (mem_univ i) hzero, mul_zero]
    change ‖∑ x ∈ S.filter (fun x => tag x = j), w x * ∏ i, g i (coord i x)‖ ≤ C
    rw [sum_filter]
    simp_rw [heq]
    exact h b hb
  have hzm₁ : ‖z * (δ : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    unfold δ
    rw [mul_one_div]
    exact (div_le_one hm₀).mpr hzm
  intro g hg
  let F (x : X) := (w x * Complex.exp (z * (∏ i, f i (coord i x) : ℝ))) *
    ∏ i, g i (coord i x)
  change ‖∑ x ∈ S, F x‖ ≤ _
  have hsum := sum_fiberwise_of_maps_to (s := S) (t := (univ : Finset (ι → Fin (m + 1))))
    (g := tag) (fun _ _ => mem_univ _) F
  rw [← hsum]
  change ‖∑ j : ι → Fin (m + 1), ∑ x ∈ cell j, F x‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : ι → Fin (m + 1), Real.exp (Fintype.card ι : ℝ) * C := by
      apply sum_le_sum
      intro j _
      have hlocal := (hcell j).exp_product_on_cell hz f (center j) hδ
        (fun i _ y => abs_le.mpr ⟨by linarith [(hf i y).1], (hf i y).2⟩)
        (fun i _ => hcenter j i) (fun x hx i _ => hclose j x hx i)
      have hcost : Real.exp (((univ : Finset ι).card : ℝ) * ‖z * (δ : ℂ)‖) * C ≤
          Real.exp (Fintype.card ι : ℝ) * C := by
        rw [card_univ]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hzm₁ (Nat.cast_nonneg _))) h.nonneg
      exact (hlocal g hg).trans hcost
    _ = _ := by simp [nsmul_eq_mul]

  
theorem ProductTestBound.exp_product_poly {ι X Y : Type*} [Fintype ι]
    {S : Finset X} {coord : ι → X → Y} {w : X → ℂ} {C : ℝ}
    (h : ProductTestBound univ S coord w C) {z : ℂ} (hz : z.re = 0)
    (f : ι → Y → ℝ) (hf : ∀ i y, 0 ≤ f i y ∧ f i y ≤ 1) :
    ProductTestBound univ S coord (fun x => w x * Complex.exp (z * (∏ i, f i (coord i x) : ℝ)))
      ((‖z‖ + 3) ^ Fintype.card ι * (Real.exp (Fintype.card ι : ℝ) * C)) := by
  let m := ⌈‖z‖⌉₊ + 1
  have hm : 0 < m := Nat.succ_pos _
  have hzm : ‖z‖ ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp [m]; simp)
  have hm₁ : ((m + 1 : ℕ) : ℝ) ≤ ‖z‖ + 3 := by
    have hceil := Nat.ceil_lt_add_one (norm_nonneg z)
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith
  intro g hg
  refine (h.exp_product hz f hf hm hzm g hg).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm₁ _)
    (mul_nonneg (Real.exp_pos _).le h.nonneg)

 
 
theorem ProductTestBound.moving_residue {X Y : Type*}
    {S : Finset X} {coord : Fin 5 → X → Y} {w : X → ℂ} {C : ℝ}
    (hbound : ProductTestBound univ S coord w C)
    (ν q r₁ r₂ n : Y → ℝ) {a T Q R N d : ℝ}
    (hT : 0 < T) (hQ : 0 < Q) (hR : 0 < R) (hN : 0 < N) (hd : 0 < d)
    (hν : ∀ y, 0 ≤ ν y ∧ ν y ≤ T) (hq : ∀ y, Q ≤ q y)
    (hr₁ : ∀ y, R ≤ r₁ y) (hr₂ : ∀ y, R ≤ r₂ y) (hn : ∀ y, N ≤ n y) :
    ProductTestBound univ S coord (fun x => w x * Complex.exp
      ((↑(2 * Real.pi * (a * ν (coord 0 x) /
        (q (coord 1 x) * d * r₁ (coord 2 x) * r₂ (coord 3 x) * n (coord 4 x)))) : ℂ) * Complex.I))
      ((|2 * Real.pi * (a * T / (Q * d * R ^ 2 * N))| + 3) ^ 5 * (Real.exp 5 * C)) := by
  let f : Fin 5 → Y → ℝ :=
    ![fun y => ν y / T, fun y => Q / q y, fun y => R / r₁ y, fun y => R / r₂ y, fun y => N / n y]
  have hratio {A U : ℝ} (hA : 0 ≤ A) (hU : 0 < U) (hAU : A ≤ U) :
      0 ≤ A / U ∧ A / U ≤ 1 :=
    ⟨div_nonneg hA hU.le, (div_le_one hU).mpr hAU⟩
  have hf (i : Fin 5) (y : Y) : 0 ≤ f i y ∧ f i y ≤ 1 := by
    fin_cases i
    · exact hratio (hν y).1 hT (hν y).2
    · exact hratio hQ.le (hQ.trans_le (hq y)) (hq y)
    · exact hratio hR.le (hR.trans_le (hr₁ y)) (hr₁ y)
    · exact hratio hR.le (hR.trans_le (hr₂ y)) (hr₂ y)
    · exact hratio hN.le (hN.trans_le (hn y)) (hn y)
  let B : ℝ := 2 * Real.pi * (a * T / (Q * d * R ^ 2 * N))
  let z : ℂ := (B : ℂ) * Complex.I
  have hz : z.re = 0 := by simp [z, Complex.mul_re]
  have hnorm : ‖z‖ = |B| := by simp [z, Real.norm_eq_abs]
  have hphase (x : X) : z * (↑(∏ i, f i (coord i x)) : ℂ) =
      (↑(2 * Real.pi * (a * ν (coord 0 x) /
        (q (coord 1 x) * d * r₁ (coord 2 x) * r₂ (coord 3 x) * n (coord 4 x)))) : ℂ) * Complex.I := by
    have hprod : B * (∏ i, f i (coord i x)) = 2 * Real.pi * (a * ν (coord 0 x) /
        (q (coord 1 x) * d * r₁ (coord 2 x) * r₂ (coord 3 x) * n (coord 4 x))) := by
      simp [Fin.prod_univ_succ, B, f]
      field_simp [hT.ne', hQ.ne', hR.ne', hN.ne', hd.ne', (hQ.trans_le (hq (coord 1 x))).ne',
        (hR.trans_le (hr₁ (coord 2 x))).ne', (hR.trans_le (hr₂ (coord 3 x))).ne',
        (hN.trans_le (hn (coord 4 x))).ne']
    rw [show z * (↑(∏ i, f i (coord i x)) : ℂ) = ((B * ∏ i, f i (coord i x) : ℝ) : ℂ) *
      Complex.I by simp [z, Complex.ofReal_mul, mul_right_comm], hprod]
  have h := hbound.exp_product_poly hz f hf
  simp_rw [hphase, hnorm, Fintype.card_fin] at h
  exact h

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ProductCutoff

-/
section
open Finset

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def productCutoffScale (T k : ℕ) : ℕ := 2 * (T + 1) * (k + 1)

def productCutoffCoordinate (T k n : ℕ) : ℕ :=
  ⌊(productCutoffScale T k : ℝ) * Real.log n⌋₊

def productCutoffIndex (T k : ℕ) : ℕ :=
  ⌊(productCutoffScale T k : ℝ) * Real.log ((T : ℝ) + 1 / 2)⌋₊

def productCutoffModulus (T k U : ℕ) : ℕ :=
  productCutoffScale T k * ((k + 1) * (U + 1)) + 2

theorem productCutoffModulus_le {T k U : ℕ} (hT : T ≤ U) :
    productCutoffModulus T k U ≤ (2 * (k + 1) ^ 2 + 2) * (U + 1) ^ 2 := by
  unfold productCutoffModulus productCutoffScale
  calc
    _ ≤ 2 * (U + 1) * (k + 1) * ((k + 1) * (U + 1)) + 2 := by gcongr
    _ = (2 * (k + 1) ^ 2) * (U + 1) ^ 2 + 2 := by ring
    _ ≤ _ := by
      rw [Nat.add_mul]
      have hbase : 1 ≤ (U + 1) ^ 2 := Nat.succ_le_iff.mpr (by positivity)
      exact Nat.add_le_add_left (by simpa only [mul_one] using Nat.mul_le_mul_left 2 hbase) _

theorem productCutoffIndex_lt_modulus {T k U : ℕ} (hT : 1 ≤ T) (hTU : T ≤ U) :
    productCutoffIndex T k + 1 < productCutoffModulus T k U := by
  have hA : (1 : ℝ) ≤ (T : ℝ) + 1 / 2 := by
    have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hlog : Real.log ((T : ℝ) + 1 / 2) ≤ U :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by
      have ht : (T : ℝ) ≤ U := by exact_mod_cast hTU
      linarith)
  have h : productCutoffIndex T k ≤ productCutoffScale T k * U := by
    have h := (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hA))).trans
      (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (productCutoffScale T k)))
    exact_mod_cast h
  have hbase : productCutoffScale T k * U ≤ productCutoffScale T k * ((k + 1) * (U + 1)) := by
    apply Nat.mul_le_mul_left
    calc
      U ≤ U + 1 := Nat.le_succ _
      _ = 1 * (U + 1) := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_pos k)
  unfold productCutoffModulus
  omega

theorem sum_productCutoffCoordinate_lt_modulus {ι : Type*} [Fintype ι]
    (T U : ℕ) (x : ι → ℕ) (hx : ∀ i, x i ≤ U) :
    (∑ i, productCutoffCoordinate T (Fintype.card ι) (x i)) + 1 <
      productCutoffModulus T (Fintype.card ι) U := by
  let k := Fintype.card ι
  have hbound (i : ι) : productCutoffCoordinate T k (x i) ≤ productCutoffScale T k * U := by
    have hlog : Real.log (x i) ≤ U := by
      by_cases hz : x i = 0
      · simp [hz]
      · have hp : (0 : ℝ) < x i := by exact_mod_cast Nat.pos_of_ne_zero hz
        have hu : (x i : ℝ) ≤ U := by exact_mod_cast hx i
        exact (Real.log_le_sub_one_of_pos hp).trans (by linarith)
    have h := (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg (x i)))).trans
      (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (productCutoffScale T k)))
    exact_mod_cast h
  have hsum := sum_le_sum (s := (univ : Finset ι)) (fun i _ => hbound i)
  rw [sum_const, card_univ, nsmul_eq_mul] at hsum
  have hb : k * (productCutoffScale T k * U) ≤ productCutoffScale T k * ((k + 1) * (U + 1)) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
  have ht : (∑ i : ι, productCutoffCoordinate T k (x i)) ≤
      productCutoffScale T k * ((k + 1) * (U + 1)) :=
    hsum.trans hb
  change (∑ i : ι, productCutoffCoordinate T k (x i)) + 1 < productCutoffModulus T k U
  unfold productCutoffModulus
  omega

theorem prod_le_iff_sum_cutoffCoordinate_le {ι : Type*} [Fintype ι]
    {T : ℕ} (hT : 1 ≤ T) (x : ι → ℕ) (hx : ∀ i, 0 < x i) :
    (∏ i, x i) ≤ T ↔
      (∑ i, productCutoffCoordinate T (Fintype.card ι) (x i)) ≤
        productCutoffIndex T (Fintype.card ι) := by
  let k := Fintype.card ι
  let W : ℝ := productCutoffScale T k
  let A : ℝ := (T : ℝ) + 1 / 2
  let B : ℝ := (T : ℝ) + 1
  let P : ℕ := ∏ i, x i
  let S : ℕ := ∑ i, productCutoffCoordinate T k (x i)
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hA : 0 < A := by dsimp [A]; linarith
  have hAone : 1 ≤ A := by dsimp [A]; linarith
  have hB : 0 < B := by dsimp [B]; linarith
  have hW : W = 2 * B * ((k : ℝ) + 1) := by simp [W, productCutoffScale, B]
  have hWpos : 0 < W := by rw [hW]; positivity
  have hP : (0 : ℝ) < P := by
    exact_mod_cast (prod_pos (fun i _ => hx i) : 0 < ∏ i, x i)
  have hlog : (∑ i, W * Real.log (x i)) = W * Real.log P := by
    rw [← mul_sum, Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hx i).ne')]
  have hSupper : (S : ℝ) ≤ W * Real.log P := by
    rw [← hlog]
    simp only [S, Nat.cast_sum]
    apply sum_le_sum
    intro i _
    exact Nat.floor_le (mul_nonneg hWpos.le (Real.log_natCast_nonneg _))
  have hSlower : W * Real.log P ≤ (S : ℝ) + k := by
    rw [← hlog]
    calc
      _ ≤ ∑ i, ((productCutoffCoordinate T k (x i) : ℝ) + 1) :=
        sum_le_sum (fun i _ => (Nat.lt_floor_add_one (W * Real.log (x i))).le)
      _ = _ := by simp [S, k, sum_add_distrib]
  constructor
  · intro h
    have hPA : (P : ℝ) ≤ A := by
      have hpT : (P : ℝ) ≤ T := by exact_mod_cast h
      dsimp [A]; linarith
    apply Nat.le_floor
    exact hSupper.trans (mul_le_mul_of_nonneg_left (Real.strictMonoOn_log.monotoneOn hP hA hPA) hWpos.le)
  · intro h
    by_contra! hfail
    have hBP : B ≤ (P : ℝ) := by
      dsimp [B]
      exact_mod_cast (show T + 1 ≤ P from Nat.succ_le_of_lt hfail)
    have hgap : 1 / (2 * B) ≤ Real.log B - Real.log A := by
      rw [← Real.log_div hB.ne' hA.ne']
      have hgap := Real.one_sub_inv_le_log_of_pos (div_pos hB hA)
      convert hgap using 1
      rw [inv_div]
      field_simp [hB.ne']
      dsimp [A, B]
      ring
    have hm : W * (1 / (2 * B)) = (k : ℝ) + 1 := by rw [hW]; field_simp
    have hlower := mul_le_mul_of_nonneg_left hgap hWpos.le
    rw [hm, mul_sub] at hlower
    have hlogBP := mul_le_mul_of_nonneg_left (Real.strictMonoOn_log.monotoneOn hB hP hBP) hWpos.le
    have hSbound : (S : ℝ) ≤ W * Real.log A :=
      (by exact_mod_cast h : (S : ℝ) ≤ (productCutoffIndex T k : ℝ)).trans
        (Nat.floor_le (mul_nonneg hWpos.le (Real.log_nonneg hAone)))
    linarith

theorem productCutoff_fourier {ι : Type*} [Fintype ι] {m T : ℕ} [NeZero m]
    (hT : 1 ≤ T) (hindex : productCutoffIndex T (Fintype.card ι) + 1 < m) :
    ∃ a : ZMod m → ℂ, (∑ j, ‖a j‖) ≤ 3 + 2 * Real.log m ∧
      ∀ x : ι → ℕ, (∀ i, 0 < x i) →
        (∑ i, productCutoffCoordinate T (Fintype.card ι) (x i)) + 1 < m →
        (if (∏ i, x i) ≤ T then (1 : ℂ) else 0) =
          ∑ j, a j * ∏ i, Dyadic2k.RI.boxPhase j (productCutoffCoordinate T (Fintype.card ι) (x i)) := by
  obtain ⟨a, ha, hrep⟩ := Dyadic2k.RI.box_cut_fourier hindex
  refine ⟨a, ha, ?_⟩
  intro x hx hm
  simp only [prod_le_iff_sum_cutoffCoordinate_le hT x hx, hrep _ hm]
  apply sum_congr rfl
  intro j _
  congr 1
  unfold Dyadic2k.RI.boxPhase
  rw [Nat.cast_sum, sum_mul, ← sum_neg_distrib]
  generalize (univ : Finset ι) = I
  induction I using Finset.cons_induction with
  | empty => simp
  | cons i I hi ih => rw [sum_cons, prod_cons, AddChar.map_add_eq_mul, ih]

  
theorem ProductTestBound.restrict_product_le {ι X Y : Type*} [Fintype ι]
    {S : Finset X} {coord : ι → X → Y} {w : X → ℂ} {C : ℝ}
    (h : ProductTestBound univ S coord w C) (v : ι → Y → ℕ)
    {m T : ℕ} [NeZero m] (hT : 1 ≤ T) (hindex : productCutoffIndex T (Fintype.card ι) + 1 < m)
    (hv : ∀ x ∈ S, ∀ i, 0 < v i (coord i x))
    (hscore : ∀ x ∈ S,
      (∑ i, productCutoffCoordinate T (Fintype.card ι) (v i (coord i x))) + 1 < m) :
    ProductTestBound univ S coord (fun x => w x * (if (∏ i, v i (coord i x)) ≤ T then 1 else 0))
      ((3 + 2 * Real.log m) * C) := by
  obtain ⟨a, ha, hrep⟩ := productCutoff_fourier (ι := ι) hT hindex
  let φ (j : ZMod m) (i : ι) (y : Y) :=
    Dyadic2k.RI.boxPhase j (productCutoffCoordinate T (Fintype.card ι) (v i y))
  have hφ (j : ZMod m) (i : ι) (y : Y) : ‖φ j i y‖ = 1 := by
    simp [φ, Dyadic2k.RI.boxPhase, ZMod.stdAddChar_apply]
  intro f hf
  let term (j : ZMod m) (x : X) := w x * ∏ i, φ j i (coord i x) * f i (coord i x)
  have ht (j : ZMod m) : ‖∑ x ∈ S, term j x‖ ≤ C :=
    h (fun i y => φ j i y * f i y) (by intro i hi y; simpa [norm_mul, hφ] using hf i hi y)
  have hexpand :
      (∑ x ∈ S, w x * (if (∏ i, v i (coord i x)) ≤ T then (1 : ℂ) else 0) *
        ∏ i, f i (coord i x)) = ∑ j, a j * ∑ x ∈ S, term j x := by
    calc
      _ = ∑ x ∈ S, ∑ j, a j * term j x := by
        apply sum_congr rfl
        intro x hx
        rw [hrep (fun i => v i (coord i x)) (hv x hx) (hscore x hx), mul_sum, sum_mul]
        apply sum_congr rfl
        intro j _
        simp only [term, prod_mul_distrib, φ]
        ring
      _ = _ := by rw [sum_comm]; simp only [mul_sum]
  rw [hexpand]
  calc
    _ ≤ ∑ j, ‖a j * (∑ x ∈ S, term j x)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖a j‖ * C := by
      simp only [norm_mul]
      exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ht j) (norm_nonneg _))
    _ = (∑ j, ‖a j‖) * C := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right ha h.nonneg

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLQuarterModulusCutoff

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset

 
 
theorem abl_quarter_modulusCutoff_log {H : ℝ} (hH : 1 < H) (hlog : 1 ≤ Real.log H) {T U : ℕ}
    (hTU : T ≤ U) (hUH : (U : ℝ) ≤ H) :
    4 + 2 * Real.log (productCutoffModulus T 2 U) ≤ 60 * Real.log H := by
  have hH₁ : 1 ≤ H := hH.le
  have hH₀ : 0 < H := zero_lt_one.trans hH
  have hm : (0 : ℝ) < (productCutoffModulus T 2 U : ℕ) := by
    unfold productCutoffModulus
    positivity
  have hU : (U : ℝ) + 1 ≤ 2 * H := by linarith only [hUH,hH₁]
  have hb : ((productCutoffModulus T 2 U : ℕ) : ℝ) ≤ 20 * (2 * H) ^ (2 : ℕ) := by
    have hh := productCutoffModulus_le (k := 2) hTU
    have hh' : ((productCutoffModulus T 2 U : ℕ) : ℝ) ≤ 20 * ((U : ℝ) + 1) ^ (2 : ℕ) := by
      exact_mod_cast hh
    exact hh'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU _) (by norm_num))
  have h := Real.log_le_log hm hb
  rw [Real.log_mul (by norm_num) (by positivity : (2 * H) ^ (2 : ℕ) ≠ 0),Real.log_pow,
    Real.log_mul (by norm_num) hH₀.ne'] at h
  have h20 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,h20,h2,hlog]

 

 
theorem norm_abl_quarter_modulusCutoff_le {ι : Type*}
    (S : Finset ι) (v r : ι → ℕ) (w : ι → ℂ) {T U : ℕ}
    (hT : 1 ≤ T) (hTU : T ≤ U)
    (hS : ∀ i ∈ S, 0 < v i ∧ v i ≤ U ∧ 0 < r i ∧ r i ≤ U)
    {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ (g b : ℕ → ℂ), (∀ u, ‖g u‖ ≤ 1) → (∀ u, ‖b u‖ ≤ 1) →
      ‖∑ i ∈ S, w i * g (v i) * b (r i)‖ ≤ C) :
    ‖∑ i ∈ S, w i * (if T < v i * r i then 1 else 0)‖ ≤
      (4 + 2 * Real.log (productCutoffModulus T 2 U)) * C := by
  classical
  let A := productCutoffModulus T 2 U
  have hA : 0 < A := by unfold A productCutoffModulus; positivity
  letI : NeZero A := ⟨hA.ne'⟩
  have hIndex : productCutoffIndex T (Fintype.card (Fin 2)) + 1 < A := by
    simpa only [Fintype.card_fin] using productCutoffIndex_lt_modulus (k := 2) hT hTU
  obtain ⟨a, ha, hrep⟩ := productCutoff_fourier (ι := Fin 2) hT hIndex
  let φ (j : ZMod A) (u : ℕ) := Dyadic2k.RI.boxPhase j (productCutoffCoordinate T 2 u)
  have hφ (j : ZMod A) (u : ℕ) : ‖φ j u‖ ≤ 1 := by
    simp [φ, Dyadic2k.RI.boxPhase, ZMod.stdAddChar_apply]
  have hLow (i : ι) (hi : i ∈ S) :
      (if v i * r i ≤ T then (1 : ℂ) else 0) = ∑ j, a j * (φ j (v i) * φ j (r i)) := by
    let x : Fin 2 → ℕ := ![v i, r i]
    have hx₀ (e : Fin 2) : 0 < x e := by fin_cases e <;> simp [x, (hS i hi).1, (hS i hi).2.2.1]
    have hxU (e : Fin 2) : x e ≤ U := by fin_cases e <;> simp [x, (hS i hi).2.1, (hS i hi).2.2.2]
    have h := hrep x hx₀ (sum_productCutoffCoordinate_lt_modulus T U x hxU)
    simpa [x, φ, Fin.prod_univ_two] using h
  have hEq : (∑ i ∈ S, w i * (if v i * r i ≤ T then (1 : ℂ) else 0)) =
      ∑ j, a j * ∑ i ∈ S, w i * φ j (v i) * φ j (r i) := by
    calc
      _ = ∑ i ∈ S, ∑ j, a j * (w i * φ j (v i) * φ j (r i)) := by
        apply sum_congr rfl
        intro i hi
        rw [hLow i hi, mul_sum]
        exact sum_congr rfl (by intro j _; ring)
      _ = _ := by rw [sum_comm]; simp_rw [mul_sum]
  have hLowB : ‖∑ i ∈ S, w i * (if v i * r i ≤ T then (1 : ℂ) else 0)‖ ≤
      (3 + 2 * Real.log A) * C := by
    rw [hEq]
    calc
      _ ≤ ∑ j, ‖a j‖ * C := (norm_sum_le _ _).trans (sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hB (φ j) (φ j) (hφ j) (hφ j)) (norm_nonneg _))
      _ = (∑ j, ‖a j‖) * C := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right ha hC
  have hHigh : (∑ i ∈ S, w i * (if T < v i * r i then (1 : ℂ) else 0)) =
      (∑ i ∈ S, w i) - ∑ i ∈ S, w i * (if v i * r i ≤ T then (1 : ℂ) else 0) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : v i * r i ≤ T
    · simp [h,not_lt_of_ge h]
    · simp [h,lt_of_not_ge h]
  have hPlain : ‖∑ i ∈ S, w i‖ ≤ C := by simpa using hB 1 1 (by simp) (by simp)
  rw [hHigh]
  exact (norm_sub_le _ _).trans ((add_le_add hPlain hLowB).trans_eq (by ring))

end Goldbach.Dyadic2k.HighModulus
end

/- Source module HBRectangles

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def hbPairs (D : ℕ) :=
  ((Ioc 0 D).product (Ioc 0 D)).filter (fun p => p.1 * p.2 ∈ oddInterval 0 D)

def hbTest (S : Finset (ℕ × ℕ)) (s t : ℕ → ℕ) (piece α β : ℕ → ℝ) (u v : ℕ → ℂ) : ℂ :=
  ∑ p ∈ S, ((α p.1 * β p.2 * piece (p.1*p.2) : ℝ) : ℂ) *
    u (p.1 * s p.2) * v (t p.2)

theorem hb_remove_lower {T D : ℕ} (hT : 1 ≤ T) (hTD : T ≤ D)
    (S : Finset (ℕ × ℕ)) (hS : S ⊆ hbPairs D)
    (hkeep : ∀ p ∈ hbPairs D, T < p.1*p.2 → p ∈ S)
    (s t : ℕ → ℕ) (hst : ∀ b : ℕ, 0 < b → b = s b * t b)
    (piece α β : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ u v : ℕ → ℂ, (∀ a, ‖u a‖ ≤ 1) → (∀ a, ‖v a‖ ≤ 1) →
      ‖hbTest S s t piece α β u v‖ ≤ C) :
    |weightedError (oddInterval T D) (divisorConvolution α β) piece| ≤
      (4 + 2 * Real.log (productCutoffModulus T 2 D)) * C := by
  classical
  let x (p : ℕ × ℕ) := p.1 * s p.2
  let y (p : ℕ × ℕ) := t p.2
  let w (p : ℕ × ℕ) : ℂ := ((α p.1 * β p.2 * piece (p.1*p.2) : ℝ) : ℂ)
  have hi (p : ℕ × ℕ) (hp : p ∈ hbPairs D) : x p * y p = p.1 * p.2 := by
    have hb := (mem_Ioc.mp (mem_product.mp (mem_filter.mp hp).1).2).1
    exact (Nat.mul_assoc _ _ _).trans (congrArg (p.1 * ·) (hst _ hb).symm)
  have hs (p : ℕ × ℕ) (hp : p ∈ S) :
      0 < x p ∧ x p ≤ D ∧ 0 < y p ∧ y p ≤ D := by
    have hp := hS hp
    have h := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).2).1
    rw [← hi p hp] at h
    have h₀ := Nat.pos_of_ne_zero (show x p ≠ 0 by intro he; rw [he,zero_mul] at h; omega)
    have h₁ := Nat.pos_of_ne_zero (show y p ≠ 0 by intro he; rw [he,mul_zero] at h; omega)
    exact ⟨h₀, (Nat.le_mul_of_pos_right _ h₁).trans h.2,
      h₁,(Nat.le_mul_of_pos_left _ h₀).trans h.2⟩
  have ha := norm_abl_quarter_modulusCutoff_le S x y w hT hTD hs hC htest
  have he : S.filter (fun p => T < x p * y p) =
      ((Ioc 0 D).product (Ioc 0 D)).filter (fun p => p.1*p.2 ∈ oddInterval T D) := by
    ext p
    rw [mem_filter]
    constructor
    · rintro ⟨hp,ht⟩
      have hp := hS hp
      rw [hi _ hp] at ht
      obtain ⟨ha,hb⟩ := mem_filter.mp hp
      obtain ⟨hh,ho⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨ha,mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht,(mem_Ioc.mp hh).2⟩,ho⟩⟩
    · intro hp
      obtain ⟨ha,hb⟩ := mem_filter.mp hp
      obtain ⟨hh,ho⟩ := mem_filter.mp hb
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hh
      have hz : p ∈ hbPairs D :=
        mem_filter.mpr ⟨ha,mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hl,hu⟩,ho⟩⟩
      exact ⟨hkeep _ hz hl,by rwa [hi _ hz]⟩
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,he] at ha
  rw [weightedError_convolution_pairs]
  simpa only [w,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] using ha

def hbD (k : ℕ) := ⌊((2^k : ℕ) : ℝ) ^ (14/25 : ℝ)⌋₊
def hbT (k : ℕ) := ⌊((2^k : ℕ) : ℝ) ^ (49999/100000 : ℝ)⌋₊

theorem hb_modulus_ranges (k : ℕ) :
    1 ≤ hbT k ∧ hbT k ≤ hbD k ∧ highModuliAbove (49999/100000) k ⊆ highModuli k := by
  have hH : (1 : ℝ) ≤ ((2^k : ℕ) : ℝ) := by
    exact_mod_cast (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2))
  refine ⟨Nat.le_floor (by simp only [Nat.cast_one]; exact Real.one_le_rpow hH (by norm_num)),
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH (by norm_num)),?_⟩
  have hlow := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH
    (show (499/1000:ℝ) ≤ 49999/100000 by norm_num))
  intro r hr
  obtain ⟨hr,ho⟩ := mem_filter.mp hr
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hr
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlow.trans_lt h₁,h₂⟩,ho⟩

 

 
def hbOneTest (J k : ℕ) (piece : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ x : ℝ, 332/1000 ≤ x ∧ x ≤ 14/25 ∧ ∀ α β : ℕ → ℝ,
    FactorPair J k x α β →
    ∃ (S : Finset (ℕ × ℕ)) (s t : ℕ → ℕ),
      S ⊆ hbPairs (hbD k) ∧
      (∀ p ∈ hbPairs (hbD k), hbT k < p.1*p.2 → p ∈ S) ∧
      (∀ b : ℕ, 0 < b → b = s b * t b) ∧
      ∀ u v : ℕ → ℂ, (∀ a, ‖u a‖ ≤ 1) → (∀ a, ‖v a‖ ≤ 1) →
        ‖hbTest S s t piece α β u v‖ ≤ C

def hbCost (J k : ℕ) (C : ℝ) :=
  (1+(k:ℝ))^J * ((4+2*Real.log (productCutoffModulus (hbT k) 2 (hbD k))) * C)

theorem hb_one_piece {J k : ℕ} {piece c : ℕ → ℝ} {C : ℝ}
    (hc : HasRequiredSplittings J k c) (hC : 0 ≤ C) (ht : hbOneTest J k piece C) :
    |weightedError (highModuliAbove (49999/100000) k) c piece| ≤ hbCost J k C := by
  obtain ⟨hT,hTD,hsub⟩ := hb_modulus_ranges k
  obtain ⟨x,hx,hx',h⟩ := ht
  obtain ⟨N,b,α,β,hb,hm,hn,hs⟩ := hc x hx hx'
  have hp : 1 ≤ productCutoffModulus (hbT k) 2 (hbD k) := by
    unfold productCutoffModulus
    exact Nat.succ_le_of_lt (by positivity)
  have hh := Real.log_nonneg (show (1:ℝ) ≤ (productCutoffModulus (hbT k) 2 (hbD k) : ℝ)
    by exact_mod_cast hp)
  unfold hbCost
  refine abs_weightedError_le_of_factorization (b := b) (α := α) (β := β)
    (fun r hr => hs r (hsub hr)) hb (by positivity) ?_
  intro i
  obtain ⟨S,s,t,hS,hkeep,hst,htest⟩ := h (α i) (β i) ⟨hm i,hn i⟩
  exact hb_remove_lower hT hTD S hS hkeep s t hst piece (α i) (β i) hC htest

 
 
def hbBoxEstimates (F : ℕ → ℕ → ℝ) : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∃ (l : ℕ) (piece : Fin l → ℕ → ℝ) (C : Fin l → ℝ),
      (∀ r ∈ highModuliAbove (49999/100000) k, F (2^k) r = ∑ i, piece i r) ∧
      (∀ i, 0 ≤ C i ∧ hbOneTest J k (piece i) (C i)) ∧
      (∑ i, hbCost J k (C i)) ≤ ε * scale k

theorem hb_tuples_of_boxes {F : ℕ → ℕ → ℝ} (h : hbBoxEstimates F) :
    HBTupleSaving F := by
  intro hg J ε he
  filter_upwards [h hg J ε he] with k hk c hc
  obtain ⟨l,p,C,hp,hC,hs⟩ := hk
  exact (abs_weightedError_le_of_piece_bounds (c := c) hp fun i =>
    hb_one_piece hc.2 (hC i).1 (hC i).2).trans hs

theorem frozen_of_separated_boxes
    (h₂ : hbBoxEstimates hbPairError) (h₄ : hbBoxEstimates hbQuadError) : Frozen :=
  frozen_of_two_tuple_bounds (hb_tuples_of_boxes h₂) (hb_tuples_of_boxes h₄)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3TypeDefs

-/
section
open ArithmeticFunction
open scoped ArithmeticFunction.zeta

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r3Cut (H : ℕ) : ℕ := ⌊(H : ℝ) ^ (561/1000 : ℝ)⌋₊

def r3Short (H : ℕ) (A : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ r3Cut H then A n else 0, by simp⟩

def r3Long (H : ℕ) (A : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ r3Cut H then 0 else A n, by simp⟩

def r3PairShort (H r : ℕ) : ℝ :=
  hbCentered H r (r3Short H log * truncatedMoebius (Nat.sqrt H))

def r3QuadShort (H r : ℕ) : ℝ :=
  let M := truncatedMoebius (Nat.sqrt H)
  hbCentered H r ((r3Short H log * M) * (r3Short H (ζ : ArithmeticFunction ℝ) * M))

theorem r3Short_add_long (H : ℕ) (A : ArithmeticFunction ℝ) :
    r3Short H A + r3Long H A = A := by
  ext n
  rw [ArithmeticFunction.add_apply]
  change (if n ≤ r3Cut H then A n else 0) + (if n ≤ r3Cut H then 0 else A n) = A n
  by_cases h : n ≤ r3Cut H <;> simp [h]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLRoughSWScales

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Filter Asymptotics

noncomputable section

def ablRoughCutoff (H : ℝ) : ℝ := Real.exp (Real.log H / Real.log (Real.log H) ^ 2)

def ablRoughPrimeBound (H : ℝ) : ℕ := ⌊ablRoughCutoff H⌋₊

theorem abl_eventually_logPower_mul_le_rpow (J : ℕ) {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ H : ℝ in atTop, C * Real.log H ^ J ≤ H ^ η := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop (J : ℝ) hη).bound (inv_pos.mpr hC),
    eventually_ge_atTop (1 : ℝ)] with H h hH
  have hr : Real.log H ^ J ≤ C⁻¹ * H ^ η := by
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hH) _),
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hH) _), ← Real.rpow_natCast] using h
  exact (mul_le_mul_of_nonneg_left hr hC.le).trans_eq (by rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul])

  
theorem abl_eventually_logPower_le_roughCutoff (J : ℕ) {C : ℝ} (_hC : 0 < C) :
    ∀ᶠ H : ℝ in atTop, C * Real.log H ^ J ≤ ablRoughCutoff H := by
  have hLp := Real.tendsto_log_atTop.eventually_ge_atTop C
  have hUp := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1
  have hB := Real.tendsto_log_atTop.eventually
    (abl_eventually_logPower_mul_le_rpow 3 (C := (J + 1 : ℝ)) (η := (1 : ℝ)) (by positivity) (by norm_num))
  filter_upwards [hLp, hUp, hB, eventually_gt_atTop (1 : ℝ)] with H hCL hU hB' hH
  let L := Real.log H
  let U := Real.log L
  have hL₀ : 0 < L := Real.log_pos hH
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  rw [Real.rpow_one] at hB'
  calc
    _ ≤ L ^ (J + 1) := by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right hCL (pow_nonneg hL₀.le _)).trans_eq (by ring)
    _ = Real.exp ((J + 1 : ℝ) * U) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL₀, Nat.cast_add, Nat.cast_one, mul_comm]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      apply (le_div_iff₀ (pow_pos hU₀ 2)).mpr
      exact (show (J + 1 : ℝ) * U * U ^ 2 = (J + 1 : ℝ) * U ^ 3 by ring).trans_le hB'

theorem abl_eventually_roughSW_scales {η : ℝ} (hη : 0 < η) (u J : ℕ) :
    ∀ᶠ H : ℝ in atTop, ∀ (q X : ℕ), 0 < q → (q : ℝ) ≤ Real.log H ^ u → H ^ η ≤ (X : ℝ) →
      let A : ℕ := ⌊H ^ (η / 2)⌋₊
      let L := Real.log H
      0 < A ∧ A ≤ X ∧ (η / 4) * L ≤ Real.log (A : ℝ) ∧
        (η / 4) * L ≤ Real.log (2 * ((X / A : ℕ) : ℝ)) ∧
        Real.log (2 * (q : ℝ)) ≤ 2 * L ∧ (q : ℝ) * A ≤ (X : ℝ) / L ^ J := by
  have hsmall := abl_eventually_logPower_mul_le_rpow (u + J) (C := 1) (by norm_num) (half_pos hη)
  have hqsmall := abl_eventually_logPower_mul_le_rpow u (C := 1) (η := (1 : ℝ)) (by norm_num) (by norm_num)
  have hpower := (tendsto_rpow_atTop (show 0 < η / 4 by positivity)).eventually_ge_atTop (2 : ℝ)
  filter_upwards [hsmall, hqsmall, hpower, eventually_ge_atTop (2 : ℝ)] with H hsmall hqsmall hpower hH q X hq₀ hq hX
  dsimp only
  let A : ℕ := ⌊H ^ (η / 2)⌋₊
  let V := H ^ (η / 4)
  let L := Real.log H
  have hH₀ := zero_lt_two.trans_le hH
  have hL₀ := Real.log_pos (one_lt_two.trans_le hH)
  have hA₁ : (A : ℝ) ≤ H ^ (η / 2) := Nat.floor_le (Real.rpow_nonneg hH₀.le _)
  have hV : 2 ≤ V := hpower
  have hVeq : V ^ 2 = H ^ (η / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH₀.le]
    congr 1
    norm_num
    ring
  have hAV : V ≤ A := by
    have hfloor := Nat.lt_floor_add_one (H ^ (η / 2))
    have hlarge : V + 1 ≤ V ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ V - 2 by linarith) (show 0 ≤ V by linarith)]
    linarith [hVeq.trans_lt hfloor]
  have hA₀ : 0 < A := by exact_mod_cast zero_lt_two.trans_le (hV.trans hAV)
  have hAsqR : (A : ℝ) ^ 2 ≤ (X : ℝ) := by
    calc
      _ ≤ (H ^ (η / 2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hA₁ _
      _ = H ^ η := by rw [← Real.rpow_natCast, ← Real.rpow_mul hH₀.le]; congr 1; norm_num
      _ ≤ _ := hX
  have hAsq : A * A ≤ X := by exact_mod_cast (show (A : ℝ) * (A : ℝ) ≤ X by simpa only [pow_two] using hAsqR)
  have hAdiv : A ≤ X / A := (Nat.le_div_iff_mul_le hA₀).mpr hAsq
  have hAX : A ≤ X := hAdiv.trans (Nat.div_le_self _ _)
  have hLogA : (η / 4) * L ≤ Real.log (A : ℝ) := by
    have he := Real.log_le_log (zero_lt_two.trans_le hV) hAV
    simpa only [V, Real.log_rpow hH₀] using he
  have hLogX : (η / 4) * L ≤ Real.log (2 * ((X / A : ℕ) : ℝ)) := by
    apply hLogA.trans (Real.log_le_log (by exact_mod_cast hA₀) ?_)
    have hr : (A : ℝ) ≤ ((X / A : ℕ) : ℝ) := by exact_mod_cast hAdiv
    linarith [Nat.cast_nonneg (α := ℝ) (X / A)]
  have hLogq : Real.log (2 * (q : ℝ)) ≤ 2 * L := by
    have hqH : (q : ℝ) ≤ H := hq.trans (by simpa only [one_mul, Real.rpow_one] using hqsmall)
    calc
      _ ≤ Real.log (2 * H) := Real.log_le_log (by positivity) (by gcongr)
      _ = Real.log 2 + L := Real.log_mul (by norm_num) hH₀.ne'
      _ ≤ _ := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hH]
  refine ⟨hA₀, hAX, hLogA, hLogX, hLogq, ?_⟩
  apply (le_div_iff₀ (pow_pos hL₀ _)).mpr
  calc
    _ ≤ L ^ u * (H ^ (η / 2)) * L ^ J := by gcongr
    _ = L ^ (u + J) * (H ^ (η / 2)) := by rw [pow_add]; ring
    _ ≤ H ^ (η / 2) * H ^ (η / 2) := mul_le_mul_of_nonneg_right (by simpa only [one_mul] using hsmall) (by positivity)
    _ = H ^ η := by rw [← Real.rpow_add hH₀, add_halves]
    _ ≤ _ := hX

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3Wall

-/
section
open Finset Filter

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r3Rho (H W : ℕ) : ℝ := (Real.log H ^ W)⁻¹

def r3Wall (H W C : ℕ) : Finset ℕ :=
  (Ico 1 H).filter (fun v => ∃ w ∈ v.divisors,
    (C:ℝ)/(1+r3Rho H W)^2 < (w:ℝ) ∧ w ≤ C)

def r3Walls (H W : ℕ) : Finset ℕ :=
  r3Wall H W (r3Cut H) ∪ r3Wall H W (Nat.sqrt H)

theorem r3_walls_subset (H W : ℕ) : r3Walls H W ⊆ Ico 1 H :=
  union_subset (filter_subset _ _) (filter_subset _ _)

theorem r3_wall_cross {H W C v s t s' t' : ℕ} (hv : v ∈ Ico 1 H)
    (hd : s*t ∣ v) (hw : s*t ≤ C) (hw' : C < s'*t')
    (hs : (s':ℝ) ≤ (1+r3Rho H W)*s) (ht : (t':ℝ) ≤ (1+r3Rho H W)*t) :
    v ∈ r3Wall H W C := by
  have hL := Real.log_natCast_nonneg H
  have hρ : 0 ≤ r3Rho H W := by unfold r3Rho; positivity
  refine mem_filter.mpr ⟨hv,s*t,Nat.mem_divisors.mpr ⟨hd,Nat.ne_of_gt (mem_Ico.mp hv).1⟩,?_,hw⟩
  rw [div_lt_iff₀ (by positivity), Nat.cast_mul]
  exact (show (C:ℝ) < (s':ℝ)*t' by exact_mod_cast hw').trans_le
    ((mul_le_mul hs ht (by positivity) (by positivity)).trans_eq (by ring))

private theorem wall_slot_width {C : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hC : 1 ≤ ρ * C) :
    ((Ioc ⌊(C:ℝ)/(1+ρ)^2⌋₊ C).card:ℝ) ≤ 4 * ρ * C := by
  let b := (C:ℝ)/(1+ρ)^2
  have hD : 1 ≤ (1+ρ)^2 := one_le_pow₀ (le_add_of_nonneg_right hρ)
  have hD' : (1+ρ)^2 ≤ 1 + 3*ρ := by nlinarith
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b ≤ C := div_le_self (by positivity) hD
  have ht : (C:ℝ) ≤ b + 3 * ρ * C := by
    calc
      _ = b * (1+ρ)^2 := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ b * (1+3*ρ) := mul_le_mul_of_nonneg_left hD' hb
      _ = b + 3*ρ*b := by ring
      _ ≤ b + 3*ρ*C := by gcongr
  rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_le_of_le hb')]
  change (C:ℝ) - ⌊b⌋₊ ≤ _
  linarith [Nat.lt_floor_add_one b]

theorem r3_wall_card_finite (H W C : ℕ) (hρ' : r3Rho H W ≤ 1)
    (hC : 1 ≤ r3Rho H W * C) :
    ((r3Wall H W C).card : ℝ) ≤ 16 * r3Rho H W * H := by
  let ρ := r3Rho H W
  have hL := Real.log_natCast_nonneg H
  have hρ : 0 ≤ ρ := by unfold ρ r3Rho; positivity
  have hCp : 0 < (C:ℝ) := by
    by_contra! hc
    exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hρ hc) (zero_lt_one.trans_le hC)
  let A := Ioc ⌊(C:ℝ)/(1+ρ)^2⌋₊ C
  let B := Ioc 0 ⌊4*(H:ℝ)/C⌋₊
  have hsub : r3Wall H W C ⊆ (A.product B).image (fun p => p.1*p.2) := by
    intro v hv
    obtain ⟨hv,w,hd,hl,hu⟩ := mem_filter.mp hv
    obtain ⟨k,rfl⟩ := (Nat.mem_divisors.mp hd).1
    obtain ⟨hv₀,hvH⟩ := mem_Ico.mp hv
    have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hv₀)
    have hw : w ∈ A := mem_Ioc.mpr ⟨Nat.floor_lt (by positivity) |>.mpr hl, hu⟩
    refine mem_image.mpr ⟨(w,k), mem_product.mpr ⟨hw,mem_Ioc.mpr ⟨hk,Nat.le_floor ?_⟩⟩, rfl⟩
    have hD : (1+ρ)^2 ≤ 4 := by change ρ ≤ 1 at hρ'; nlinarith
    have h4 : (C:ℝ) ≤ w * (4:ℝ) :=
      ((div_lt_iff₀ (by positivity : 0 < (1+ρ)^2)).mp hl).le.trans
       (mul_le_mul_of_nonneg_left hD (by positivity))
    rw [le_div_iff₀ hCp]
    calc
      _ ≤ (k:ℝ) * ((w:ℝ)*4) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 4 * ((w*k : ℕ):ℝ) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hvH.le) (by norm_num)
  have hcard : (r3Wall H W C).card ≤ A.card * B.card :=
    (card_le_card hsub).trans (card_image_le.trans_eq (card_product A B))
  have hB : (B.card:ℝ) ≤ 4*(H:ℝ)/C := by
    simpa [B] using (Nat.floor_le (by positivity : 0 ≤ 4*(H:ℝ)/C))
  refine (show ((r3Wall H W C).card:ℝ) ≤ (A.card:ℝ)*B.card by exact_mod_cast hcard).trans ?_
  refine (mul_le_mul (wall_slot_width hρ hρ' hC) hB (by positivity) (by positivity)).trans_eq ?_
  change 4*ρ*C * (4*(H:ℝ)/C) = 16*ρ*H
  field_simp
  ring

theorem r3_walls_antitone {H : ℕ} (hL : 1 ≤ Real.log H) {W V : ℕ} (h : W ≤ V) :
    r3Walls H V ⊆ r3Walls H W := by
  have hp := zero_lt_one.trans_le hL
  have hρ : r3Rho H V ≤ r3Rho H W :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hL h)
  have hρ' : 0 ≤ r3Rho H V := by unfold r3Rho; positivity
  have hs (C : ℕ) : r3Wall H V C ⊆ r3Wall H W C := by
    intro v hv
    obtain ⟨hv,w,hd,hl,hu⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨hv,w,hd,lt_of_le_of_lt ?_ hl,hu⟩
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hρ 1) _)
  exact union_subset_union (hs _) (hs _)

theorem r3_walls_card (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ((r3Walls H (P+2)).card:ℝ) ≤ (H:ℝ)/(Real.log H)^P := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually (abl_eventually_logPower_mul_le_rpow
    (P+2) (C := 2) (by norm_num) (η := 1/2) (by norm_num)), hL.eventually_ge_atTop 6,
    ht.eventually_gt_atTop 1] with H hH h6 hH'
  change 6 ≤ Real.log H at h6
  change 2*(Real.log H)^(P+2) ≤ (H:ℝ)^(1/2:ℝ) at hH
  have h1 : 1 ≤ Real.log H := by linarith
  have h0 := zero_lt_one.trans_le h1
  have hρ : r3Rho H (P+2) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have hC (C : ℕ) (hc : (H:ℝ)^(1/2:ℝ) < C + 1) : 1 ≤ r3Rho H (P+2) * C := by
    unfold r3Rho
    rw [inv_mul_eq_div, one_le_div (by positivity)]
    linarith [one_le_pow₀ h1 (n := P+2)]
  have hc₁ := hC (r3Cut H) (lt_of_le_of_lt
    (Real.rpow_le_rpow_of_exponent_le hH'.le (show (1/2:ℝ) ≤ 561/1000 by norm_num))
    (Nat.lt_floor_add_one _))
  have hc₂ := hC (Nat.sqrt H) (by
    rw [← Real.sqrt_eq_rpow]
    exact Real.real_sqrt_lt_nat_sqrt_succ)
  have hu : ((r3Walls H (P+2)).card:ℝ) ≤
      ((r3Wall H (P+2) (r3Cut H)).card:ℝ) + (r3Wall H (P+2) (Nat.sqrt H)).card := by
    unfold r3Walls
    exact_mod_cast card_union_le _ _
  refine (hu.trans (add_le_add (r3_wall_card_finite _ _ _ hρ hc₁)
    (r3_wall_card_finite _ _ _ hρ hc₂))).trans ?_
  unfold r3Rho
  rw [pow_add]
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) H)
    (show 0 ≤ (Real.log H)^2 - 32 by nlinarith)]

theorem r3_walls_card_uniform (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ W : ℕ, P+2 ≤ W →
      ((r3Walls H W).card:ℝ) ≤ (H:ℝ)/(Real.log H)^P := by
  filter_upwards [r3_walls_card P, (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with H hc h W hW
  exact le_trans (by exact_mod_cast card_le_card (r3_walls_antitone h hW)) hc

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3Grid

-/
section
open Finset Filter

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r3Bin (H W n : ℕ) : ℕ := ⌊Real.log n / Real.log (1+r3Rho H W)⌋₊

def r3Base (H W i : ℕ) : ℝ := (1+r3Rho H W)^i

def r3Count (H W : ℕ) : ℕ := r3Bin H W H + 1

def r3Fiber (H W i : ℕ) := (Ioc 0 H).filter (fun n => r3Bin H W n = i)

theorem r3_rho_nonneg (H W : ℕ) : 0 ≤ r3Rho H W := by
  have h := Real.log_natCast_nonneg H
  unfold r3Rho
  positivity

theorem r3_rho_pos {H : ℕ} (hH : 1 < H) (W : ℕ) : 0 < r3Rho H W := by
  have h := Real.log_pos (show 1 < (H:ℝ) by exact_mod_cast hH)
  unfold r3Rho
  positivity

theorem r3_base_ge (H W i : ℕ) : 1 ≤ r3Base H W i :=
  one_le_pow₀ (le_add_of_nonneg_right (r3_rho_nonneg _ _))

theorem r3_bin_eq_iff {H : ℕ} (hH : 1 < H) (W : ℕ) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    r3Bin H W n = i ↔ r3Base H W i ≤ n ∧ (n:ℝ) < r3Base H W (i+1) := by
  have hρ := r3_rho_pos hH W
  have hlog := Real.log_pos (show 1 < 1+r3Rho H W by linarith)
  have hn' := Real.log_natCast_nonneg n
  unfold r3Bin r3Base
  rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hlog, div_lt_iff₀ hlog,
    ← Real.log_le_log_iff (x := (1+r3Rho H W)^i) (by positivity) (by positivity),
    ← Real.log_lt_log_iff (x := (n:ℝ)) (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_succ]

theorem r3_bin_lt {H n : ℕ} (W : ℕ) (hn : n ∈ Ioc 0 H) :
    r3Bin H W n < r3Count H W := by
  obtain ⟨hn,hnH⟩ := mem_Ioc.mp hn
  have hd := Real.log_nonneg (show 1 ≤ 1+r3Rho H W from
    le_add_of_nonneg_right (r3_rho_nonneg _ _))
  exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (by exact_mod_cast hnH)) hd))

theorem r3_grid_point {H : ℕ} (hH : 1 < H) (W : ℕ) (n : ℕ) (hn : n ∈ Ioc 0 H) :
    r3Bin H W n < r3Count H W ∧ 1 ≤ r3Base H W (r3Bin H W n) ∧
      r3Base H W (r3Bin H W n) ≤ n ∧ (n:ℝ) ≤ (1+r3Rho H W)*r3Base H W (r3Bin H W n) := by
  obtain ⟨hl,hu⟩ := (r3_bin_eq_iff hH W (mem_Ioc.mp hn).1 _).mp rfl
  refine ⟨r3_bin_lt W hn,r3_base_ge _ _ _,hl,hu.le.trans_eq ?_⟩
  exact pow_succ' _ _

theorem r3_fiber_interval {H : ℕ} (hH : 1 < H) (W i : ℕ) :
    r3Fiber H W i = Ico ⌈r3Base H W i⌉₊ (min (H+1) ⌈r3Base H W (i+1)⌉₊) := by
  ext n
  rw [r3Fiber, mem_filter, mem_Ioc, mem_Ico, lt_min_iff, Nat.lt_succ_iff, Nat.ceil_le, Nat.lt_ceil]
  constructor
  · rintro ⟨⟨hn,h⟩,he⟩
    obtain ⟨hl,hu⟩ := (r3_bin_eq_iff hH W hn i).mp he
    exact ⟨hl,h,hu⟩
  · rintro ⟨hl,h,hu⟩
    have hn : 0 < n := by exact_mod_cast (zero_lt_one.trans_le ((r3_base_ge _ _ _).trans hl))
    exact ⟨⟨hn,h⟩,(r3_bin_eq_iff hH W hn i).mpr ⟨hl,hu⟩⟩

private theorem r3_log_step {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ρ/2 ≤ Real.log (1+ρ) := by
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  field_simp
  nlinarith

theorem r3_count_le {H : ℕ} (hL : 3 ≤ Real.log H) (W : ℕ) :
    (r3Count H W : ℝ) ≤ (Real.log H)^(W+2) := by
  have h1 : 1 ≤ Real.log H := by linarith
  have h0 := zero_lt_one.trans_le h1
  have hρ : 0 < r3Rho H W := by unfold r3Rho; positivity
  have hρ' : r3Rho H W ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have hd := r3_log_step hρ hρ'
  have hd' := (by positivity : 0 < r3Rho H W/2).trans_le hd
  have hq : ((r3Bin H W H):ℝ) ≤ 2 * (Real.log H)^(W+1) := by
    refine (Nat.floor_le (by positivity : 0 ≤ Real.log H / Real.log (1+r3Rho H W))).trans ?_
    rw [div_le_iff₀ hd']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by positivity))
    unfold r3Rho
    rw [pow_succ]
    field_simp
    exact le_rfl
  unfold r3Count
  rw [Nat.cast_succ, pow_succ _ (W+1)]
  nlinarith [one_le_pow₀ h1 (n := W+1)]

theorem r3_grid (W : ℕ) :
    ∀ᶠ H : ℕ in atTop, (r3Count H W : ℝ) ≤ (Real.log H)^(W+2) ∧
      ∀ n ∈ Ioc 0 H, r3Bin H W n < r3Count H W ∧ 1 ≤ r3Base H W (r3Bin H W n) ∧
       r3Base H W (r3Bin H W n) ≤ n ∧ (n:ℝ) ≤ (1+r3Rho H W)*r3Base H W (r3Bin H W n) := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3,
    eventually_gt_atTop 1] with H hl hH
  exact ⟨r3_count_le hl W,r3_grid_point hH W⟩

private theorem r3_power_excess {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (n : ℕ) :
    (1+ρ)^n ≤ 1 + ((2:ℝ)^n-1)*ρ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+ρ)).trans ?_
    have h := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := n)))
      (show 0 ≤ ρ-ρ^2 by nlinarith)
    linarith

theorem r3_grid_width (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, (1+r3Rho H (P+2))^8 ≤ 2 ∧
      (1+r3Rho H (P+2))^8 ≤ 1 + ((Real.log H)^P)⁻¹ := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 16]
    with H h16
  change 16 ≤ Real.log H at h16
  have h1 : 1 ≤ Real.log H := by linarith
  have h0 := zero_lt_one.trans_le h1
  have hρ : r3Rho H (P+2) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have h := r3_power_excess (r3_rho_nonneg _ _) hρ 8
  have ht : ((2:ℝ)^8-1)*r3Rho H (P+2) ≤ ((Real.log H)^P)⁻¹ := by
    unfold r3Rho
    rw [pow_add]
    field_simp
    nlinarith
  have hu := h.trans (add_le_add_right ht 1)
  exact ⟨hu.trans (by linarith [inv_le_one_of_one_le₀ (one_le_pow₀ h1 (n := P))]),hu⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module QuarterBlocks

-/
section
open Finset

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

  
def intervalPart (L U : ℕ) (f : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ Ioc L U then f n else 0, by simp⟩

theorem intervalPart_mul_abs_le (L₁ U₁ L₂ U₂ : ℕ) (f g : ℕ → ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ n ∈ Ioc L₁ U₁, |f n| ≤ A) (hg : ∀ n ∈ Ioc L₂ U₂, |g n| ≤ B) (n : ℕ) :
    |(intervalPart L₁ U₁ f * intervalPart L₂ U₂ g) n| ≤ (n.divisors.card : ℝ) * (A * B) := by
  have hbound (L U : ℕ) (v : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
      (hv : ∀ j ∈ Ioc L U, |v j| ≤ C) (j : ℕ) : |intervalPart L U v j| ≤ C := by
    change |if j ∈ Ioc L U then v j else 0| ≤ C
    split
    · next hj => exact hv j hj
    · simpa using hC
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun d j => intervalPart L₁ U₁ f d * intervalPart L₂ U₂ g j)]
  calc
    _ ≤ ∑ d ∈ n.divisors, |intervalPart L₁ U₁ f d * intervalPart L₂ U₂ g (n / d)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ n.divisors, A * B := by
      apply sum_le_sum
      intro d _
      rw [abs_mul]
      exact mul_le_mul (hbound _ _ _ hA hf _) (hbound _ _ _ hB hg _) (abs_nonneg _) hA
    _ = _ := by simp [nsmul_eq_mul]

theorem intervalPart_mul_support (L₁ U₁ L₂ U₂ : ℕ) (f g : ℕ → ℝ) {n : ℕ}
    (hn : n ∉ Ioc (L₁ * L₂) (U₁ * U₂)) :
    (intervalPart L₁ U₁ f * intervalPart L₂ U₂ g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro p hp
  obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  by_cases h₁ : p.1 ∈ Ioc L₁ U₁
  · by_cases h₂ : p.2 ∈ Ioc L₂ U₂
    · exfalso
      refine hn (mem_Ioc.mpr ⟨?_, ?_⟩)
      · have h₁' := (mem_Ioc.mp h₁).1
        have h₂' := (mem_Ioc.mp h₂).1
        rw [← hprod]
        exact (Nat.mul_le_mul_left L₁ h₂'.le).trans_lt
          (Nat.mul_lt_mul_of_pos_right h₁' (Nat.zero_lt_of_lt h₂'))
      · rw [← hprod]
        exact Nat.mul_le_mul (mem_Ioc.mp h₁).2 (mem_Ioc.mp h₂).2
    · change intervalPart L₁ U₁ f p.1 * (if p.2 ∈ Ioc L₂ U₂ then g p.2 else 0) = 0
      rw [ite_eq_right h₂, mul_zero]
  · change (if p.1 ∈ Ioc L₁ U₁ then f p.1 else 0) * intervalPart L₂ U₂ g p.2 = 0
    rw [ite_eq_right h₁, zero_mul]

theorem sum_intervalPart_mul_weighted (L₁ U₁ L₂ U₂ : ℕ) (f g K : ℕ → ℝ) :
    (∑ p ∈ (Ioc L₁ U₁).product (Ioc L₂ U₂), f p.1 * g p.2 * K (p.1 * p.2)) =
      ∑ n ∈ Ioc (L₁ * L₂) (U₁ * U₂), (intervalPart L₁ U₁ f * intervalPart L₂ U₂ g) n * K n := by
  let pairs (n : ℕ) := n.divisorsAntidiagonal.filter (fun p => p.1 ∈ Ioc L₁ U₁ ∧ p.2 ∈ Ioc L₂ U₂)
  have hlocal (n : ℕ) : (intervalPart L₁ U₁ f * intervalPart L₂ U₂ g) n * K n =
      ∑ p ∈ pairs n, f p.1 * g p.2 * K n := by
    rw [ArithmeticFunction.mul_apply, sum_mul]
    unfold pairs
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    change (if p.1 ∈ Ioc L₁ U₁ then f p.1 else 0) * (if p.2 ∈ Ioc L₂ U₂ then g p.2 else 0) * K n =
      if p.1 ∈ Ioc L₁ U₁ ∧ p.2 ∈ Ioc L₂ U₂ then f p.1 * g p.2 * K n else 0
    by_cases h₁ : p.1 ∈ Ioc L₁ U₁ <;> by_cases h₂ : p.2 ∈ Ioc L₂ U₂ <;>
      simp only [h₁, h₂, true_and, false_and, and_false, ite_true, ite_false, mul_zero, zero_mul]
  simp_rw [hlocal]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.1 * p.2, p⟩) (fun p _ => p.2) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    have hp₁ : 0 < p.1 := Nat.zero_lt_of_lt (mem_Ioc.mp h₁).1
    have hp₂ : 0 < p.2 := Nat.zero_lt_of_lt (mem_Ioc.mp h₂).1
    have hl : L₁ * L₂ < p.1 * p.2 :=
      (Nat.mul_le_mul_left L₁ (mem_Ioc.mp h₂).1.le).trans_lt
        (Nat.mul_lt_mul_of_pos_right (mem_Ioc.mp h₁).1 hp₂)
    have hu : p.1 * p.2 ≤ U₁ * U₂ := Nat.mul_le_mul (mem_Ioc.mp h₁).2 (mem_Ioc.mp h₂).2
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hl, hu⟩,
      mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hp₁ hp₂).ne'⟩, h₁, h₂⟩⟩
  · intro p hp
    exact mem_product.mpr (mem_filter.mp (mem_sigma.mp hp).2).2
  · intro _ _
    rfl
  · intro p hp
    have hprod := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp (mem_sigma.mp hp).2).1).1
    exact congrArg (fun n => (⟨n, p.2⟩ : Σ _ : ℕ, ℕ × ℕ)) hprod
  · intro _ _
    rfl

 
 
theorem sum_four_intervalParts (L₁ U₁ L₂ U₂ L₃ U₃ L₄ U₄ : ℕ)
    (f₁ f₂ f₃ f₄ : ℕ → ℝ) (K : ℕ → ℕ → ℝ) :
    (∑ p ∈ (Ioc L₁ U₁).product (Ioc L₂ U₂), ∑ s ∈ (Ioc L₃ U₃).product (Ioc L₄ U₄),
      (f₁ p.1 * f₂ p.2) * (f₃ s.1 * f₄ s.2 * K (p.1 * p.2) (s.1 * s.2))) =
    ∑ m ∈ Ioc (L₁ * L₂) (U₁ * U₂), ∑ n ∈ Ioc (L₃ * L₄) (U₃ * U₄),
      (intervalPart L₁ U₁ f₁ * intervalPart L₂ U₂ f₂) m *
        ((intervalPart L₃ U₃ f₃ * intervalPart L₄ U₄ f₄) n * K m n) := by
  simp_rw [← mul_sum, sum_intervalPart_mul_weighted L₃ U₃ L₄ U₄ f₃ f₄]
  exact sum_intervalPart_mul_weighted L₁ U₁ L₂ U₂ f₁ f₂ (fun m =>
    ∑ n ∈ Ioc (L₃ * L₄) (U₃ * U₄), (intervalPart L₃ U₃ f₃ * intervalPart L₄ U₄ f₄) n * K m n)

 
 
theorem quarterBlock_short_exponent {a₁ a₂ a₃ a₄ : ℝ}
    (h₁ : 47 / 200 ≤ a₁) (h₂ : 47 / 200 ≤ a₂) (h₃ : 47 / 200 ≤ a₃) (h₄ : 47 / 200 ≤ a₄)
    (htotal : a₁ + a₂ + a₃ + a₄ ≤ 1) :
    47 / 100 ≤ min (a₁ + a₂) (a₃ + a₄) ∧ min (a₁ + a₂) (a₃ + a₄) ≤ 1 / 2 := by
  refine ⟨le_min (by linarith) (by linarith), ?_⟩
  by_cases h : a₁ + a₂ ≤ 1 / 2
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

private theorem exists_sum_between {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hcap : ∀ i ∈ s, a i ≤ L) (htotal : L ≤ ∑ i ∈ s, a i) :
    ∃ t ⊆ s, L ≤ (∑ i ∈ t, a i) ∧ (∑ i ∈ t, a i) ≤ 2 * L := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty] at htotal
    exact ⟨∅, subset_rfl, by simpa using htotal, by simp; linarith⟩
  | @insert i s hi ih =>
    by_cases h : L ≤ ∑ j ∈ s, a j
    · obtain ⟨t, ht, hlow, hupp⟩ := ih (fun j hj => hcap j (mem_insert_of_mem hj)) h
      exact ⟨t, ht.trans (subset_insert _ _), hlow, hupp⟩
    · refine ⟨insert i s, subset_rfl, htotal, ?_⟩
      have hi' := hcap i (mem_insert_self _ _)
      rw [sum_insert hi]
      linarith

 

 
theorem exists_balanced_blocks_or_long_slot {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) {L : ℝ} (hL : 0 ≤ L) (htotal : 3 * L ≤ ∑ i ∈ s, a i) :
    (∃ t ⊆ s, let ν := min (∑ i ∈ t, a i) (∑ i ∈ s \ t, a i)
      L ≤ ν ∧ ν ≤ (∑ i ∈ s, a i) / 2) ∨
    ∃ i ∈ s, (∑ j ∈ s, a j) - L < a i := by
  classical
  by_cases hlong : ∃ i ∈ s, (∑ j ∈ s, a j) - L < a i
  · exact Or.inr hlong
  left
  suffices ∃ t ⊆ s, L ≤ (∑ i ∈ t, a i) ∧ (∑ i ∈ t, a i) ≤ (∑ i ∈ s, a i) - L by
    obtain ⟨t, ht, hlow, hupp⟩ := this
    have hsplit := Finset.sum_sdiff (f := a) ht
    refine ⟨t, ht, le_min hlow (by linarith), ?_⟩
    by_cases h : (∑ i ∈ t, a i) ≤ (∑ i ∈ s \ t, a i)
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right (le_of_not_ge h)]; linarith
  by_cases hmid : ∃ i ∈ s, L ≤ a i
  · obtain ⟨i, hi, ha⟩ := hmid
    have hupper : a i ≤ (∑ j ∈ s, a j) - L := le_of_not_gt (fun h => hlong ⟨i, hi, h⟩)
    exact ⟨{i}, singleton_subset_iff.mpr hi, by simpa using ha, by simpa using hupper⟩
  · have hcap (i : ι) (hi : i ∈ s) : a i ≤ L := le_of_lt (lt_of_not_ge (fun h => hmid ⟨i, hi, h⟩))
    obtain ⟨t, ht, hlo, hup⟩ := exists_sum_between s a hL hcap (by linarith)
    exact ⟨t, ht, hlo, by linarith⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module HBSelection

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι]

 

 
theorem hbTwo_long_inner {s t : Finset ι} {a : ι → ℝ}
    (hc : s.card ≤ 4) (ht : t ⊆ s)
    (ha : ∀ i ∈ s, a i ≤ 561 / 1000)
    (hlo : 999 / 1000 ≤ ∑ i ∈ s, a i)
    (hmin : 333 / 1000 ≤ ∑ i ∈ t, a i) :
    ∃ i ∈ t, 146 / 1000 ≤ a i := by
  by_contra! h
  have h₀ : 0 < t.card := by
    by_contra! hh
    have : t = ∅ := card_eq_zero.mp (by omega)
    rw [this, sum_empty] at hmin
    norm_num at hmin
  have ht' : (∑ i ∈ t, a i) < (t.card : ℝ) * (146 / 1000) := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_lt_sum_of_nonempty (card_pos.mp h₀) h)
  have hs : (∑ i ∈ s \ t, a i) ≤ ((s \ t).card : ℝ) * (561 / 1000) := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := s \ t) (g := fun _ => (561 / 1000 : ℝ))
        (fun i hi => ha i (mem_sdiff.mp hi).1))
  have hc' : ((s \ t).card : ℝ) + (t.card : ℝ) ≤ 4 := by
    exact_mod_cast (show (s \ t).card + t.card ≤ 4 by rw [card_sdiff_add_card_eq_card ht]; exact hc)
  have ht₃ : 3 ≤ t.card := by
    by_contra! hh
    have ht₂ : (t.card : ℝ) ≤ 2 := by exact_mod_cast (show t.card ≤ 2 by omega)
    linarith only [ht₂, ht', hmin]
  have ht₃' : (3 : ℝ) ≤ t.card := by exact_mod_cast ht₃
  linarith only [ht', hs, hc', ht₃', hlo, sum_sdiff ht (f := a)]

 
 
theorem hbTwo_select {s : Finset ι} {a : ι → ℝ}
    (hc : s.card ≤ 4) (hlo : 999 / 1000 ≤ ∑ i ∈ s, a i)
    (hhi : (∑ i ∈ s, a i) ≤ 1) :
    (∃ i ∈ s, 561 / 1000 < a i ∧ (∑ j ∈ s \ {i}, a j) < 439 / 1000) ∨
    ∃ t ⊆ s, (333 / 1000 ≤ ∑ i ∈ t, a i) ∧
      (∑ i ∈ t, a i) ≤ (∑ i ∈ s \ t, a i) ∧ (∑ i ∈ t, a i) ≤ 1 / 2 ∧
      ∃ i ∈ t, 146 / 1000 ≤ a i := by
  classical
  by_cases h : ∃ i ∈ s, 561 / 1000 < a i
  · obtain ⟨i, hi, hi'⟩ := h
    have he := sum_sdiff (f := a) (singleton_subset_iff.mpr hi)
    rw [sum_singleton] at he
    exact Or.inl ⟨i, hi, hi', by linarith⟩
  push Not at h
  right
  have lem (t : Finset ι) (ht : t ⊆ s) (hl : 333 / 1000 ≤ ∑ i ∈ t, a i)
      (hle : (∑ i ∈ t, a i) ≤ ∑ i ∈ s \ t, a i) :
      (∑ i ∈ t, a i) ≤ 1 / 2 ∧ ∃ i ∈ t, 146 / 1000 ≤ a i :=
    ⟨by linarith [sum_sdiff ht (f := a)], hbTwo_long_inner hc ht h hlo hl⟩
  rcases exists_balanced_blocks_or_long_slot s a (L := 333 / 1000) (by norm_num)
    (by linarith) with ⟨t, ht, hl, _⟩ | ⟨i, hi, hi'⟩
  · obtain ⟨h₁,h₂⟩ := le_min_iff.mp hl
    rcases le_total (∑ i ∈ t, a i) (∑ i ∈ s \ t, a i) with h₁₂ | h₂₁
    · exact ⟨t, ht, h₁, h₁₂, lem t ht h₁ h₁₂⟩
    · have hu : s \ t ⊆ s := sdiff_subset
      have he : s \ (s \ t) = t := Finset.sdiff_sdiff_eq_self ht
      have h' : (∑ i ∈ s \ t, a i) ≤ ∑ i ∈ s \ (s \ t), a i := by rw [he]; exact h₂₁
      exact ⟨s \ t, hu, h₂, h', lem _ hu h₂ h'⟩
  · linarith [h i hi]

def hbSplit (ν : ℝ) : ℝ := if ν < 4399 / 10000 then ν - 1 / 100000 else ν - 1 / 8000

theorem hbSplit_admissible {ν : ℝ} (hν : 3321 / 10000 ≤ ν) (hu : ν ≤ 1 / 2) :
    332 / 1000 ≤ hbSplit ν ∧ hbSplit ν ≤ 14 / 25 ∧
    hbSplit ν + 1 / 100000 ≤ ν ∧ 49999 / 100000 - hbSplit ν ≥ 115 / 1000000 := by
  unfold hbSplit
  split <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3Group

-/
section
open Finset Filter

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {ι : Type*} [DecidableEq ι]

theorem r3_select {s : Finset ι} {a : ι → ℝ}
    (hc : s.card ≤ 4) (ha : ∀ i ∈ s, a i ≤ 561/1000)
    (hl : 99999/100000 ≤ ∑ i ∈ s, a i) :
    ∃ t ⊆ s, (∑ i ∈ s, a i)/3 ≤ (∑ i ∈ t, a i) ∧
      (∑ i ∈ t, a i) ≤ (∑ i ∈ s \ t, a i) ∧ ∃ j ∈ t, 146/1000 ≤ a j := by
  let L := (∑ i ∈ s, a i)/3
  have hm (t : Finset ι) (ht : t ⊆ s) (h : L ≤ ∑ i ∈ t, a i) :
      ∃ j ∈ t, 146/1000 ≤ a j :=
    hbTwo_long_inner hc ht ha (by linarith) (by unfold L at h; linarith)
  rcases exists_balanced_blocks_or_long_slot s a (L := L) (by unfold L; linarith)
      (by unfold L; linarith) with ⟨t,ht,h,_⟩ | ⟨i,hi,h⟩
  · obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
    rcases le_total (∑ i ∈ t, a i) (∑ i ∈ s \ t, a i) with h'|h'
    · exact ⟨t,ht,h₁,h',hm t ht h₁⟩
    · exact ⟨s \ t,sdiff_subset,h₂,by rwa [Finset.sdiff_sdiff_eq_self ht],hm _ sdiff_subset h₂⟩
  · unfold L at h
    linarith [ha i hi]

def r3N₀ (t : Finset ι) (T : ι → ℝ) : ℝ := ∏ i ∈ t, T i

def r3M₀ (s t : Finset ι) (S T : ι → ℝ) : ℝ :=
  (∏ i ∈ s, S i) * (∏ i ∈ s \ t, T i)

theorem r3_group_product {s t : Finset ι} (ht : t ⊆ s) (S T : ι → ℝ) :
    r3M₀ s t S T * r3N₀ t T = ∏ i ∈ s, S i*T i := by
  unfold r3M₀ r3N₀
  rw [mul_assoc,prod_sdiff ht,prod_mul_distrib]

omit [DecidableEq ι] in
private theorem r3_group_rough_lower {H : ℝ} (hH : 1 < H) (P : ℕ)
    (hp : 2*(Real.log H)^P ≤ H^(6/1000000:ℝ))
    {s : Finset ι} {S T : ι → ℝ} (hc : s.card ≤ 4)
    (hS : ∀ i ∈ s, 1 ≤ S i ∧ S i ≤ H^(1/1000000:ℝ))
    (hT : ∀ i ∈ s, 1 ≤ T i)
    (hl : H/(Real.log H)^P ≤ 2*(∏ i ∈ s, S i*T i)) :
    H^(99999/100000:ℝ) ≤ ∏ i ∈ s, T i := by
  have hH₀ := zero_lt_one.trans hH
  have hL := Real.log_pos hH
  have hs : (∏ i ∈ s, S i) ≤ H^(4/1000000:ℝ) := by
    calc
      _ ≤ ∏ _ ∈ s, H^(1/1000000:ℝ) := prod_le_prod₀
        (fun i hi => zero_le_one.trans (hS _ hi).1) (fun i hi => (hS _ hi).2)
      _ ≤ _ := by
        rw [prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hH₀.le]
        apply Real.rpow_le_rpow_of_exponent_le hH.le
        linarith [show (s.card:ℝ) ≤ 4 by exact_mod_cast hc]
  have ht := zero_le_one.trans (one_le_prod₀ hT)
  rw [prod_mul_distrib,div_le_iff₀ (by positivity)] at hl
  apply le_of_mul_le_mul_left _ (show 0 < H^(10/1000000:ℝ) by positivity)
  calc
    _ = H := by
      rw [← Real.rpow_add hH₀,show (10/1000000 + 99999/100000:ℝ) = 1 by norm_num,Real.rpow_one]
    _ ≤ _ := hl
    _ = (2*(Real.log H)^P)*(∏ i ∈ s, S i)*(∏ i ∈ s, T i) := by ring
    _ ≤ H^(6/1000000:ℝ) * H^(4/1000000:ℝ) * (∏ i ∈ s, T i) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hp hs
        (zero_le_one.trans (one_le_prod₀ (fun i hi => (hS _ hi).1))) (by positivity)) ht
    _ = _ := by
      rw [← Real.rpow_add hH₀,show (6/1000000 + 4/1000000:ℝ) = 10/1000000 by norm_num]

theorem r3_group_finite {H : ℝ} (hH : 1 < H) (P : ℕ)
    (hp : 2*(Real.log H)^P ≤ H^(6/1000000:ℝ))
    {s : Finset ι} {S T : ι → ℝ} (hc : s.card ≤ 4)
    (hS : ∀ i ∈ s, 1 ≤ S i ∧ S i ≤ H^(1/1000000:ℝ))
    (hT : ∀ i ∈ s, 1 ≤ T i ∧ T i ≤ H^(561/1000:ℝ))
    (hl : H/(Real.log H)^P ≤ 2*(∏ i ∈ s, S i*T i))
    (hu : (∏ i ∈ s, S i*T i) ≤ H) :
    ∃ t ⊆ s, H^(33333/100000:ℝ) ≤ r3N₀ t T ∧ r3N₀ t T ≤ r3M₀ s t S T ∧
      r3N₀ t T ≤ H^(1/2:ℝ) ∧ ∃ j ∈ t, H^(146/1000:ℝ) ≤ T j := by
  have hH₀ := zero_lt_one.trans hH
  have hL := Real.log_pos hH
  let a := fun i => Real.log (T i) / Real.log H
  have ht (i : ι) (hi : i ∈ s) := zero_lt_one.trans_le (hT i hi).1
  have hpos (u : Finset ι) (hu : u ⊆ s) : 0 < ∏ i ∈ u, T i :=
    prod_pos (fun i hi => ht i (hu hi))
  have he (u : Finset ι) (hu : u ⊆ s) :
      (∑ i ∈ u, a i) = Real.log (∏ i ∈ u, T i) / Real.log H := by
    rw [Real.log_prod (fun i hi => (ht i (hu hi)).ne'),sum_div]
  have ha (i : ι) (hi : i ∈ s) : a i ≤ 561/1000 := by
    apply (div_le_iff₀ hL).mpr
    rw [← Real.log_rpow hH₀]
    exact Real.log_le_log (ht i hi) (hT _ hi).2
  have hr : 99999/100000 ≤ ∑ i ∈ s, a i := by
    rw [he _ Subset.rfl,le_div_iff₀ hL,← Real.log_rpow hH₀]
    exact Real.log_le_log (by positivity)
      (r3_group_rough_lower hH P hp hc hS (fun i hi => (hT i hi).1) hl)
  obtain ⟨t,hts,hlo,hbalance,j,hj,hj'⟩ := r3_select hc ha hr
  have hn : H^(33333/100000:ℝ) ≤ r3N₀ t T := by
    have h : 33333/100000 ≤ ∑ i ∈ t, a i := by linarith
    rw [he _ hts,le_div_iff₀ hL,← Real.log_rpow hH₀] at h
    exact (Real.log_le_log_iff (by positivity) (hpos _ hts)).mp h
  have hm : r3N₀ t T ≤ r3M₀ s t S T := by
    rw [he _ hts,he _ sdiff_subset,div_le_div_iff_of_pos_right hL] at hbalance
    have hb := (Real.log_le_log_iff (hpos _ hts) (hpos _ sdiff_subset)).mp hbalance
    exact hb.trans (le_mul_of_one_le_left (hpos _ sdiff_subset).le
      (one_le_prod₀ (fun i hi => (hS _ hi).1)))
  have hn' : r3N₀ t T ≤ H^(1/2:ℝ) := by
    rw [r3N₀, ← Real.sqrt_eq_rpow, Real.le_sqrt (hpos _ hts).le hH₀.le, pow_two]
    exact (mul_le_mul_of_nonneg_right hm (hpos _ hts).le).trans
      ((r3_group_product hts S T).trans_le hu)
  refine ⟨t,hts,hn,hm,hn',j,hj,?_⟩
  unfold a at hj'
  rw [le_div_iff₀ hL, ← Real.log_rpow hH₀] at hj'
  exact (Real.log_le_log_iff (by positivity) (ht _ (hts hj))).mp hj'

theorem r3_group (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (s : Finset ι) (S T : ι → ℝ), s.card ≤ 4 →
    (∀ i ∈ s, 1 ≤ S i ∧ S i ≤ (H:ℝ)^(1/1000000:ℝ)) →
    (∀ i ∈ s, 1 ≤ T i ∧ T i ≤ (H:ℝ)^(561/1000:ℝ)) →
    (H:ℝ)/(Real.log H)^P ≤ 2*(∏ i ∈ s, S i*T i) → (∏ i ∈ s, S i*T i) ≤ (H:ℝ) →
    ∃ t ⊆ s, (H:ℝ)^(33333/100000:ℝ) ≤ r3N₀ t T ∧ r3N₀ t T ≤ r3M₀ s t S T ∧
      r3N₀ t T ≤ (H:ℝ)^(1/2:ℝ) ∧ ∃ j ∈ t, (H:ℝ)^(146/1000:ℝ) ≤ T j := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_gt_atTop 1, ht.eventually
      (abl_eventually_logPower_mul_le_rpow P (C := 2) (by norm_num)
        (η := 6/1000000) (by norm_num))] with H hH hp s S T
  exact r3_group_finite hH P hp

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3GroupRound

-/
section
open Finset Filter

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r3Left (x : ℝ) : ℕ := ⌈x⌉₊ - 1

def r3Right (H W i : ℕ) : ℕ := min H (r3Left (r3Base H W (i+1)))

theorem r3_left_lt {x : ℝ} (hx : 0 < x) : (r3Left x : ℝ) < x := by
  have h := Nat.ceil_pos.mpr hx
  rw [← Nat.lt_ceil,r3Left]
  omega

theorem r3_le_left_add_one (x : ℝ) : x ≤ (r3Left x:ℝ)+1 := by
  refine (Nat.le_ceil x).trans ?_
  exact_mod_cast (show ⌈x⌉₊ ≤ r3Left x + 1 by unfold r3Left; omega)

theorem r3_left_mono : Monotone r3Left :=
  fun _ _ h => Nat.sub_le_sub_right (Nat.ceil_mono h) 1

theorem r3_fiber_Ioc {H : ℕ} (hH : 1 < H) (W i : ℕ) :
    r3Fiber H W i = Ioc (r3Left (r3Base H W i)) (r3Right H W i) := by
  rw [r3_fiber_interval hH]
  have h := Nat.ceil_pos.mpr (zero_lt_one.trans_le (r3_base_ge H W i))
  have h' := Nat.ceil_pos.mpr (zero_lt_one.trans_le (r3_base_ge H W (i+1)))
  ext n
  simp only [mem_Ioc,mem_Ico,r3Right,r3Left]
  omega

theorem r3_grid_ratio (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ d : ℕ, d ≤ 8 → (1+r3Rho H (P+2))^d ≤ 3/2 := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 10]
    with H h10 d hd
  change 10 ≤ Real.log H at h10
  have h1 : 1 ≤ Real.log H := by linarith
  have h100 : (100:ℝ) ≤ (Real.log H)^(P+2) := by
    refine le_trans (b := (Real.log H)^2) (by nlinarith) (pow_le_pow_right₀ h1 (by omega))
  have hρ : r3Rho H (P+2) ≤ (100:ℝ)⁻¹ :=
    (inv_le_inv₀ (by linarith) (by norm_num)).mpr h100
  have h := le_add_of_nonneg_right (a := (1:ℝ)) (r3_rho_nonneg H (P+2))
  exact (pow_le_pow_right₀ h hd).trans ((pow_le_pow_left₀ (zero_le_one.trans h)
    (add_le_add_right hρ 1) 8).trans (by norm_num))

structure R3Rounded (H : ℕ) (β x : ℝ) : Prop where
  lower : (H:ℝ)^β ≤ (r3Left x:ℝ)
  size : 4 ≤ r3Left x
  lt : (r3Left x:ℝ) < x
  upper : x ≤ 4/3 * (r3Left x:ℝ)

theorem r3_rounded_exp {α β : ℝ} (hβ : 0 < β) (h : β < α) :
    ∀ᶠ H : ℕ in atTop, ∀ x : ℝ, (H:ℝ)^α ≤ x → R3Rounded H β x := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_gt_atTop 0, ht.eventually
      ((tendsto_rpow_atTop hβ).eventually_ge_atTop 4), ht.eventually
      ((tendsto_rpow_atTop (sub_pos.mpr h)).eventually_ge_atTop 2)] with H hH h4 h2 x hx
  change 0 < (H:ℝ) at hH
  change 4 ≤ (H:ℝ)^β at h4
  change 2 ≤ (H:ℝ)^(α-β) at h2
  have hs : 2*(H:ℝ)^β ≤ x := by
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
    rwa [← Real.rpow_add hH, sub_add_cancel]
  have hl := r3_le_left_add_one x
  have ht : (H:ℝ)^β ≤ (r3Left x:ℝ) := by linarith
  exact ⟨ht,by exact_mod_cast h4.trans ht,r3_left_lt (by linarith),by linarith⟩

theorem R3Rounded.band {H : ℕ} {β x : ℝ} (hx : R3Rounded H β x)
    {c : ℝ} (hc : c ≤ 3/2) {n : ℕ} (hl : x ≤ n) (hu : (n:ℝ) ≤ c*x) :
    n ∈ Ioc (r3Left x) (2*r3Left x) := by
  have hp := (Nat.cast_nonneg (α := ℝ) (r3Left x)).trans hx.lt.le
  have ht : (n:ℝ) ≤ 2*(r3Left x:ℝ) := by
    exact (hu.trans (mul_le_mul_of_nonneg_right hc hp)).trans (by linarith [hx.upper])
  exact mem_Ioc.mpr ⟨by exact_mod_cast hx.lt.trans_le hl,by exact_mod_cast ht⟩

theorem r3_grid_large_fiber (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ i : ℕ, (H:ℝ)^(146/1000:ℝ) ≤ r3Base H (P+2) i →
      let B := r3Left (r3Base H (P+2) i)
      let Y := r3Right H (P+2) i
      r3Fiber H (P+2) i = Ioc B Y ∧ (H:ℝ)^(1/8:ℝ) ≤ B ∧
        Y ≤ 2*B ∧ Y ≤ H := by
  filter_upwards [r3_grid_ratio P, eventually_gt_atTop 1, r3_rounded_exp
    (β := 1/8) (α := 146/1000) (by norm_num) (by norm_num)] with H hr hH he i hi
  have hb := he _ hi
  refine ⟨r3_fiber_Ioc hH _ _,hb.lower,?_,min_le_left _ _⟩
  let Y := r3Right H (P+2) i
  have hu : (Y:ℝ) < r3Base H (P+2) (i+1) :=
    lt_of_le_of_lt (by exact_mod_cast (show Y ≤ r3Left (r3Base H (P+2) (i+1))
      from min_le_right _ _)) (r3_left_lt (zero_lt_one.trans_le (r3_base_ge _ _ _)))
  have heq : r3Base H (P+2) (i+1) = (1+r3Rho H (P+2))^1 * r3Base H (P+2) i := by
    rw [pow_one]
    exact pow_succ' _ _
  have hp := zero_le_one.trans (r3_base_ge H (P+2) i)
  have ht : (Y:ℝ) ≤ 2*(r3Left (r3Base H (P+2) i):ℝ) := by
    rw [heq] at hu
    exact (hu.le.trans (mul_le_mul_of_nonneg_right (hr 1 (by decide)) hp)).trans
      (by linarith [hb.upper])
  exact_mod_cast ht

structure R3DyadicBox (H P : ℕ) (x y : ℝ) : Prop where
  short : R3Rounded H (333/1000) x
  long : R3Rounded H (333/1000) y
  order : r3Left x ≤ r3Left y
  half : (r3Left x:ℝ) ≤ (H:ℝ)^(1/2:ℝ)
  product : r3Left y * r3Left x ≤ H
  mass : (H:ℝ) ≤ 4*(r3Left y:ℝ)*r3Left x*(Real.log H)^P
  exponent : 333/1000 ≤ Real.log (r3Left x) / Real.log H ∧
    Real.log (r3Left x) / Real.log H ≤ 1/2

theorem r3_dyadic_box (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ x y : ℝ, (H:ℝ)^(33333/100000:ℝ) ≤ x → x ≤ y →
      x ≤ (H:ℝ)^(1/2:ℝ) → (H:ℝ)/(Real.log H)^P ≤ 2*(y*x) → y*x ≤ H →
      R3DyadicBox H P x y := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (1:ℝ), r3_rounded_exp
    (β := 333/1000) (α := 33333/100000) (by norm_num) (by norm_num)]
    with H hH he x y hx hxy hu hl ht
  have hH₀ := zero_lt_one.trans hH
  have hL := Real.log_pos hH
  have hn := he _ hx
  have hm := he _ (hx.trans hxy)
  have hxn := (Nat.cast_nonneg (α := ℝ) (r3Left x)).trans hn.lt.le
  have hyn := (Nat.cast_nonneg (α := ℝ) (r3Left y)).trans hm.lt.le
  refine ⟨hn,hm,r3_left_mono hxy,hn.lt.le.trans hu,?_,?_,?_,?_⟩
  · exact_mod_cast (mul_le_mul hm.lt.le hn.lt.le (by positivity) hyn).trans ht
  · rw [div_le_iff₀ (by positivity)] at hl
    refine hl.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h := mul_le_mul hm.upper hn.upper hxn (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (r3Left y))
      (Nat.cast_nonneg (α := ℝ) (r3Left x))]
  · rw [le_div_iff₀ hL,← Real.log_rpow hH₀]
    exact Real.log_le_log (by positivity) hn.lower
  · rw [div_le_iff₀ hL,← Real.log_rpow hH₀]
    exact Real.log_le_log (lt_of_lt_of_le (by positivity) hn.lower) (hn.lt.le.trans hu)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLDispersionDiscardFibers

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset

 
 
theorem abl_card_modEq_fiber_interval_le {c A L : ℕ} (S : Finset ℕ)
    (hS : S ⊆ Icc A (A + L)) (hmod : ∀ u ∈ S, ∀ v ∈ S, u ≡ v [MOD c]) :
    S.card ≤ L / c + 1 := by
  rw [← card_range (L / c + 1)]
  refine card_le_card_of_injOn (fun n => (n - A) / c) ?_ ?_
  · intro n hn
    have hn' := (mem_Icc.mp (hS hn)).2
    have hnL : n - A ≤ L := by omega
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (c := c) hnL))
  · intro u hu v hv hdiv
    have huA := (mem_Icc.mp (hS hu)).1
    have hvA := (mem_Icc.mp (hS hv)).1
    have h : A + (u - A) ≡ A + (v - A) [MOD c] := by
      simpa only [Nat.add_sub_of_le huA, Nat.add_sub_of_le hvA] using hmod u hu v hv
    have hmod' : (u - A) ≡ (v - A) [MOD c] := Nat.ModEq.add_left_cancel' A h
    change (u - A) / c = (v - A) / c at hdiv
    change (u - A) % c = (v - A) % c at hmod'
    have he : u - A = v - A := calc
      _ = c * ((u - A) / c) + (u - A) % c := (Nat.div_add_mod _ _).symm
      _ = c * ((v - A) / c) + (v - A) % c := by rw [hdiv, hmod']
      _ = _ := Nat.div_add_mod _ _
    omega

private theorem abl_modEq_cancel_unit {c m u v : ℕ} (hm : m.Coprime c)
    (h : m * u ≡ m * v [MOD c]) : u ≡ v [MOD c] := by
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  simp only [Nat.cast_mul] at he
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  exact ((ZMod.isUnit_iff_coprime m c).mpr hm).mul_left_cancel he

private theorem abl_coprime_left_of_product_modEq {a c m n : ℕ} (ha : a.Coprime c)
    (h : m * n ≡ a [MOD c]) : m.Coprime c := by
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hm : IsUnit (((m * n : ℕ) : ZMod c)) := by
    rw [he]
    exact (ZMod.isUnit_iff_coprime a c).mpr ha
  exact (Nat.coprime_mul_iff_left.mp ((ZMod.isUnit_iff_coprime (m * n) c).mp hm)).1

 
 
theorem abl_modEq_join_base_factors {ℓ e f u v : ℕ} (hef : e.Coprime f)
    (he : u ≡ v [MOD ℓ * e]) (hf : u ≡ v [MOD ℓ * f]) : u ≡ v [MOD ℓ * e * f] := by
  have hj := Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨he, hf⟩
  rwa [Nat.lcm_mul_left, hef.lcm_eq_mul, ← mul_assoc] at hj

 
 
theorem abl_card_discard_modulus_fiber_le {ℓ e r f a m n A L : ℕ} (hef : e.Coprime f)
    (hfr : f ∣ r) (ha : a.Coprime (ℓ * r)) (S : Finset ℕ)
    (hS : S ⊆ Icc A (A + L))
    (hcong : ∀ v ∈ S, v ≡ n [MOD ℓ * e] ∧ m * v ≡ a [MOD ℓ * r]) :
    S.card ≤ L / (ℓ * e * f) + 1 := by
  apply abl_card_modEq_fiber_interval_le S hS
  intro u hu v hv
  obtain ⟨heu, hmu⟩ := hcong u hu
  obtain ⟨hev, hmv⟩ := hcong v hv
  have hdiv : ℓ * f ∣ ℓ * r := Nat.mul_dvd_mul_left ℓ hfr
  have ha' : a.Coprime (ℓ * f) := Nat.Coprime.of_dvd_right hdiv ha
  have hm := abl_coprime_left_of_product_modEq ha' (hmu.of_dvd hdiv)
  exact abl_modEq_join_base_factors hef (heu.trans hev.symm)
    (abl_modEq_cancel_unit hm ((hmu.trans hmv.symm).of_dvd hdiv))

 
 
theorem abl_card_discard_short_factor_fiber_le {ℓ e f n A L : ℕ}
    (hfn : f ∣ n) (hn : n.Coprime (ℓ * e)) (S : Finset ℕ)
    (hS : S ⊆ Icc A (A + L)) (hcong : ∀ v ∈ S, v ≡ n [MOD ℓ * e] ∧ f ∣ v) :
    S.card ≤ L / (ℓ * e * f) + 1 := by
  have hcf : (ℓ * e).Coprime f := (Nat.Coprime.of_dvd_left hfn hn).symm
  apply abl_card_modEq_fiber_interval_le S hS
  intro u hu v hv
  obtain ⟨hu₀, huf⟩ := hcong u hu
  obtain ⟨hv₀, hvf⟩ := hcong v hv
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcf).mp ⟨hu₀.trans hv₀.symm,
    (Nat.modEq_zero_iff_dvd.mpr huf).trans (Nat.modEq_zero_iff_dvd.mpr hvf).symm⟩

 
 
theorem abl_card_discard_small_gap_fiber_le {ℓ e n W : ℕ} (S : Finset ℕ)
    (hcong : ∀ v ∈ S, v ≡ n [MOD ℓ * e] ∧ ((v : ℤ) - (n : ℤ)).natAbs ≤ W) :
    S.card ≤ (2 * W) / (ℓ * e) + 1 := by
  let A := n - W
  apply abl_card_modEq_fiber_interval_le (A := A) S
  · intro v hv
    have hg := (hcong v hv).2
    apply mem_Icc.mpr
    dsimp only [A]
    omega
  · intro u hu v hv
    exact (hcong u hu).1.trans (hcong v hv).1.symm

private theorem abl_exists_large_common_prime {z x y : ℕ}
    (hrough : ∀ p : ℕ, p.Prime → p ∣ x → z < p) (hbad : ¬x.Coprime y) :
    ∃ p : ℕ, p.Prime ∧ z < p ∧ p ∣ x ∧ p ∣ y := by
  have hg : x.gcd y ≠ 1 := hbad
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
  have hx := hpd.trans (Nat.gcd_dvd_left _ _)
  exact ⟨p, hp, hrough p hp hx, hx, hpd.trans (Nat.gcd_dvd_right _ _)⟩

 
 
theorem abl_discard_modulus_fiber_witness {ℓ e b r a m n A L z : ℕ}
    (hrough : ∀ p : ℕ, p.Prime → p ∣ r → z < p)
    (hbad : ¬r.Coprime (ℓ * b)) (he : e.Coprime r)
    (ha : a.Coprime (ℓ * r)) (hmn : m * n ≡ a [MOD ℓ * b])
    (S : Finset ℕ) (hS : S ⊆ Icc A (A + L))
    (hcong : ∀ v ∈ S, v ≡ n [MOD ℓ * e] ∧ m * v ≡ a [MOD ℓ * r]) :
    ∃ f : ℕ, f.Prime ∧ z < f ∧ f ∣ r ∧ (f : ℤ) ∣ (m : ℤ) * (n : ℤ) - (a : ℤ) ∧
      S.card ≤ L / (ℓ * e * f) + 1 := by
  obtain ⟨f, hf, hzf, hfr, hfb⟩ := abl_exists_large_common_prime hrough hbad
  have hs := Nat.modEq_iff_dvd.mp (hmn.of_dvd hfb)
  have hs' : (f : ℤ) ∣ (m : ℤ) * (n : ℤ) - (a : ℤ) := by
    simpa only [neg_sub, Nat.cast_mul] using dvd_neg.mpr hs
  exact ⟨f, hf, hzf, hfr, hs', abl_card_discard_modulus_fiber_le
    (Nat.Coprime.of_dvd_right hfr he) hfr ha S hS hcong⟩

 
 
theorem abl_card_discard_not_coprime_short_le {ℓ e n A L z : ℕ} (hn₀ : 0 < n)
    (hn : n.Coprime (ℓ * e)) (hrough : ∀ p : ℕ, p.Prime → p ∣ n → z < p)
    (S : Finset ℕ) (hS : S ⊆ Icc A (A + L)) (hcong : ∀ v ∈ S, v ≡ n [MOD ℓ * e]) :
    (S.filter (fun v => ¬v.Coprime n)).card ≤ n.primeFactors.card * (L / (ℓ * e * (z + 1)) + 1) := by
  classical
  let B (p : ℕ) := S.filter (fun v => p ∣ v)
  have hsub : S.filter (fun v => ¬v.Coprime n) ⊆ n.primeFactors.biUnion B := by
    intro v hv
    obtain ⟨hvS, hvn⟩ := mem_filter.mp hv
    obtain ⟨p, hp, _, hpn, hpv⟩ := abl_exists_large_common_prime hrough (fun h => hvn h.symm)
    exact mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn₀.ne'⟩, mem_filter.mpr ⟨hvS, hpv⟩⟩
  calc
    _ ≤ ∑ p ∈ n.primeFactors, (B p).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ n.primeFactors, (L / (ℓ * e * (z + 1)) + 1) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp₀, hpn, _⟩ := Nat.mem_primeFactors.mp hp
      have hz := Nat.succ_le_of_lt (hrough p hp₀ hpn)
      have hL := abl_card_discard_short_factor_fiber_le hpn hn (B p)
        (fun _ h => hS (mem_filter.mp h).1) (fun v hv => ⟨hcong v (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩)
      refine hL.trans (Nat.succ_le_succ ?_)
      by_cases he₀ : ℓ * e = 0
      · simp [he₀]
      · exact Nat.div_le_div_left (Nat.mul_le_mul_left _ hz) (Nat.mul_pos (Nat.pos_of_ne_zero he₀) (Nat.succ_pos _))
    _ = _ := by simp [nsmul_eq_mul]

 
 
theorem abl_dyadic_shiftedProduct_natAbs_pos (k m n : ℕ) (hn : 1 < n) (ho : Odd n) :
    0 < ((m : ℤ) * (n : ℤ) - ((2 ^ k : ℕ) : ℤ)).natAbs := by
  apply Int.natAbs_pos.mpr
  intro h
  have he : m * n = 2 ^ k := by exact_mod_cast sub_eq_zero.mp h
  have hd : n ∣ 2 ^ k := he ▸ dvd_mul_left n m
  have hcop : n.Coprime (2 ^ k) := (Nat.coprime_two_right.mpr ho).pow_right k
  have hg := Nat.dvd_gcd (dvd_refl n) hd
  rw [hcop.gcd_eq_one] at hg
  exact hn.ne' (Nat.dvd_one.mp hg)

end Goldbach.Dyadic2k.HighModulus
end

