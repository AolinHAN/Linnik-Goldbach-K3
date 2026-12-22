import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part011


/- Source module R4Variance

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r4CostPow (J : ℕ) := 2 + r4EnergyPow 7 + r4EnergyPow J

theorem r4_outer_bound (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ) (γ : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → R4Scale H (r4X H N) Q D R → R4Gamma J Q D H γ →
      r4OuterCost H M N Q D B γ ≤ (M:ℝ)*Q*D*(Real.log H)^r4CostPow J := by
  filter_upwards [r4_aux_cost, (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2, eventually_gt_atTop 1,
    tendsto_natCast_atTop_atTop.eventually
      (abl_eventually_logPower_mul_le_rpow 0 (C := 2) (by norm_num)
        (η := 11/25) (by norm_num))] with H haux hl hh h₂ P M N Q D R B A γ hp hs hg
  have hl' : 2 ≤ Real.log H := hl
  have hl₀ : 0 < Real.log H := by linarith
  have hqH : 2*Q ≤ H := by
    obtain ⟨hx,hy⟩ := hp.exponent
    have hx' : r4X H N ≤ 14/25 := (hbSplit_admissible (by linarith) hy).2.1
    have hu := hs.qmax.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh.le) hx')
    rw [pow_zero,mul_one] at h₂
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul h₂ hu (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [← Real.rpow_add (by positivity), show (11/25:ℝ)+14/25 = 1 by norm_num, Real.rpow_one])
  have hm := hp.short.trans hp.order
  have hM : 2*M ≤ H :=
    ((Nat.mul_le_mul_right M (show 2 ≤ N by have := hp.short; omega)).trans_eq
      (Nat.mul_comm _ _)).trans hp.upper
  have hms : r4MS M ⊆ Ioc 0 (2*M) :=
    (filter_subset _ _).trans (Ioc_subset_Ioc_left (Nat.zero_le _))
  have hm' := r4_L2 (j := 7) (by omega : 0 < M) hM hms hl' (fun m => |B m|)
    (fun m _ => hp.longWeight m) (fun _ _ => abs_nonneg _)
  rw [r4_outer_eq]
  apply (mul_le_mul (mul_le_mul (haux N) hm' (sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg _)) (r4_Gamma_energy hg hs.qpos hqH hl')
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
  unfold r4CostPow
  rw [pow_add,pow_add]
  ring

theorem r4_absorb {M N Q D H L : ℝ} (hq : 0 < Q) (hd : 0 < D)
    (hm : 0 ≤ M) (hn : 0 ≤ N) (hh : M*N ≤ H) (hl : 2 ≤ L) (j a : ℕ) :
    (M*Q*D*L^j) * (M*N^2/(Q*D*L^(j+2*a+2))) ≤ (H/L^a/2)^2 := by
  have hl₀ : 0 < L := by linarith
  have hh₀ := (mul_nonneg hm hn).trans hh
  calc
    _ = (M*N/L^a/L)^2 := by
      rw [pow_add,pow_add,Nat.mul_comm 2 a,pow_mul]; field_simp
    _ ≤ _ := by gcongr

def R4VarAt (J P a k : ℕ) (Good : R4Condition) : Prop :=
  let H : ℕ := 2^k
  ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → Good H N A →
    ∀ Q D R : ℕ, R4Scale H (r4X H N) Q D R →
    ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell →
    r4Variance H M N Q D R A ell ≤ (M:ℝ)*N^2/((Q:ℝ)*D*(Real.log H)^a)

theorem r4_average_of_variance {J P a : ℕ} {Good : R4Condition}
    (h : ∀ᶠ k : ℕ in atTop, R4VarAt J P (r4CostPow J+2*a+2) k Good) :
    ∀ᶠ k : ℕ in atTop, R4AveragedAt J P a k Good := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [h,ht.eventually (r4_outer_bound J),hlog.eventually_ge_atTop 2] with k hv hc hl
  dsimp only [R4AveragedAt]
  intro M N B A hp ha Q D R hs γ ell hg he
  have hl' : 2 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  have hl₀ := Real.log_natCast_nonneg (2^k)
  have hq := hs.qpos
  have hd := hs.dpos
  apply le_of_sq_le_sq _ (by positivity)
  refine (r4_cauchy _ _ _ _ _ _ _ _ _ _).trans ?_
  refine (mul_le_mul (hc P M N Q D R B A γ hp hs hg)
    (hv M N B A hp ha Q D R hs ell he)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  exact r4_absorb (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hp.upper) hl' _ _

def r4Good (u Z b a : ℕ) : R4Condition := fun H N A =>
  r4SW u Z H N A ∧ R4BDHAt H N 8 b a (1/1000000) (fun n => (A n:ℂ))

theorem r4_good_available (h : DirichletGRH) (u Z b a : ℕ) :
    R4Available (r4Good u Z b a) := by
  filter_upwards [r4_sw_available h u Z, r4_short_bdh.{0} h 8 b a (by decide)
    (η := 1/1000000) (by norm_num)] with H hs hb d P p t j hg g hkind
  exact ⟨hs d P p t j hg g hkind,hb (Fin d) P univ t p j hg g (fun i _ => hkind i)⟩

def R4Dispersion : Prop :=
  ∀ J P a : ℕ, ∃ u Z b T : ℕ, ∀ᶠ k : ℕ in atTop, R4VarAt J P a k (r4Good u Z b T)

theorem frozen_of_dispersion (hV : R4Dispersion) : Frozen := by
  apply r4_frozen_of_available
  intro h J P a
  obtain ⟨u,Z,b,T,hv⟩ := hV J P (r4CostPow J+2*a+2)
  exact ⟨_,r4_good_available h u Z b T,r4_of_average (r4_average_of_variance hv)⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4ShortZeroMask

-/
section
open Finset Filter
open scoped Classical
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r4ZeroU (H R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) (q d e n : ℕ) : ℂ :=
  ∑ r ∈ (r4Rs H R).filter (fun r => r.Coprime e),
    ell d r / (r:ℂ) * hbMasked (r*(q*d)) a n

theorem r4_hb_variance_nonneg (s : ℕ) (I : Finset ℕ) (a : ℕ → ℂ) :
    0 ≤ hbClassVar s I a := ablModulusVariance_nonneg _ _ _

theorem r4_variance_mask {m s : ℕ} (hs : 0 < s) (hd : m ∣ s)
    (I : Finset ℕ) (a : ℕ → ℂ) :
    hbClassVar s I (hbMasked m a) = hbClassVar s I a := by
  let : NeZero s := ⟨hs.ne'⟩
  have he : ablUnitClassMass (s := s) I (hbMasked m a) = ablUnitClassMass I a := by
    funext u
    refine sum_congr rfl fun n _ => ?_
    by_cases h : (n:ZMod s) = (u:ZMod s)
    · have hn : n.Coprime s := (ZMod.isUnit_iff_coprime _ _).mp ⟨u,h.symm⟩
      have hm : n.Coprime m := Nat.Coprime.of_dvd_right hd hn
      simp only [hbMasked,ite_eq_left hm]
    · simp [h]
  simp only [hbClassVar,dite_eq_left hs,he]

theorem r4_variance_cauchy {s : ℕ} (hs : 0 < s) (I R : Finset ℕ)
    (z : ℕ → ℂ) (a : ℕ → ℕ → ℂ) :
    hbClassVar s I (fun n => ∑ r ∈ R,z r * a r n) ≤
      (∑ r ∈ R, ‖z r‖^2) * ∑ r ∈ R, hbClassVar s I (a r) := by
  let : NeZero s := ⟨hs.ne'⟩
  have hφ : 0 < (s.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hs
  let C := (univ : Finset (DirichletCharacter ℂ s)).erase 1
  let Z (χ : DirichletCharacter ℂ s) (r : ℕ) := ∑ n ∈ I, a r n * χ (n:ZMod s)
  have hχ (χ : DirichletCharacter ℂ s) (_ : χ ∈ C) :
      ‖∑ n ∈ I, (∑ r ∈ R,z r * a r n) * χ (n:ZMod s)‖^2 ≤
        (∑ r ∈ R, ‖z r‖^2)*(∑ r ∈ R, ‖Z χ r‖^2) := by
    have he : (∑ n ∈ I, (∑ r ∈ R,z r * a r n) * χ (n:ZMod s)) =
        ∑ r ∈ R,z r * Z χ r := by
      simp only [Z,sum_mul,mul_sum,mul_assoc]
      rw [sum_comm]
    rw [he]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [norm_mul]
    exact sum_mul_sq_le_sq_mul_sq R _ _
  apply le_of_mul_le_mul_left _ hφ
  rw [mul_left_comm (s.totient:ℝ),mul_sum (s := R) (a := (s.totient:ℝ))]
  simp only [hbClassVar,dite_eq_left hs,abl_classVariance_eq_nonprincipal]
  have h := sum_le_sum hχ
  rw [← mul_sum,sum_comm (s := C) (t := R)] at h
  exact h

theorem r4_zero_cauchy {H R q d e : ℕ} (hs : 0 < q*d*e)
    (I : Finset ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) :
    hbClassVar (q*d*e) I (r4ZeroU H R ell a q d e) ≤
      (∑ r ∈ r4Rs H R, ‖ell d r / (r:ℂ)‖^2) *
      (∑ r ∈ r4Rs H R, hbClassVar (q*d*e) I (hbMasked r a)) := by
  let V := (r4Rs H R).filter (fun r => r.Coprime e)
  let F := fun n => ∑ r ∈ V, ell d r / (r:ℂ) * hbMasked r a n
  have he : r4ZeroU H R ell a q d e = hbMasked (q*d) F := by
    funext n
    by_cases hn : n.Coprime (q*d)
    · have h (r : ℕ) : n.Coprime (r*(q*d)) ↔ n.Coprime r := by
        rw [Nat.coprime_mul_iff_right,and_iff_left hn]
      simp only [r4ZeroU,F,V,hbMasked,h,ite_eq_left hn]
    · have h (r : ℕ) : ¬ n.Coprime (r*(q*d)) := fun h =>
        hn (Nat.coprime_mul_iff_right.mp h).2
      simp [r4ZeroU,hbMasked,h,hn]
  rw [he,r4_variance_mask hs (dvd_mul_right _ _)]
  refine (r4_variance_cauchy hs I V (fun r => ell d r / (r:ℂ)) (fun r => hbMasked r a)).trans ?_
  exact mul_le_mul
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => r4_hb_variance_nonneg _ _ _))
    (sum_nonneg fun _ _ => r4_hb_variance_nonneg _ _ _)
    (sum_nonneg fun _ _ => sq_nonneg _)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4ShortZeroScale

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r4ZeroE (H N : ℕ) :=
  if Real.log N / Real.log H < 4399/10000 then 1 else r4E H

def r4ZeroTags (H N Q D : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  r4Band Q ×ˢ r4Ds H D ×ˢ r4Aux H N

theorem r4_zero_aux_mem {H N e : ℕ} (he : e ∈ r4Aux H N) :
    r4ZeroE H N ≤ e ∧ e ≤ 2*r4ZeroE H N := by
  unfold r4Aux at he
  unfold r4ZeroE
  split_ifs at he ⊢
  · simp only [mem_singleton] at he
    omega
  · obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp he).1
    exact ⟨h₁.le,h₂⟩

theorem r4_zero_band {H N Q D : ℕ} {w : ℕ × ℕ × ℕ}
    (hw : w ∈ r4ZeroTags H N Q D) :
    Q*D*r4ZeroE H N ≤ ablTripleModulus w ∧
      ablTripleModulus w ≤ 8*(Q*D*r4ZeroE H N) := by
  obtain ⟨hq,hde⟩ := mem_product.mp hw
  obtain ⟨hd,he⟩ := mem_product.mp hde
  obtain ⟨hq₁,hq₂⟩ := mem_Ico.mp (mem_filter.mp hq).1
  obtain ⟨hd₁,hd₂⟩ := mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1
  obtain ⟨he₁,he₂⟩ := r4_zero_aux_mem he
  exact ⟨Nat.mul_le_mul (Nat.mul_le_mul hq₁ hd₁) he₁,
    (Nat.mul_le_mul (Nat.mul_le_mul hq₂.le hd₂.le) he₂).trans_eq (by ring)⟩

theorem r4_zero_e_pos {H : ℕ} (hH : 0 < H) (N : ℕ) : 0 < r4ZeroE H N := by
  unfold r4ZeroE r4E
  split
  · decide
  · exact Nat.ceil_pos.mpr (by positivity)

theorem r4_zero_scales :
    ∀ᶠ H : ℕ in atTop, ∀ N Q D R : ℕ, 0 < N →
    (333/1000 ≤ Real.log N / Real.log H ∧ Real.log N / Real.log H ≤ 1/2) →
    R4Scale H (r4X H N) Q D R →
    ((Q*D*r4ZeroE H N:ℕ):ℝ)*(H:ℝ)^(1/1000000:ℝ) ≤ (N:ℝ) ∧ 2*R ≤ H := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_gt_atTop 1,
    ht.eventually ((tendsto_rpow_atTop (show 0 < (1/1000000:ℝ) by norm_num)).eventually_ge_atTop 2)]
    with H hH hu N Q D R hn hν h
  change 1 < (H:ℝ) at hH
  change 2 ≤ (H:ℝ)^(1/1000000:ℝ) at hu
  have h₀ := zero_lt_one.trans hH
  let ν := Real.log N / Real.log H
  let x := r4X H N
  have hν' : 333/1000 ≤ ν := hν.1
  obtain ⟨hlo,hhi,hx,_⟩ := hbSplit_admissible (ν := ν) (by linarith) hν.2
  have he : (r4ZeroE H N:ℝ) ≤ (H:ℝ)^(5/1000000:ℝ) := by
    unfold r4ZeroE
    split
    · simpa only [Nat.cast_one] using Real.one_le_rpow hH.le (show 0 ≤ (5/1000000:ℝ) by norm_num)
    · have h₁ := Real.one_le_rpow hH.le (show 0 ≤ (4/1000000:ℝ) by norm_num)
      have h₂ := Nat.ceil_lt_add_one (zero_le_one.trans h₁)
      refine h₂.le.trans ?_
      calc
        _ ≤ 2*(H:ℝ)^(4/1000000:ℝ) := by linarith
        _ ≤ (H:ℝ)^(1/1000000:ℝ)*(H:ℝ)^(4/1000000:ℝ) := by gcongr
        _ = _ := by
          rw [← Real.rpow_add h₀,show (1/1000000+4/1000000:ℝ) = 5/1000000 by norm_num]
  have hd := h.dmax
  unfold r3Y at hd
  constructor
  · rw [Nat.cast_mul,Nat.cast_mul]
    calc
      _ ≤ (H:ℝ)^x * (H:ℝ)^(1/1000000:ℝ) * (H:ℝ)^(5/1000000:ℝ) *
          (H:ℝ)^(1/1000000:ℝ) := by have hq := h.qmax; gcongr
      _ ≤ (H:ℝ)^ν := by
        repeat rw [← Real.rpow_add h₀]
        apply Real.rpow_le_rpow_of_exponent_le hH.le
        change x + 1/100000 ≤ ν at hx
        linarith
      _ = N := Real.rpow_logb h₀ hH.ne' (by positivity)
  · have hr : (2:ℝ)*R ≤ (H:ℝ) := by
      calc
        _ ≤ (H:ℝ)^(1/1000000:ℝ)*(H:ℝ)^(14/25-x) :=
          mul_le_mul hu h.rmax (by positivity) (by positivity)
        _ ≤ _ := by
          rw [← Real.rpow_add h₀]
          apply Real.rpow_le_self_of_one_le hH.le
          change 332/1000 ≤ x at hlo
          linarith
    exact_mod_cast hr

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4ShortZeroLambda

-/
section
open Filter Finset MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r4ZeroLoss (J : ℕ) := 2^(2*J)-1

theorem r4_zero_r_range {H R r : ℕ} (hr : r ∈ r4Rs H R) :
    0 < r ∧ R ≤ r ∧ r ≤ 2*R := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp (mem_filter.mp hr).1).1
  exact ⟨(mem_filter.mp (mem_filter.mp hr).1).2.1.pos,hl,hu.le⟩

theorem r4_zero_r_sub (H R : ℕ) : r4Rs H R ⊆ Ioc 0 (2*R) :=
  fun _ hr => mem_Ioc.mpr ⟨(r4_zero_r_range hr).1,(r4_zero_r_range hr).2.2⟩

theorem r4_lambda_mass {J D R H d : ℕ} {ell : ℕ → ℕ → ℂ} (hℓ : R4Lambda J D R H ell)
    (hr : 0 < R) (hrH : 2*R ≤ H) (hd : d ∈ r4Ds H D) :
    (∑ r ∈ r4Rs H R, ‖ell d r / (r:ℂ)‖^2) ≤
      (2*(1+Real.log H)^r4ZeroLoss J/R)*(d.divisors.card:ℝ)^(2*J) := by
  let K := (d.divisors.card:ℝ)^(2*J)/(R:ℝ)^2
  have hX : 1 ≤ ((2*R:ℕ):ℝ) := by exact_mod_cast (show 0 < 2*R by positivity)
  have hm : (∑ r ∈ Ioc 0 (2*R), (r.divisors.card:ℝ)^(2*J)) ≤
      2*(R:ℝ)*(1+Real.log H)^r4ZeroLoss J := by
    have h := sum_fouvryTau_pow_le_real (k := 2) (by decide) (2*J) hX
    simp only [fouvryTau_two,Nat.floor_natCast] at h
    have hl := Real.log_le_log (zero_lt_one.trans_le hX) (show ((2*R:ℕ):ℝ) ≤ H
      by exact_mod_cast hrH)
    refine h.trans ?_
    have hl' := Real.log_nonneg hX
    rw [show 2*(R:ℝ) = ((2*R:ℕ):ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_right hl 1) _) (by positivity)
  have ht (r : ℕ) (hr' : r ∈ r4Rs H R) :
      ‖ell d r / (r:ℂ)‖^2 ≤ K * (r.divisors.card:ℝ)^(2*J) := by
    rw [norm_div,Complex.norm_natCast]
    have hle := (r4_zero_r_range hr').2.1
    refine (pow_le_pow_left₀ (by positivity)
      ((div_le_div_of_nonneg_right (hℓ d hd r hr') (Nat.cast_nonneg r)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < (R:ℝ))
          (by exact_mod_cast hle))) 2).trans_eq ?_
    unfold K
    rw [div_pow,mul_pow,Nat.mul_comm 2 J,pow_mul,pow_mul]
    ring
  have hs := (sum_le_sum_of_subset_of_nonneg (r4_zero_r_sub H R)
    (f := fun n => (n.divisors.card:ℝ)^(2*J)) (fun _ _ _ => by positivity)).trans hm
  refine (sum_le_sum ht).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hs (by unfold K; positivity)).trans_eq ?_
  unfold K
  field_simp
  <;> ring

theorem r4_zero_representations {Y K : ℕ} (hy : 0 < Y) (T : Finset (ℕ × ℕ × ℕ))
    (hT : ∀ w ∈ T, Y ≤ ablTripleModulus w ∧ ablTripleModulus w ≤ K*Y)
    (B : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ w ∈ T, (w.2.1.divisors.card:ℝ)^B * f (ablTripleModulus w)) ≤
      ∑ b ∈ Icc Y (K*Y), (b.divisors.card:ℝ)^(B+2) * f b := by
  have hm : ∀ w ∈ T, ablTripleModulus w ∈ Icc Y (K*Y) := fun w hw => mem_Icc.mpr (hT w hw)
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun b hb => ?_
  have hpos := hy.trans_le (mem_Icc.mp hb).1
  let V := T.filter (fun w => ablTripleModulus w = b)
  have ht (w : ℕ × ℕ × ℕ) (hw : w ∈ V) :
      (w.2.1.divisors.card:ℝ)^B * f (ablTripleModulus w) ≤ (b.divisors.card:ℝ)^B * f b := by
    have he := (mem_filter.mp hw).2
    have hd : w.2.1 ∣ b := by
      rw [← he]
      exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hpos.ne' hd)) _) (hf _)
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : (V.card:ℝ) ≤ (b.divisors.card:ℝ)^2 :=
    by exact_mod_cast abl_card_tripleModulus_fiber_le T hpos
  exact (mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) (hf b))).trans_eq
    (by rw [pow_add]; ring)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4ShortZero

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r4ZeroBudget (J A : ℕ) := A+3+2*r4ZeroLoss J

def r4ZeroSum (H N Q D R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) : ℝ :=
  ∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D,
    ∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e),
      hbClassVar (q*d*e) (Ioc N (2*N)) (r4ZeroU H R ell a q d e) / ((q:ℝ)*d)

private theorem r4_zero_unweighted {J A H N Q D R : ℕ} {ell : ℕ → ℕ → ℂ} {a : ℕ → ℂ}
    (hℓ : R4Lambda J D R H ell) (hr : 0 < R) (hrH : 2*R ≤ H)
    (hy : 0 < Q*D*r4ZeroE H N)
    (hYN : ((Q*D*r4ZeroE H N:ℕ):ℝ)*(H:ℝ)^(1/1000000:ℝ) ≤ N)
    (hb : R4BDHAt H N 8 (2*J+2) (r4ZeroBudget J A) (1/1000000) a) :
    (∑ w ∈ r4ZeroTags H N Q D, hbClassVar (ablTripleModulus w) (Ioc N (2*N))
      (r4ZeroU H R ell a w.1 w.2.1 w.2.2)) ≤
      4*(1+Real.log H)^r4ZeroLoss J * ((N:ℝ)^2/(Real.log H)^r4ZeroBudget J A) := by
  let T := r4ZeroTags H N Q D
  let V := r4Rs H R
  let C := 2*(1+Real.log H)^r4ZeroLoss J/R
  let f (r b : ℕ) := hbClassVar b (Ioc N (2*N)) (hbMasked r a)
  let W (w : ℕ × ℕ × ℕ) := (w.2.1.divisors.card:ℝ)^(2*J)
  let Y := Q*D*r4ZeroE H N
  let Z := (N:ℝ)^2/(Real.log H)^r4ZeroBudget J A
  have hL := Real.log_natCast_nonneg H
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have h₁ (w : ℕ × ℕ × ℕ) (hw : w ∈ T) :
      hbClassVar (ablTripleModulus w) (Ioc N (2*N)) (r4ZeroU H R ell a w.1 w.2.1 w.2.2) ≤
      C * ∑ r ∈ V, W w*f r (ablTripleModulus w) := by
    have hd := (mem_product.mp (mem_product.mp hw).2).1
    have h₀ : 0 < w.1*w.2.1*w.2.2 := hy.trans_le (r4_zero_band hw).1
    refine (r4_zero_cauchy (H := H) (R := R) h₀ _ ell a).trans ?_
    rw [← mul_sum,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (r4_lambda_mass hℓ hr hrH hd)
      (sum_nonneg fun _ _ => r4_hb_variance_nonneg _ _ _)
  have h₂ (r : ℕ) (hr' : r ∈ V) : (∑ w ∈ T, W w*f r (ablTripleModulus w)) ≤ Z := by
    obtain ⟨hp,_,hR⟩ := r4_zero_r_range hr'
    refine (r4_zero_representations hy T (K := 8) (fun _ h => r4_zero_band h)
      (2*J) (f r) (fun _ => r4_hb_variance_nonneg _ _ _)).trans ?_
    exact hb Y r hy hYN hp (hR.trans hrH) _ (fun _ h => mem_Icc.mp h)
  have hc : (V.card:ℝ) ≤ 2*(R:ℝ) := by
    have hk := card_le_card (r4_zero_r_sub H R)
    rw [Nat.card_Ioc,Nat.sub_zero] at hk
    exact_mod_cast hk
  refine (sum_le_sum h₁).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h₂) hC).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hZ) hC).trans_eq ?_
  change 2*(1+Real.log H)^r4ZeroLoss J/R*(2*R*Z) = 4*(1+Real.log H)^r4ZeroLoss J*Z
  field_simp
  <;> ring

theorem r4_zero_sum_finite {J A H N Q D R : ℕ} {ell : ℕ → ℕ → ℂ} {a : ℕ → ℂ}
    (hL : 2 ≤ Real.log H) (hq : 0 < Q) (hd : 0 < D)
    (hℓ : R4Lambda J D R H ell) (hr : 0 < R) (hrH : 2*R ≤ H)
    (hYN : ((Q*D*r4ZeroE H N:ℕ):ℝ)*(H:ℝ)^(1/1000000:ℝ) ≤ N)
    (hb : R4BDHAt H N 8 (2*J+2) (r4ZeroBudget J A) (1/1000000) a) :
    r4ZeroSum H N Q D R ell a ≤ (N:ℝ)^2 / ((Q:ℝ)*D*(Real.log H)^A) := by
  let Z (q d e : ℕ) := hbClassVar (q*d*e) (Ioc N (2*N)) (r4ZeroU H R ell a q d e)
  have hZ (q d e : ℕ) : 0 ≤ Z q d e := r4_hb_variance_nonneg _ _ _
  have hH : 0 < H := by omega
  have he := r4_zero_e_pos hH N
  have hu := r4_zero_unweighted hℓ hr hrH (by positivity) hYN hb
  have hp : 0 < Real.log H := by linarith
  have hv : r4ZeroSum H N Q D R ell a ≤
      (∑ w ∈ r4ZeroTags H N Q D, Z w.1 w.2.1 w.2.2)/((Q:ℝ)*D) := by
    simp only [r4ZeroTags,sum_product,sum_div,r4ZeroSum]
    refine sum_le_sum fun q hq' => sum_le_sum fun d hd' => ?_
    have hq₁ := (mem_Ico.mp (mem_filter.mp hq').1).1
    have hd₁ := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd').1).1).1
    have hqd : (Q:ℝ)*D ≤ (q:ℝ)*d := by exact_mod_cast Nat.mul_le_mul hq₁ hd₁
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun e => (q*d).Coprime e) (r4Aux H N))
      (fun e _ _ => div_nonneg (hZ q d e) (by positivity)))
    exact sum_le_sum fun e _ => div_le_div_of_nonneg_left (hZ _ _ _) (by positivity) hqd
  refine hv.trans ((div_le_div_of_nonneg_right hu (by positivity)).trans ?_)
  have hL₂ : 1+Real.log H ≤ (Real.log H)^2 := by nlinarith
  have h₁ : 4*(1+Real.log H)^r4ZeroLoss J ≤ (Real.log H)^(3+2*r4ZeroLoss J) := by
    rw [pow_add,pow_mul (Real.log H)]
    exact mul_le_mul (by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hL 3])
      (pow_le_pow_left₀ (by positivity) hL₂ _) (by positivity) (by positivity)
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by positivity)).trans_eq ?_
  rw [r4ZeroBudget, Nat.add_assoc A 3, pow_add (Real.log H) A]
  field_simp

theorem r4_zero_sum :
    ∀ᶠ H : ℕ in atTop, ∀ (J A P M N Q D R : ℕ) (B F : ℕ → ℝ),
      R4Physical H P M N B F → R4Scale H (r4X H N) Q D R →
      ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell →
      ∀ a : ℕ → ℂ, R4BDHAt H N 8 (2*J+2) (r4ZeroBudget J A) (1/1000000) a →
      r4ZeroSum H N Q D R ell a ≤ (N:ℝ)^2 / ((Q:ℝ)*D*(Real.log H)^A) := by
  filter_upwards [r4_zero_scales,(Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2] with H hs hl J A P M N Q D R B F hp hx ell hℓ a hb
  have hn := hp.short
  obtain ⟨hy,hr⟩ := hs N Q D R (by omega) hp.exponent hx
  exact r4_zero_sum_finite hl hx.qpos hx.dpos hℓ hx.rpos hr hy hb

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4ZeroClosure

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r4V0 (H M N Q D a : ℕ) := (M:ℝ)*N^2/((Q:ℝ)*D*(Real.log H)^a)

def R4ResidualAt (J P a k : ℕ) (C : ℝ) : Prop :=
  let H : ℕ := 2^k
  ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A →
    ∀ Q D R : ℕ, R4Scale H (r4X H N) Q D R →
    ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell →
    r4Variance H M N Q D R A ell ≤
      C * M * r4ZeroSum H N Q D R ell (fun n => (A n:ℂ)) + r4V0 H M N Q D a

def R4Residual : Prop :=
  ∀ J P a : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, R4ResidualAt J P a k C

private theorem r4_pay_zero {H M N Q D a : ℕ} {C Z : ℝ} (hc : 0 ≤ C)
    (hl : C+1 ≤ Real.log H) (hz : Z ≤ (N:ℝ)^2 / ((Q:ℝ)*D*(Real.log H)^(a+1))) :
    C * M * Z + r4V0 H M N Q D (a+1) ≤ r4V0 H M N Q D a := by
  have hl₀ : 0 < Real.log H := by linarith
  have h₀ : 0 ≤ r4V0 H M N Q D a := by unfold r4V0; positivity
  calc
    _ ≤ C * M * ((N:ℝ)^2 / ((Q:ℝ)*D*(Real.log H)^(a+1))) + r4V0 H M N Q D (a+1) := add_le_add_left (mul_le_mul_of_nonneg_left hz (by positivity)) _
    _ = ((C+1)/Real.log H)*r4V0 H M N Q D a := by
      simp only [r4V0,pow_succ,div_eq_mul_inv,mul_inv]; ring
    _ ≤ _ := mul_le_of_le_one_left h₀ ((div_le_one hl₀).mpr hl)

theorem r4_dispersion_of_residual (h : R4Residual) : R4Dispersion := by
  intro J P a
  obtain ⟨C,hc,hr⟩ := h J P (a+1)
  refine ⟨0,0,2*J+2,r4ZeroBudget J (a+1),?_⟩
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hr,ht.eventually r4_zero_sum,hlog.eventually_ge_atTop (C+1)] with k hk hz hl
  dsimp only [R4VarAt]
  intro M N B A hp hgood Q D R hs ell he
  exact (hk M N B A hp Q D R hs ell he).trans (r4_pay_zero (M := M) hc hl
    (hz J (a+1) P M N Q D R B A hp hs ell he _ hgood.2))

theorem frozen_of_residual (h : R4Residual) : Frozen :=
  frozen_of_dispersion (r4_dispersion_of_residual h)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLDispersionTotient

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset

theorem abl_cast_totient_eq_prime_product (n : ℕ) :
    (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  exact h

 
 
theorem abl_totient_joint_factors_eq {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbc : b.Coprime c) :
    ((a * b * c).totient : ℝ) * a.totient = ((a * b).totient : ℝ) * (a * c).totient := by
  let P (n : ℕ) := n.primeFactors
  let f (p : ℕ) : ℝ := 1 - (p : ℝ)⁻¹
  have hbc' : Disjoint (P b) (P c) := hbc.disjoint_primeFactors
  have hb₁ : P (a * b) = P a ∪ P b := Nat.primeFactors_mul ha.ne' hb.ne'
  have hc₁ : P (a * c) = P a ∪ P c := Nat.primeFactors_mul ha.ne' hc.ne'
  have hbc₁ : P (a * b * c) = P (a * b) ∪ P (a * c) := by
    rw [show P (a * b * c) = P (a * b) ∪ P c from Nat.primeFactors_mul (Nat.mul_pos ha hb).ne' hc.ne', hb₁, hc₁]
    ext p
    simp only [mem_union]
    tauto
  have hMeet : P (a * b) ∩ P (a * c) = P a := by
    rw [hb₁, hc₁]
    ext p
    simp only [mem_inter, mem_union]
    have h : p ∈ P b → p ∈ P c → False := fun hb hc => disjoint_left.mp hbc' hb hc
    tauto
  have hP : (∏ p ∈ P (a * b) ∪ P (a * c), f p) * (∏ p ∈ P (a * b) ∩ P (a * c), f p) =
      (∏ p ∈ P (a * b), f p) * ∏ p ∈ P (a * c), f p := prod_union_inter
  rw [← hbc₁, hMeet] at hP
  simp_rw [abl_cast_totient_eq_prime_product, Nat.cast_mul]
  change (((a : ℝ) * b * c) * ∏ p ∈ P (a * b * c), f p) * ((a : ℝ) * ∏ p ∈ P a, f p) =
    (((a : ℝ) * b) * ∏ p ∈ P (a * b), f p) * (((a : ℝ) * c) * ∏ p ∈ P (a * c), f p)
  calc
    _ = (a : ℝ) * a * b * c * ((∏ p ∈ P (a * b * c), f p) * ∏ p ∈ P a, f p) := by ring
    _ = _ := by rw [hP]; ring

  
theorem abl_totient_auxiliary_main_eq {ℓ e r₁ r₂ : ℕ} (hℓ : 0 < ℓ) (he : 0 < e)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h : r₁.Coprime r₂) (he₁ : e.Coprime r₁) (he₂ : e.Coprime r₂) :
    ((ℓ * e).totient : ℝ) ^ 2 * (ℓ * r₁ * r₂).totient =
      (ℓ.totient : ℝ) * (ℓ * e * r₁).totient * (ℓ * e * r₂).totient := by
  have hT : (ℓ.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hℓ).ne'
  have h₁ := abl_totient_joint_factors_eq hℓ he hr₁ he₁
  have h₂ := abl_totient_joint_factors_eq hℓ he hr₂ he₂
  have h₃ := abl_totient_joint_factors_eq hℓ hr₁ hr₂ h
  apply mul_right_cancel₀ hT
  calc
    _ = ((ℓ * e).totient : ℝ) ^ 2 * (((ℓ * r₁ * r₂).totient : ℝ) * ℓ.totient) := by ring
    _ = (((ℓ * e).totient : ℝ) * (ℓ * r₁).totient) * (((ℓ * e).totient : ℝ) * (ℓ * r₂).totient) := by
      rw [h₃]
      ring
    _ = _ := by rw [← h₁, ← h₂]; ring

 
 
theorem abl_reciprocal_totient_mul_eq_eulerProduct {m q : ℕ} (hm : 0 < m) (hq : 0 < q) :
    ((m * q).totient : ℝ)⁻¹ =
      ((q : ℝ) * m.totient)⁻¹ * ∏ p ∈ q.primeFactors \ m.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
  classical
  let f (p : ℕ) : ℝ := 1 - (p : ℝ)⁻¹
  let T := q.primeFactors \ m.primeFactors
  have hD : Disjoint m.primeFactors T := by
    exact disjoint_left.mpr fun p hp hq => (mem_sdiff.mp hq).2 hp
  have hSet : (m * q).primeFactors = m.primeFactors ∪ T := by
    rw [Nat.primeFactors_mul hm.ne' hq.ne']
    ext p
    simp only [T, mem_union, mem_sdiff]
    tauto
  have hEq : ((m * q).totient : ℝ) = ((q : ℝ) * m.totient) * ∏ p ∈ T, f p := by
    have h := abl_cast_totient_eq_prime_product (m * q)
    have h' := abl_cast_totient_eq_prime_product m
    change ((m * q).totient : ℝ) = (↑(m * q) : ℝ) * ∏ p ∈ (m * q).primeFactors, f p at h
    change (m.totient : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, f p at h'
    rw [h, hSet, prod_union hD, h', Nat.cast_mul]
    ring
  rw [hEq, mul_inv, prod_inv_distrib]

 
 
theorem abl_reciprocal_totient_mul_eq_squarefree_divisors {m q : ℕ}
    (hm : 0 < m) (hq : 0 < q) :
    ((m * q).totient : ℝ)⁻¹ =
      ((q : ℝ) * m.totient)⁻¹ *
        ∑ d ∈ q.divisors.filter Squarefree, if d.Coprime m then (d.totient : ℝ)⁻¹ else 0 := by
  classical
  let c (p : ℕ) : ℝ := if p ∣ m then 0 else ((p : ℝ) - 1)⁻¹
  have hE : (∏ p ∈ q.primeFactors \ m.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) =
      ∏ p ∈ q.primeFactors, (1 + c p) := by
    rw [show q.primeFactors \ m.primeFactors = q.primeFactors.filter (fun p => p ∉ m.primeFactors) by
      ext p; simp]
    rw [prod_filter]
    apply prod_congr rfl
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
    have hp₀ : (p : ℝ) ≠ 0 := by linarith
    have hp₁ : (p : ℝ) - 1 ≠ 0 := by linarith
    have hMem : p ∈ m.primeFactors ↔ p ∣ m :=
      ⟨Nat.dvd_of_mem_primeFactors, fun h => Nat.mem_primeFactors.mpr ⟨hpP, h, hm.ne'⟩⟩
    by_cases hd : p ∣ m
    · simp [c, hd, hMem]
    · simp only [c, hMem, hd, not_false_eq_true, ite_true, ite_false]
      have hInv : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / p := by field_simp
      rw [hInv, inv_div]
      field_simp
      ring
  rw [abl_reciprocal_totient_mul_eq_eulerProduct hm hq, hE, prod_one_add,
    Nat.sum_divisors_filter_squarefree hq.ne', Nat.factors_eq]
  apply congrArg (fun x : ℝ => ((q : ℝ) * m.totient)⁻¹ * x)
  apply sum_congr rfl
  intro s hs
  have hp (p : ℕ) (hp : p ∈ s) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
  rw [s.prod_val]
  have hc : (∏ p ∈ s, p).Coprime m ↔ ∀ p ∈ s, ¬ p ∣ m := by
    rw [Nat.coprime_prod_left_iff]
    exact forall_congr' fun p => forall_congr' fun hp' => (hp p hp').coprime_iff_not_dvd
  change (∏ p ∈ s, c p) =
    if (∏ p ∈ s, p).Coprime m then (((∏ p ∈ s, p).totient : ℝ))⁻¹ else 0
  by_cases h : (∏ p ∈ s, p).Coprime m
  · rw [ite_eq_left h]
    have hT : ((∏ p ∈ s, p).totient : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) := by
      have hProd (U : Finset ℕ) (hU : ∀ p ∈ U, Nat.Prime p) :
          (∏ p ∈ U, p).totient = ∏ p ∈ U, p.totient := by
        induction U using Finset.induction_on with
        | empty => simp
        | @insert p U hpU ih =>
          have hp' := hU p (mem_insert_self _ _)
          have hcop : p.Coprime (∏ q ∈ U, q) := by
            rw [Nat.coprime_prod_right_iff]
            intro q hq
            have hq' := hU q (mem_insert_of_mem hq)
            exact hp'.coprime_iff_not_dvd.mpr fun hd =>
              hpU (((Nat.dvd_prime hq').mp hd).resolve_left hp'.ne_one ▸ hq)
          rw [prod_insert hpU, Nat.totient_mul hcop, prod_insert hpU,
            ih (fun q hq => hU q (mem_insert_of_mem hq))]
      rw [hProd s hp, Nat.cast_prod]
      exact prod_congr rfl fun p hp' => by
        rw [Nat.totient_prime (hp p hp'), Nat.cast_sub (hp p hp').pos, Nat.cast_one]
    rw [hT, ← prod_inv_distrib]
    exact prod_congr rfl fun p hp' => ite_eq_right (hc.mp h p hp')
  · rw [ite_eq_right h]
    obtain ⟨p, hp', hd⟩ : ∃ p ∈ s, p ∣ m := by
      by_contra hNone
      exact h (hc.mpr fun p hp' hd => hNone ⟨p, hp', hd⟩)
    exact prod_eq_zero hp' (ite_eq_left hd)

end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5Totient

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_large_prime {H R r p : ℕ} (hr : r ∈ r4Rs H R) (hp : p.Prime) (hpr : p ∣ r) :
    ablRoughPrimeBound H < p := by
  have ht := (mem_filter.mp hr).2
  rw [roughMask_apply] at ht
  split at ht
  · rename_i h
    exact lt_of_not_ge fun hle => h.2 p hp hpr (Nat.mem_primesLE.mpr ⟨hle,hp⟩)
  · simp at ht

theorem r5_product {S : Finset ℕ} {z : ℕ} (hz : 0 < z) (hs : ∀ p ∈ S, z < p) :
    1 - (S.card:ℝ)/z ≤ ∏ p ∈ S, (1 - (p:ℝ)⁻¹) ∧
    (∏ p ∈ S, (1 - (p:ℝ)⁻¹)) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    obtain ⟨hl,hu⟩ := ih (fun q h => hs q (mem_insert_of_mem h))
    have hpz := hs p (mem_insert_self p S)
    have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
    have hj : (p:ℝ)⁻¹ ≤ (1:ℝ)/z := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hpz.le)
    have h₁ : 0 ≤ 1-(p:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1)
    rw [prod_insert hp,card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one,add_div]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (p:ℝ)⁻¹)]
    · exact (mul_le_mul_of_nonneg_left hu h₁).trans (by simp)

def r5Rho (l r : ℕ) : ℝ := r * (l.totient:ℝ) / (l*r).totient

theorem r5_rho {l H R r : ℕ} {δ : ℝ} (hl : 0 < l) (hr : r ∈ r4Rs H R)
    (hz : 0 < ablRoughPrimeBound H)
    (homega : (r.primeFactors.card:ℝ)/ablRoughPrimeBound H ≤ δ) (hδ : δ ≤ 1/2) :
    |r5Rho l r - 1| ≤ 2 * δ := by
  have hr₀ := (r4_zero_r_range hr).1
  let S := r.primeFactors \ l.primeFactors
  let P := ∏ p ∈ S, (1 - (p:ℝ)⁻¹)
  obtain ⟨h₁,h₂⟩ := r5_product (S := S) hz (by
    intro p hp
    obtain ⟨hpp,hpr,_⟩ := Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1
    exact r5_large_prime hr hpp hpr)
  have hc : (S.card:ℝ) / ablRoughPrimeBound H ≤ δ :=
    by
      refine le_trans ?_ homega
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity)
  have hp : 1-δ ≤ P := (sub_le_sub_left hc _).trans h₁
  have hp₀ : 0 < P := by linarith
  have hp₁ : P ≤ 1 := h₂
  have hEq : r5Rho l r = P⁻¹ := by
    have ht := abl_reciprocal_totient_mul_eq_eulerProduct hl hr₀
    rw [prod_inv_distrib] at ht
    have hpos := Nat.totient_pos.mpr hl
    rw [r5Rho,div_eq_mul_inv,ht,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  rw [hEq,abs_of_nonneg (sub_nonneg.mpr (one_le_inv₀ hp₀ |>.mpr hp₁))]
  have hδ₀ : 0 ≤ δ := by linarith
  rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hp₀]
  nlinarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ P by linarith) hδ₀]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5BadR

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

private theorem r5_dvd_fiber {X p : ℕ} (hp : 0 < p) (I : Finset ℕ)
    (hI : I ⊆ Ioc 0 X) : (I.filter (fun n => p ∣ n)).card ≤ X / p := by
  rw [← Nat.sub_zero (X / p), ← Nat.card_Ioc]
  refine card_le_card_of_injOn (fun n => n / p) ?_ ?_
  · intro n hn
    obtain ⟨hnI, hpd⟩ := mem_filter.mp hn
    obtain ⟨hn₀, hnX⟩ := mem_Ioc.mp (hI hnI)
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn₀ hpd) hp, Nat.div_le_div_right hnX⟩
  · intro a ha b hb he
    change a / p = b / p at he
    exact (Nat.mul_div_cancel' (mem_filter.mp ha).2).symm.trans
      ((congrArg (p * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))

theorem r5_bad_r {H R m : ℕ} {δ : ℝ} (hm : 0 < m) (hz : 0 < ablRoughPrimeBound H)
    (homega : (m.primeFactors.card:ℝ)/ablRoughPrimeBound H ≤ δ) :
    (∑ r ∈ r4Rs H R, if m.Coprime r then (0:ℝ) else 1) ≤ 2*R*δ := by
  let z := ablRoughPrimeBound H
  let T := m.primeFactors.filter (fun p => z < p)
  calc
    _ ≤ ∑ r ∈ r4Rs H R, ∑ p ∈ T, if p ∣ r then (1:ℝ) else 0 := by
      refine sum_le_sum fun r hr => ?_
      split
      · exact sum_nonneg (fun _ _ => by split <;> norm_num)
      · rename_i h
        obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd (show m.gcd r ≠ 1 from h)
        have hpr := hg.trans (Nat.gcd_dvd_right m r)
        have hT : p ∈ T := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨hp,hg.trans (Nat.gcd_dvd_left m r),hm.ne'⟩,r5_large_prime hr hp hpr⟩
        simpa only [ite_eq_left hpr] using single_le_sum
          (f := fun p => if p ∣ r then (1:ℝ) else 0) (fun _ _ => by split <;> norm_num) hT
    _ = ∑ p ∈ T, (((r4Rs H R).filter (fun r => p ∣ r)).card : ℝ) := by
      rw [sum_comm]; simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    _ ≤ ∑ _ ∈ T, (↑(2*R:ℕ):ℝ) / z := by
      refine sum_le_sum fun p hp => ?_
      have hzp := (mem_filter.mp hp).2
      refine (Nat.cast_le.mpr (r5_dvd_fiber (hz.trans hzp) _ (r4_zero_r_sub H R))).trans ?_
      exact Nat.cast_div_le.trans (div_le_div_of_nonneg_left (by positivity)
        (by exact_mod_cast hz) (by exact_mod_cast hzp.le))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_div_left_comm]
      have hc : (T.card:ℝ) / z ≤ δ := (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)).trans homega
      exact mul_le_mul_of_nonneg_left hc (by positivity)

def r5Err (l m r : ℕ) := (if m.Coprime r then r5Rho l r else 0) - 1

theorem r5_err_energy {H R m l : ℕ} {δ : ℝ} (hm : 0 < m) (hl : 0 < l)
    (hz : 0 < ablRoughPrimeBound H)
    (homega : (m.primeFactors.card:ℝ)/ablRoughPrimeBound H ≤ δ)
    (hrω : ∀ r ∈ r4Rs H R, (r.primeFactors.card:ℝ)/ablRoughPrimeBound H ≤ δ)
    (hδ : δ ≤ 1/2) :
    (∑ r ∈ r4Rs H R, |r5Err l m r|^2) ≤ 6*R*δ := by
  have hδ₀ : 0 ≤ δ := le_trans (by positivity) homega
  calc
    _ ≤ ∑ r ∈ r4Rs H R, (2*δ + if m.Coprime r then (0:ℝ) else 1) := by
      refine sum_le_sum fun r hr => ?_
      unfold r5Err
      split
      · have h := r5_rho hl hr hz (hrω r hr) hδ
        rw [add_zero]
        exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by nlinarith)
      · norm_num; linarith
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      have hc : ((r4Rs H R).card:ℝ) ≤ 2*R := by
        have h := card_le_card (r4_zero_r_sub H R)
        rw [Nat.card_Ioc,Nat.sub_zero] at h
        exact_mod_cast h
      exact (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
        (r5_bad_r (R := R) hm hz homega)).trans_eq (by ring)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5Loss

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5Loss (H R d l m : ℕ) (ell : ℕ → ℕ → ℂ) :=
  ∑ r ∈ r4Rs H R, ‖ell d r / (r:ℂ)‖ * |r5Err l m r|

theorem r5_loss_nonneg (H R d l m : ℕ) (ell : ℕ → ℕ → ℂ) : 0 ≤ r5Loss H R d l m ell :=
  sum_nonneg fun _ _ => by positivity

private theorem pay {L : ℝ} (hl : 12 ≤ L) (a b : ℕ) :
    12*(1+L)^b * (L^(a+2*b+1))⁻¹ ≤ (L^a)⁻¹ := by
  have h₀ : 0 < L := by linarith
  calc
    _ ≤ L*(L^2)^b * (L^(a+2*b+1))⁻¹ := by
      have h : 1+L ≤ L^2 := by nlinarith
      gcongr
    _ = _ := by rw [← pow_mul,pow_succ,pow_add]; field_simp

theorem r5_loss_le (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (D R d l m : ℕ) (ell : ℕ → ℕ → ℂ), R4Lambda J D R H ell →
    d ∈ r4Ds H D → 0 < R → 2*R ≤ H → 0 < l → 0 < m → m ≤ H →
    r5Loss H R d l m ell ^ 2 ≤ ((d.divisors.card : ℝ)^J)^2 * ((Real.log H)^a)⁻¹ := by
  let b := r4ZeroLoss J
  let t := a+2*b+1
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (abl_eventually_roughPrime_omega_budget 1 t),
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 12] with
    H hw hL D R d l m ell he hd hR hRH hl hm hmH
  let L := Real.log H
  change 12 ≤ L at hL
  have hL₀ : 0 < L := by linarith
  have hδ : (L^t)⁻¹ ≤ 1/2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have h : L ≤ L^t := le_self_pow₀ (by linarith) (by unfold t; omega)
    linarith
  have hw' (j : ℕ) (hj : 0 < j) (hjH : j ≤ H) :=
    hw.2 j hj (by rw [pow_one];exact_mod_cast hjH)
  have hE := r5_err_energy (R := R) hm hl hw.1 (hw' _ hm hmH)
    (fun r hr => hw' _ (r4_zero_r_range hr).1 ((r4_zero_r_range hr).2.2.trans hRH)) hδ
  have hτ := r4_lambda_mass he hR hRH hd
  refine (sum_mul_sq_le_sq_mul_sq (r4Rs H R) (fun r => ‖ell d r / (r:ℂ)‖)
    (fun r => |r5Err l m r|)).trans ?_
  have hτ₀ := (sum_nonneg (fun _ _ => sq_nonneg _)).trans hτ
  refine (mul_le_mul hτ hE (sum_nonneg fun _ _ => sq_nonneg _) hτ₀).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pay hL a b) (sq_nonneg _))
  change (2*(1+L)^b/R)*(d.divisors.card:ℝ)^(2*J) * (6*R*(L^(a+2*b+1))⁻¹) ≤ _
  rw [Nat.mul_comm 2 J,pow_mul]
  exact le_of_eq (by field_simp;ring)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5EnergyDefs

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5RowMass (N : ℕ) (A : ℕ → ℝ) (e u : ℕ) : ℝ :=
  ∑ n ∈ Ioc N (2*N), if n % e = u then |A n| else 0

def r5EnergyPow (J : ℕ) := 532 + 2*(2^(2*(J+1)+1)-1)

theorem r5_row_mass_nonneg (N : ℕ) (A : ℕ → ℝ) (e u : ℕ) : 0 ≤ r5RowMass N A e u :=
  sum_nonneg (fun _ _ => by split <;> simp)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module HBDispersion

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Finset
open scoped Classical
noncomputable section

  
theorem hb_disp_class_sum {s : ℕ} [NeZero s] (I : Finset ℕ) (a : ℕ → ℂ) :
    (∑ u : (ZMod s)ˣ, ablUnitClassMass I a u) =
    ∑ n ∈ I, if n.Coprime s then a n else 0 := by
  unfold ablUnitClassMass
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : n.Coprime s
  · obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime n s).mpr h
    rw [← hu, ite_eq_left h]
    simp [Units.val_inj]
  · have hn (u : (ZMod s)ˣ) : (n : ZMod s) ≠ (u : ZMod s) := by
      intro he
      exact h ((ZMod.isUnit_iff_coprime n s).mp (he ▸ u.isUnit))
    simp [hn,h]

private theorem hb_disp_norm_coe (x : ℂ) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) = x * star x := by
  rw [Complex.sq_norm, Complex.star_def, Complex.mul_conj]

 
 
theorem hb_disp_class_square {s : ℕ} [NeZero s] (I : Finset ℕ) (a : ℕ → ℂ) :
    (((∑ u : (ZMod s)ˣ, ‖ablUnitClassMass I a u‖ ^ 2) : ℝ) : ℂ) =
      ∑ n ∈ I, ∑ n' ∈ I,
      if n.Coprime s ∧ (n : ZMod s) = (n' : ZMod s) then a n * star (a n') else 0 := by
  simp only [Complex.ofReal_sum, hb_disp_norm_coe, ablUnitClassMass, star_sum,
    sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n' _ => ?_
  by_cases h : n.Coprime s
  · obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime n s).mpr h
    rw [← hu]
    simp only [Units.val_inj, ite_mul, zero_mul]
    rw [sum_ite_eq]
    rw [ite_eq_left (mem_univ u)]
    by_cases hp : (n' : ZMod s) = (u : ZMod s)
    · rw [ite_eq_left hp, ite_eq_left (And.intro h hp.symm)]
    · rw [ite_eq_right hp, ite_eq_right (fun hh : n.Coprime s ∧ (u : ZMod s) = (n' : ZMod s) => hp hh.2.symm)]
      simp
  · have hn (u : (ZMod s)ˣ) : (n : ZMod s) ≠ (u : ZMod s) := by
      intro he
      exact h ((ZMod.isUnit_iff_coprime n s).mp (he ▸ u.isUnit))
    simp [hn,h]

  
theorem hb_disp_class_variance {s : ℕ} [NeZero s] (f : (ZMod s)ˣ → ℂ) :
    (∑ u, ‖f u‖ ^ 2) - ‖∑ u, f u‖ ^ 2 / (s.totient : ℝ) = ablClassVariance f := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast,
    hb_disp_norm_coe, ablClassVariance]
  exact abl_reduced_class_covariance f f

 
 
theorem hb_disp_zero_le_variance {l e : ℕ} [NeZero l] [NeZero e] (hle : l.Coprime e)
    (I : Finset ℕ) (a : ℕ → ℂ) :
    (∑ u : (ZMod (l * e))ˣ, ‖ablUnitClassMass I a u‖ ^ 2) -
      (∑ u : (ZMod e)ˣ, ‖ablUnitClassMass I (fun n => if n.Coprime l then a n else 0) u‖ ^ 2) /
        (l.totient : ℝ) ≤
    ablClassVariance (ablUnitClassMass (s := l * e) I a) := by
  let f := ablUnitClassMass (s := l * e) I a
  let g := ablUnitClassMass (s := e) I (fun n => if n.Coprime l then a n else 0)
  have heq : (∑ u, f u) = ∑ u, g u := by
    dsimp only [f,g]
    rw [hb_disp_class_sum, hb_disp_class_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [Nat.coprime_mul_iff_right]
    split_ifs <;> first | rfl | tauto
  have hcs : ‖∑ u, g u‖ ^ 2 ≤ (e.totient : ℝ) * ∑ u, ‖g u‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa [ZMod.card_units_eq_totient] using sum_mul_sq_le_sq_mul_sq univ
      (fun _ : (ZMod e)ˣ => (1:ℝ)) (fun u => ‖g u‖)
  change (∑ u, ‖f u‖ ^ 2) - (∑ u, ‖g u‖ ^ 2) / (l.totient : ℝ) ≤ ablClassVariance f
  rw [← hb_disp_class_variance, heq, Nat.totient_mul hle, Nat.cast_mul]
  refine sub_le_sub_left ?_ _
  have he : (0 : ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos e)
  rw [mul_comm (l.totient : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ he).mpr (by rwa [mul_comm])) (by positivity)

  
theorem hb_disp_zero_le_twists {l e : ℕ} [NeZero l] [NeZero e] (hle : l.Coprime e)
    (I : Finset ℕ) (a : ℕ → ℂ) :
    ((l * e).totient : ℝ) * ((∑ u : (ZMod (l * e))ˣ, ‖ablUnitClassMass I a u‖ ^ 2) -
      (∑ u : (ZMod e)ˣ, ‖ablUnitClassMass I (fun n => if n.Coprime l then a n else 0) u‖ ^ 2) /
        (l.totient : ℝ)) ≤
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (l*e))).erase 1,
      ‖∑ n ∈ I, a n * χ (n : ZMod (l*e))‖ ^ 2 := by
  rw [← abl_classVariance_eq_nonprincipal]
  exact mul_le_mul_of_nonneg_left (hb_disp_zero_le_variance hle I a) (by positivity)

  
structure HBDispRow where
  aux : ℕ
  q : ℕ
  d : ℕ
  m : ℕ
  aux_pos : 0 < aux

instance (w : HBDispRow) : NeZero w.aux := ⟨w.aux_pos.ne'⟩

def hbDispSharp (H : ℕ) (w : HBDispRow) (n r : ℕ) : ℂ :=
  if w.m * n % (w.q * w.d * r) = H % (w.q * w.d * r) then 1 else 0

def hbDispPrincipal (w : HBDispRow) (n r : ℕ) : ℂ :=
  if n.Coprime (w.q*w.d*r) ∧ w.m.Coprime (w.q*w.d)
  then 1 / ((r : ℂ) * ((w.q*w.d).totient : ℂ)) else 0

def hbDispTerm (H : ℕ) (R : Finset ℕ) (a : ℕ → ℂ) (v : ℕ → ℕ → ℂ)
    (w : HBDispRow) (n : ℕ) : ℂ :=
  ∑ r ∈ R, if r.Coprime w.aux then
    a n * v w.d r * (hbDispSharp H w n r - hbDispPrincipal w n r) else 0

def hbDispMass (H : ℕ) (I R : Finset ℕ) (a : ℕ → ℂ) (v : ℕ → ℕ → ℂ)
    (w : HBDispRow) (u : (ZMod w.aux)ˣ) : ℂ :=
  ablUnitClassMass I (hbDispTerm H R a v w) u

 

 
theorem hb_disp_first_cauchy (H : ℕ) (I R : Finset ℕ) (a : ℕ → ℂ) (v : ℕ → ℕ → ℂ)
    (S : Finset HBDispRow) (b : HBDispRow → ℂ) :
    ‖∑ w ∈ S, b w * (∑ n ∈ I, if n.Coprime w.aux then hbDispTerm H R a v w n else 0)‖ ^ 2 ≤
    (∑ w ∈ S, (w.aux.totient : ℝ) * ‖b w‖ ^ 2) *
    (∑ w ∈ S, ∑ u : (ZMod w.aux)ˣ, ‖hbDispMass H I R a v w u‖ ^ 2) := by
  let U (w : HBDispRow) := (univ : Finset (ZMod w.aux)ˣ)
  let T := S.sigma U
  let x (i : Σ w : HBDispRow, (ZMod w.aux)ˣ) := b i.1
  let y (i : Σ w : HBDispRow, (ZMod w.aux)ˣ) := hbDispMass H I R a v i.1 i.2
  have hcs : ‖∑ i ∈ T, x i * y i‖ ^ 2 ≤
      (∑ i ∈ T, ‖x i‖ ^ 2) * (∑ i ∈ T, ‖y i‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa only [norm_mul] using sum_mul_sq_le_sq_mul_sq T (fun i => ‖x i‖) (fun i => ‖y i‖)
  dsimp only [T] at hcs
  simp only [sum_sigma, U, x, y, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    ZMod.card_units_eq_totient, hbDispMass, hb_disp_class_sum] at hcs
  exact hcs

  
theorem hb_disp_smoothed (H : ℕ) (I R : Finset ℕ) (a : ℕ → ℂ) (v : ℕ → ℕ → ℂ)
    {S T : Finset HBDispRow} (b : HBDispRow → ℂ) (G : HBDispRow → ℝ)
    (hST : S ⊆ T) (hG : ∀ w ∈ T, 0 ≤ G w) (hGS : ∀ w ∈ S, 1 ≤ G w) :
    ‖∑ w ∈ S, b w * (∑ n ∈ I, if n.Coprime w.aux then hbDispTerm H R a v w n else 0)‖ ^ 2 ≤
    (∑ w ∈ S, (w.aux.totient : ℝ) * ‖b w‖ ^ 2) *
    (∑ w ∈ T, G w * ∑ u : (ZMod w.aux)ˣ, ‖hbDispMass H I R a v w u‖ ^ 2) := by
  refine (hb_disp_first_cauchy H I R a v S b).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (sum_le_sum (fun w hw => le_mul_of_one_le_left (by positivity) (hGS w hw))).trans
    (sum_le_sum_of_subset_of_nonneg hST (fun w hw _ => mul_nonneg (hG w hw) (by positivity)))

 
 
theorem hb_disp_expand (H : ℕ) (I R : Finset ℕ) (a : ℕ → ℂ) (v : ℕ → ℕ → ℂ)
    (w : HBDispRow) :
    (((∑ u : (ZMod w.aux)ˣ, ‖hbDispMass H I R a v w u‖ ^ 2) : ℝ) : ℂ) =
    ∑ n ∈ I, ∑ n' ∈ I,
      if n.Coprime w.aux ∧ (n : ZMod w.aux) = (n' : ZMod w.aux)
      then ∑ r ∈ R, ∑ r' ∈ R,
        if r.Coprime w.aux ∧ r'.Coprime w.aux then
          a n * v w.d r * star (a n' * v w.d r') *
          (hbDispSharp H w n r * star (hbDispSharp H w n' r') -
            hbDispSharp H w n r * star (hbDispPrincipal w n' r') -
            hbDispPrincipal w n r * star (hbDispSharp H w n' r') +
            hbDispPrincipal w n r * star (hbDispPrincipal w n' r'))
        else 0
      else 0 := by
  unfold hbDispMass
  rw [hb_disp_class_square]
  refine sum_congr rfl fun n _ => sum_congr rfl fun n' _ => ?_
  split_ifs with h
  · unfold hbDispTerm
    simp only [star_sum, sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
    by_cases hr : r.Coprime w.aux
    · rw [ite_eq_left hr]
      by_cases hp : r'.Coprime w.aux
      · rw [ite_eq_left hp, ite_eq_left (And.intro hr hp), star_mul, star_sub]
        ring
      · rw [ite_eq_right hp, ite_eq_right (fun h : r.Coprime w.aux ∧ r'.Coprime w.aux => hp h.2)]
        simp
    · rw [ite_eq_right hr, ite_eq_right (fun h : r.Coprime w.aux ∧ r'.Coprime w.aux => hr h.1)]
      simp
  · rfl

 
 
def hbDispCollected (l : ℕ) (R : Finset ℕ) (a v : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ r ∈ R, (v r / (r : ℂ)) * (if n.Coprime (l*r) then a n else 0)

theorem hb_disp_collect_twists {l e : ℕ} [NeZero l] [NeZero e] (I R : Finset ℕ)
    (a v : ℕ → ℂ) (χ : DirichletCharacter ℂ (l*e)) :
    (∑ n ∈ I, hbDispCollected l R a v n * χ (n : ZMod (l*e))) =
    ∑ r ∈ R, (v r / (r : ℂ)) *
      ∑ n ∈ I, (if n.Coprime r then a n else 0) * χ (n : ZMod (l*e)) := by
  unfold hbDispCollected
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  by_cases hl : n.Coprime l
  · have hh : n.Coprime (l*r) ↔ n.Coprime r :=
      Nat.coprime_mul_iff_right.trans (and_iff_right hl)
    simp only [hh, mul_assoc]
  · have hu : ¬ IsUnit (n : ZMod (l*e)) := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right]
      exact fun h => hl h.1
    simp only [MulChar.map_nonunit χ hu, mul_zero]

 

 
theorem hb_disp_zero_to_masks {l e : ℕ} [NeZero l] [NeZero e] (hle : l.Coprime e)
    (I R : Finset ℕ) (a v : ℕ → ℂ) :
    let U := hbDispCollected l R a v
    (∑ u : (ZMod (l * e))ˣ, ‖ablUnitClassMass I U u‖ ^ 2) -
      (∑ u : (ZMod e)ˣ, ‖ablUnitClassMass I (fun n => if n.Coprime l then U n else 0) u‖ ^ 2) /
      (l.totient : ℝ) ≤
    (∑ r ∈ R, ‖v r / (r : ℂ)‖ ^ 2) *
      ∑ r ∈ R, ablClassVariance (ablUnitClassMass (s := l*e) I
        (fun n => if n.Coprime r then a n else 0)) := by
  dsimp only
  have hpos : (0:ℝ) < (l*e).totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos (l*e))
  apply (mul_le_mul_iff_right₀ hpos).mp
  refine (hb_disp_zero_le_twists hle I (hbDispCollected l R a v)).trans ?_
  rw [mul_left_comm, mul_sum _ _ ((↑(l*e).totient : ℝ)) ]
  simp only [abl_classVariance_eq_nonprincipal]
  rw [sum_comm (s := R)]
  rw [mul_sum]
  refine sum_le_sum fun χ hχ => ?_
  rw [hb_disp_collect_twists]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  simpa only [norm_mul] using sum_mul_sq_le_sq_mul_sq R
    (fun r => ‖v r / (r : ℂ)‖)
    (fun r => ‖∑ n ∈ I, (if n.Coprime r then a n else 0) * χ (n : ZMod (l*e))‖)

 

 
theorem hb_disp_zero_mode {l e : ℕ} [NeZero l] [NeZero e] (hle : l.Coprime e)
    (I R : Finset ℕ) (a v : ℕ → ℂ) :
    let U := hbDispCollected l R a v
    let V := fun n => if n.Coprime l then U n else 0
    ((∑ n ∈ I, ∑ n' ∈ I, if n.Coprime (l*e) ∧
        (n : ZMod (l*e)) = (n' : ZMod (l*e))
        then U n * star (U n') else 0) -
      (∑ n ∈ I, ∑ n' ∈ I, if n.Coprime e ∧ (n : ZMod e) = (n' : ZMod e)
        then V n * star (V n') else 0) / (l.totient : ℂ)).re ≤
    (∑ r ∈ R, ‖v r / (r : ℂ)‖ ^ 2) *
      ∑ r ∈ R, ablClassVariance (ablUnitClassMass (s := l*e) I
        (fun n => if n.Coprime r then a n else 0)) := by
  intro U V
  rw [← hb_disp_class_square (s := l*e) I U, ← hb_disp_class_square (s := e) I V,
    ← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.ofReal_re]
  exact hb_disp_zero_to_masks hle I R a v

 

 
theorem hb_disp_density_cancel (l r t : ℕ) (hl : 0 < l) (hr : 0 < r)
    (ht : 0 < t) (M joint : ℂ) :
    M * joint / ((l:ℂ)*r*t) -
      M / ((l:ℂ)*r) / ((t:ℂ)*l.totient) -
      M / ((l:ℂ)*t) / ((r:ℂ)*l.totient) +
      (M * (l.totient:ℂ) / (l:ℂ)) / ((r:ℂ)*l.totient) / ((t:ℂ)*l.totient) =
    M / ((l:ℂ)*r*t) * (joint - 1 / (l.totient:ℂ)) := by
  have h1 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have h2 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h3 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hp : (l.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hl).ne'
  field_simp
  ring

 
 
theorem hb_disp_auxiliary_average (H : ℕ) (I R E : Finset ℕ) (a : ℕ → ℂ)
    (v : ℕ → ℕ → ℂ) {S T : Finset HBDispRow} (b : HBDispRow → ℂ)
    (G : HBDispRow → ℝ) (hST : S ⊆ T) (hG : ∀ w ∈ T, 0 ≤ G w)
    (hGS : ∀ w ∈ S, 1 ≤ G w) :
    ‖(∑ w ∈ S, b w * (∑ n ∈ I, if n.Coprime w.aux then hbDispTerm H R a v w n else 0)) /
        (E.card : ℂ)‖ ^ 2 ≤
    ((∑ w ∈ S, (w.aux.totient : ℝ) * ‖b w‖ ^ 2) / (E.card : ℝ)^2) *
    (∑ w ∈ T, G w * ∑ u : (ZMod w.aux)ˣ, ‖hbDispMass H I R a v w u‖ ^ 2) := by
  rw [norm_div, Complex.norm_natCast, div_pow, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hb_disp_smoothed H I R a v b G hST hG hGS) (by positivity)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5Kernel

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5Kernel (H l m n r : ℕ) : ℂ :=
  (if m*n % (l*r) = H % (l*r) then 1 else 0) -
    (if n.Coprime (l*r) ∧ m.Coprime l then 1 / ((r:ℂ)*(l.totient:ℂ)) else 0)

theorem r5_kernel_eq (H n r : ℕ) (w : HBDispRow) :
    r5Kernel H (w.q*w.d) w.m n r = hbDispSharp H w n r - hbDispPrincipal w n r := rfl

theorem r5_kernel_diff {H l m n r : ℕ} (hl : 0 < l) (hr : 0 < r) :
    ablDispersionRowDiscrepancy H (m*n) (l*r) - r5Kernel H l m n r =
    if n.Coprime (l*r) ∧ m.Coprime l then
      -((r5Err l m r:ℂ) / ((r:ℂ)*(l.totient:ℂ))) else 0 := by
  have ht := Nat.totient_pos.mpr hl
  have hf : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hf' : (l.totient:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hc : (m*n).Coprime (l*r) ↔ (n.Coprime (l*r) ∧ m.Coprime l) ∧ m.Coprime r := by
    rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
    tauto
  have hx : (if m*n ≡ H [MOD l*r] then (1:ℂ) else 0) = (if m*n % (l*r) = H % (l*r) then 1 else 0) := by
    split_ifs <;> first | rfl | contradiction
  unfold ablDispersionRowDiscrepancy r5Kernel r5Err
  rw [hx]
  by_cases h : n.Coprime (l*r) ∧ m.Coprime l
  · by_cases hg : m.Coprime r
    · rw [ite_eq_left (hc.mpr ⟨h,hg⟩),ite_eq_left h,ite_eq_left h,ite_eq_left hg]
      simp only [r5Rho,Complex.ofReal_sub,Complex.ofReal_one,
        Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast]
      have h₀ := Nat.totient_pos.mpr (Nat.mul_pos hl hr)
      field_simp; ring
    · rw [ite_eq_right (fun ht => hg (hc.mp ht).2),ite_eq_left h,ite_eq_left h,ite_eq_right hg]
      push_cast;ring
  · rw [ite_eq_right (fun ht => h (hc.mp ht).1),ite_eq_right h,ite_eq_right h];ring

theorem r5_diff_norm {H l m n r : ℕ} (hl : 0 < l) (hr : 0 < r) (a : ℝ) (v : ℂ) :
    ‖(a:ℂ)*v*ablDispersionRowDiscrepancy H (m*n) (l*r) -
      (a:ℂ)*v*r5Kernel H l m n r‖ ≤
      |a| * (‖v / (r:ℂ)‖ * |r5Err l m r|) / l.totient := by
  rw [← mul_sub,r5_kernel_diff hl hr]
  split
  · simp only [norm_mul,norm_neg,norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
    exact le_of_eq (by ring)
  · rw [mul_zero,norm_zero]; positivity

def r5Inner (H N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (e u m q d : ℕ) : ℂ :=
  ∑ n ∈ Ioc N (2*N), ∑ r ∈ r4Rs H R,
    if n % e = u then
      if n.Coprime e ∧ (q*d*r).Coprime e then
        (A n:ℂ) * ell d r * r5Kernel H (q*d) m n r
      else 0
    else 0

theorem r5_row_error (H N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (e u m q d : ℕ) (hl : 0 < q*d) :
    ‖r4Inner H N R A ell e u m q d - r5Inner H N R A ell e u m q d‖ ≤
    r5RowMass N A e u * r5Loss H R d (q*d) m ell / (q*d).totient := by
  unfold r4Inner r5Inner r5RowMass
  rw [← sum_sub_distrib,sum_mul,sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [← sum_sub_distrib,r5Loss,mul_sum,sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
  split_ifs
  · exact r5_diff_norm hl (r4_zero_r_range hr).1 _ _
  all_goals simp only [sub_self,norm_zero]; positivity

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4ShortZeroPair

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r4ZeroKernel (m e x y : ℕ) : ℂ :=
  if x % e = y % e then (if x % m = y % m then 1 else 0) - (m.totient:ℂ)⁻¹ else 0

def r4ZeroPair (m e : ℕ) (I : Finset ℕ) (a : ℕ → ℂ) : ℂ :=
  ∑ x ∈ I.filter (fun n => n.Coprime (m*e)),
    ∑ y ∈ I.filter (fun n => n.Coprime (m*e)),
      a x * star (a y) * r4ZeroKernel m e x y

theorem r4_self_covariance {s : ℕ} (hs : 0 < s) (I : Finset ℕ) (a : ℕ → ℂ) :
    (hbClassVar s I a:ℂ) = ablModulusCovariance s I I a a := by
  let : NeZero s := ⟨hs.ne'⟩
  simp only [hbClassVar,ablModulusCovariance,dite_eq_left hs,ablClassCovariance]
  rw [abl_reduced_class_covariance]
  simp only [ablClassVariance,Complex.ofReal_sum,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

private theorem r4_zero_kernel_diff {m e : ℕ} (hc : m.Coprime e) (x y : ℕ) :
    r4ZeroKernel m e x y =
      ((if (x:ZMod (m*e)) = (y:ZMod (m*e)) then (1:ℂ) else 0) -
        ((m*e).totient:ℂ)⁻¹) -
      ((if (x:ZMod e) = (y:ZMod e) then (1:ℂ) else 0) -
        (e.totient:ℂ)⁻¹)/(m.totient:ℂ) := by
  have hxy : x % (m*e) = y % (m*e) ↔ x % m = y % m ∧ x % e = y % e :=
    (Nat.modEq_and_modEq_iff_modEq_mul hc).symm
  simp only [r4ZeroKernel,ZMod.natCast_eq_natCast_iff',hxy,Nat.totient_mul hc,
    Nat.cast_mul,mul_inv,div_eq_mul_inv]
  by_cases h : x % e = y % e <;> simp only [h, and_true, and_false,ite_true,ite_false] <;> ring

theorem r4_zero_pair_diff {m e : ℕ} (hm : 0 < m) (he : 0 < e) (hc : m.Coprime e)
    (I : Finset ℕ) (a : ℕ → ℂ) :
    r4ZeroPair m e I a = (hbClassVar (m*e) I a:ℂ) -
      (hbClassVar e (I.filter (fun n => n.Coprime m)) a:ℂ)/(m.totient:ℂ) := by
  have hi : (I.filter (fun n => n.Coprime m)).filter (fun n => n.Coprime e) =
      I.filter (fun n => n.Coprime (m*e)) := by
    ext n
    simp only [mem_filter,Nat.coprime_mul_iff_right,and_assoc]
  rw [r4_self_covariance (Nat.mul_pos hm he),r4_self_covariance he,
    abl_modulusCovariance_eq_pair_kernel (Nat.mul_pos hm he),
    abl_modulusCovariance_eq_pair_kernel he,hi]
  simp only [r4ZeroPair,r4_zero_kernel_diff hc,mul_sub,← mul_div_assoc,
    sum_sub_distrib,sub_div,sum_div]

theorem r4_zero_pair_le {m e : ℕ} (hm : 0 < m) (he : 0 < e) (hc : m.Coprime e)
    (I : Finset ℕ) (a : ℕ → ℂ) :
    (r4ZeroPair m e I a).re ≤ hbClassVar (m*e) I a := by
  have h := div_nonneg (r4_hb_variance_nonneg e (I.filter (fun n => n.Coprime m)) a)
    (Nat.cast_nonneg (α := ℝ) m.totient)
  rw [r4_zero_pair_diff hm he hc, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    ← Complex.ofReal_sub,Complex.ofReal_re]
  exact sub_le_self _ h

def r4ZeroMain (H N Q D R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) : ℝ :=
  ∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D,
    ∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e),
      (r4ZeroPair (q*d) e (Ioc N (2*N)) (r4ZeroU H R ell a q d e)).re / ((q:ℝ)*d)

theorem r4_zero_main_le (H N Q D R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) :
    r4ZeroMain H N Q D R ell a ≤ r4ZeroSum H N Q D R ell a := by
  refine sum_le_sum fun q hq => sum_le_sum fun d hd => sum_le_sum fun e he => ?_
  have hm := Nat.mul_pos (mem_filter.mp hq).2.1.pos (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  obtain ⟨he,hc⟩ := mem_filter.mp he
  have hep : 0 < e := by
    unfold r4Aux at he
    split at he
    · rw [mem_singleton] at he
      omega
    · exact (mem_filter.mp he).2.pos
  exact div_le_div_of_nonneg_right (r4_zero_pair_le hm hep hc _ _) (by positivity)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5Row

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5Right (H N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (w : R4Row) :=
  r5Inner H N R A ell w.1.1 w.1.2 w.2.1 w.2.2.1 w.2.2.2

def r5Variance (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) : ℝ :=
  ∑ w ∈ r4Outer H M N Q D, ‖r5Right H N R A ell w‖^2

def r5VarianceError (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) : ℝ :=
  ∑ w ∈ r4Outer H M N Q D, ‖r4Right H N R A ell w - r5Right H N R A ell w‖^2

theorem r5_split (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    r4Variance H M N Q D R A ell ≤
      2*r5Variance H M N Q D R A ell + 2*r5VarianceError H M N Q D R A ell := by
  unfold r4Variance r5Variance r5VarianceError
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  let x := r4Right H N R A ell w
  let y := r5Right H N R A ell w
  have h : ‖x‖ ≤ ‖y‖ + ‖x-y‖ := by
      calc
        _ = ‖y+(x-y)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
  exact (pow_le_pow_left₀ (norm_nonneg x) h 2).trans (by nlinarith [sq_nonneg (‖y‖-‖x-y‖)])

theorem r5_control (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → R4Scale H (r4X H N) Q D R → R4Lambda J D R H ell →
      r5VarianceError H M N Q D R A ell ≤
      (∑ w ∈ r4Outer H M N Q D, ((w.2.2.2.divisors.card:ℝ)^J /
        ((w.2.2.1*w.2.2.2).totient:ℝ) * r5RowMass N A w.1.1 w.1.2)^2)
      * ((Real.log H)^a)⁻¹ := by
  filter_upwards [r5_loss_le J a,r4_zero_scales] with H hh h0 P M N Q D R B A ell hp hs he
  have hN := hp.short
  have hM : 2*M ≤ H :=
    ((Nat.mul_le_mul_right M (show 2 ≤ N by omega)).trans_eq (Nat.mul_comm _ _)).trans hp.upper
  have hR := (h0 N Q D R (by omega) hp.exponent hs).2
  rw [r5VarianceError,sum_mul]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨_,hmd⟩ := mem_product.mp hw
  obtain ⟨hm,hqd⟩ := mem_product.mp hmd
  obtain ⟨hq,hd⟩ := mem_product.mp hqd
  have hl := Nat.mul_pos (mem_filter.mp hq).2.1.pos (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  have h := hh _ _ _ _ _ _ he hd hs.rpos hR hl (mem_filter.mp hm).2.pos
    ((mem_Ioc.mp (mem_filter.mp hm).1).2.trans hM)
  refine (pow_le_pow_left₀ (norm_nonneg _) (r5_row_error H N R A ell w.1.1 w.1.2 w.2.1 _ _ hl) 2).trans ?_
  rw [div_pow,mul_pow]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ScaledPoisson

-/
section
open MeasureTheory
open scoped Asymptotics FourierTransform SchwartzMap

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem fourier_comp_mul_pos (f : ℝ → ℂ) {L : ℝ} (hL : 0 < L) (t : ℝ) :
    𝓕 (fun x : ℝ => f (L * x)) t = (↑L⁻¹ : ℂ) * 𝓕 f (t / L) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  let g (x : ℝ) := Complex.exp ((↑(-2 * Real.pi * x * (t / L)) : ℂ) * Complex.I) * f x
  have hphase (x : ℝ) : Complex.exp ((↑(-2 * Real.pi * x * t) : ℂ) * Complex.I) * f (L * x) =
      g (L * x) := by
    dsimp [g]
    rw [show -2 * Real.pi * x * t = -2 * Real.pi * (L * x) * (t / L) by
      field_simp [hL.ne']]
  simp_rw [hphase]
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hL)]
  simp only [Complex.real_smul, g]

theorem exists_schwartz_dilate (f : 𝓢(ℝ, ℂ)) {L : ℝ} (hL : 0 < L) :
    ∃ g : 𝓢(ℝ, ℂ), ∀ u, g u = f (L * u) := by
  let A : ℝ →L[ℝ] ℝ := L • ContinuousLinearMap.id ℝ ℝ
  have hA (u : ℝ) : A u = L * u := rfl
  have hanti : AntilipschitzWith ⟨L⁻¹, inv_nonneg.mpr hL.le⟩ A := by
    apply AntilipschitzWith.of_le_mul_dist
    intro u v
    rw [hA, hA, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hL]
    change |u - v| ≤ L⁻¹ * (L * |u - v|)
    rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  exact ⟨SchwartzMap.compCLMOfAntilipschitz ℝ A.hasTemperateGrowth hanti f, fun _ => rfl⟩

theorem schwartz_shifted_lattice_poisson (f : 𝓢(ℝ, ℂ)) {L : ℝ} (hL : 0 < L) (x : ℝ) :
    (∑' n : ℤ, f (x + L * n)) = ∑' m : ℤ,
      (↑L⁻¹ : ℂ) * 𝓕 (f : ℝ → ℂ) ((m : ℝ) / L) *
        fourier m ((x / L : ℝ) : UnitAddCircle) := by
  obtain ⟨g, hg⟩ := exists_schwartz_dilate f hL
  have hleft (n : ℤ) : g (x / L + n) = f (x + L * n) := by
    rw [hg, mul_add, mul_div_cancel₀ x hL.ne']
  have hright (m : ℤ) : 𝓕 (g : ℝ → ℂ) m = (↑L⁻¹ : ℂ) * 𝓕 (f : ℝ → ℂ) ((m : ℝ) / L) :=
    (congrArg (fun h : ℝ → ℂ => 𝓕 h (m : ℝ)) (funext hg)).trans (fourier_comp_mul_pos (f : ℝ → ℂ) hL m)
  simpa only [SchwartzMap.fourier_coe, hleft, hright] using
    SchwartzMap.tsum_eq_tsum_fourier g (x / L)

theorem summable_schwartz_fourier_scaled (f : 𝓢(ℝ, ℂ)) {L : ℝ} (hL : 0 < L) :
    Summable (fun m : ℤ => (↑L⁻¹ : ℂ) * 𝓕 (f : ℝ → ℂ) ((m : ℝ) / L)) := by
  obtain ⟨g, hg⟩ := exists_schwartz_dilate f hL
  have h (m : ℤ) : (↑L⁻¹ : ℂ) * 𝓕 (f : ℝ → ℂ) ((m : ℝ) / L) = (𝓕 g) m := by
    rw [SchwartzMap.fourier_coe, show (g : ℝ → ℂ) = fun x => f (L * x) from funext hg,
      fourier_comp_mul_pos _ hL]
  simp only [h]
  have hdecay := ((𝓕 g).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite
  exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
    (by simpa only [Function.comp_def, Real.norm_eq_abs] using hdecay)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5Smooth

-/
section
open scoped ContDiff SchwartzMap
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

section
open Set
def r5DispersionTest (x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x - 1) * Real.smoothTransition (5 - 2 * x)

theorem r5DispersionTest_mem_unit (x : ℝ) : r5DispersionTest x ∈ Set.Icc 0 1 := by
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩

theorem r5DispersionTest_eq_one {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) : r5DispersionTest x = 1 := by
  rw [r5DispersionTest, Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hx.2]), one_mul]

theorem r5DispersionTest_support : Function.support r5DispersionTest ⊆ Icc (1 / 2 : ℝ) (5 / 2) := by
  intro x hx
  constructor
  · by_contra! h
    exact hx (by rw [r5DispersionTest, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * x - 1 ≤ 0), zero_mul])
  · by_contra! h
    exact hx (by rw [r5DispersionTest, Real.smoothTransition.zero_of_nonpos (by linarith : 5 - 2 * x ≤ 0), mul_zero])

theorem r5DispersionTest_contDiff : ContDiff ℝ ∞ r5DispersionTest :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))

def r5DispersionSchwartzTest : 𝓢(ℝ, ℂ) :=
  (show HasCompactSupport (fun x => (r5DispersionTest x : ℂ)) from
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun _ hx => r5DispersionTest_support (fun h => hx (by simp [h])))).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp r5DispersionTest_contDiff)

theorem r5DispersionSchwartzTest_apply (x : ℝ) :
    r5DispersionSchwartzTest x = (r5DispersionTest x : ℂ) := rfl

end

def r5Weight (M m : ℕ) := r5DispersionTest ((m:ℝ)/M)

theorem r5_weight_nonneg (M m : ℕ) : 0 ≤ r5Weight M m := (r5DispersionTest_mem_unit _).1

theorem r5_weight_one {M m : ℕ} (hm : m ∈ r4MS M) : r5Weight M m = 1 := by
  obtain ⟨hu,hv⟩ := mem_Ioc.mp (mem_filter.mp hm).1
  have hp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  exact r5DispersionTest_eq_one ⟨(one_le_div hp).mpr (by exact_mod_cast hu.le),
    (div_le_iff₀ hp).mpr (by exact_mod_cast hv)⟩

def r5MS (M : ℕ) := Ioc 0 (3*M)

theorem r5_sample_support {M : ℕ} (hM : 0 < M) (m : ℤ)
    (h : r5DispersionSchwartzTest ((m:ℝ)/M) ≠ 0) : ∃ b ∈ r5MS M, m = b := by
  have hm : r5DispersionTest ((m:ℝ)/M) ≠ 0 := fun he => h (by rw [r5DispersionSchwartzTest_apply,
    he,Complex.ofReal_zero])
  obtain ⟨hl,hu⟩ := r5DispersionTest_support hm
  have hp : (0:ℝ) < M := by positivity
  have ha : (0:ℝ) < m := by linarith [(le_div_iff₀ hp).mp hl]
  have hb : (m:ℝ) ≤ 3*M := by linarith [(div_le_iff₀ hp).mp hu]
  have h₁ : (0:ℤ) < m := by exact_mod_cast ha
  have h₂ : m ≤ 3*(M:ℤ) := by exact_mod_cast hb
  exact ⟨m.toNat,mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩

def r5SmoothBlock (H M N R q d e : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  ∑ m ∈ r5MS M, r5Weight M m * ∑ u ∈ range e, ‖r5Inner H N R A ell e u m q d‖^2

def r5Sum (H N Q D : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :=
  ∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D,
    ∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e), f q d e

def r5Smooth (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  r5Sum H N Q D (fun q d e => r5SmoothBlock H M N R q d e A ell)

theorem r5_smooth (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    r5Variance H M N Q D R A ell ≤ r5Smooth H M N Q D R A ell := by
  simp only [r5Variance,r4Outer,sum_product,sum_sigma,r5Right,r5Smooth,r5Sum,sum_filter]
  simp_rw [sum_comm (s := r4MS M) (t := r4Band Q),sum_comm (s := r4MS M) (t := r4Ds H D),
    sum_comm (s := range _) (t := r4Band Q),sum_comm (s := range _) (t := r4Ds H D)]
  rw [sum_comm (s := r4Aux H N)]
  refine sum_le_sum fun q _ => ?_
  rw [sum_comm (s := r4Aux H N)]
  refine sum_le_sum fun d _ => sum_le_sum fun e _ => ?_
  split
  · rw [sum_comm]
    have hs : r4MS M ⊆ r5MS M := fun m hm => by
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hm).1
      exact mem_Ioc.mpr ⟨by omega,by omega⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f := fun m => r5Weight M m *
      ∑ u ∈ range e, ‖r5Inner H N R A ell e u m q d‖^2)
      (fun m _ _ => mul_nonneg (r5_weight_nonneg M m) (sum_nonneg fun _ _ => sq_nonneg _)))
    exact le_of_eq (sum_congr rfl fun m hm => by rw [r5_weight_one hm,one_mul])
  · rename_i hn
    have h (r : ℕ) : ¬(q*d*r).Coprime e := fun hc => hn (Nat.coprime_mul_iff_left.mp hc).1
    simp [r5Inner,h]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5Integral

-/
section
open MeasureTheory
open scoped FourierTransform SchwartzMap
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5Integral : ℝ := ∫ x : ℝ, r5DispersionTest x

theorem r5_integral_nonneg : 0 ≤ r5Integral :=
  integral_nonneg (fun x => (r5DispersionTest_mem_unit x).1)

theorem r5_fourier_zero :
    𝓕 (r5DispersionSchwartzTest : ℝ → ℂ) 0 = (r5Integral:ℂ) := by
  rw [Real.fourier_eq]
  simp [r5DispersionSchwartzTest_apply,r5Integral,integral_complex_ofReal]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5EnergyRow

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_residue_energy {N e : ℕ} (A : ℕ → ℝ) (he : 0 < e) :
    (∑ u ∈ range e, r5RowMass N A e u ^ 2) ≤
    ((2*N/e:ℕ)+1:ℝ) * ∑ n ∈ Ioc N (2*N), |A n|^2 := by
  let V (u : ℕ) := (Ioc N (2*N)).filter fun n => n % e = u
  have hc (u : ℕ) : (V u).card ≤ 2*N/e + 1 := by
    rw [← card_range (2*N/e + 1)]
    refine card_le_card_of_injOn (fun n => n/e) ?_ ?_
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Ioc.mp (mem_filter.mp hn).1).2))
    · intro x hx y hy hxy
      have hr := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      change x/e = y/e at hxy
      calc
        x = e * (x/e) + x % e := (Nat.div_add_mod _ _).symm
        _ = e * (y/e) + y % e := by rw [hxy,hr]
        _ = y := Nat.div_add_mod _ _
  have hm : ∀ n ∈ Ioc N (2*N), n % e ∈ range e := fun n _ => mem_range.mpr (Nat.mod_lt n he)
  rw [← sum_fiberwise_of_maps_to hm,mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [r5RowMass,← sum_filter]
  have hcs := sum_mul_sq_le_sq_mul_sq (V u) (fun _ => (1:ℝ)) (fun n => |A n|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  exact_mod_cast hc u

theorem r5_aux_row_energy {P H M N : ℕ} {A B : ℕ → ℝ} (hp : R4Physical H P M N B A)
    (hH : 0 < H) (hl : 2 ≤ Real.log H) (hEN : 2*r4ZeroE H N ≤ N) :
    (∑ e ∈ r4Aux H N, ∑ u ∈ range e, r5RowMass N A e u ^ 2) ≤
      (N:ℝ)^2*(Real.log H)^530 := by
  let E := r4ZeroE H N
  have he₀ : 0 < E := r4_zero_e_pos hH N
  have hN := hp.short
  have hNH := (Nat.mul_le_mul_right N (show 2 ≤ M by have := hp.order; omega)).trans hp.upper
  have hA : (∑ n ∈ Ioc N (2*N), |A n|^2) ≤ (N:ℝ)*(Real.log H)^527 :=
    r4_L2 (j := 4) (by omega : 0 < N) hNH (Ioc_subset_Ioc_left (Nat.zero_le N)) hl
      (fun n => |A n|) (fun n _ => hp.shortWeight n) (fun _ _ => abs_nonneg _)
  have hcard : (r4Aux H N).card ≤ 2*E := by
    have hsub : r4Aux H N ⊆ Ioc 0 (2*E) := fun e he =>
      mem_Ioc.mpr ⟨r4_aux_pos he,(r4_zero_aux_mem he).2⟩
    simpa only [Nat.card_Ioc,Nat.sub_zero] using card_le_card hsub
  have hu (e : ℕ) (he : e ∈ r4Aux H N) :
      (∑ u ∈ range e, r5RowMass N A e u ^ 2) ≤
        (3*(N:ℝ)/E) * ((N:ℝ)*(Real.log H)^527) := by
    obtain ⟨hle,hge⟩ := r4_zero_aux_mem he
    refine (r5_residue_energy A (r4_aux_pos he)).trans
      (mul_le_mul ?_ hA (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    rw [le_div_iff₀ (by positivity : 0 < (E:ℝ))]
    have hh : (2*N/e + 1)*E ≤ 3*N := calc
      _ ≤ (2*N/e + 1)*e := Nat.mul_le_mul_left _ hle
      _ ≤ _ := by rw [Nat.add_mul, one_mul]; have := Nat.div_mul_le_self (2*N) e; omega
    exact_mod_cast hh
  have hl₀ := Real.log_natCast_nonneg H
  refine (sum_le_sum hu).trans ?_
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ (2*(E:ℝ))*((3*(N:ℝ)/E) * ((N:ℝ)*(Real.log H)^527)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (N:ℝ)^2 * ((Real.log H)^527 * 6) := by field_simp; ring
    _ ≤ _ := by
      rw [show 530 = 527+3 from rfl,pow_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((show (6:ℝ) ≤ 2^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hl 3))
        (by positivity)) (sq_nonneg _)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5EnergyMod

-/
section
open Finset Filter MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_mod_fiber_card (T : Finset (ℕ × ℕ)) {b : ℕ} (hb : 0 < b) :
    (T.filter (fun p => p.1*p.2 = b)).card ≤ b.divisors.card := by
  refine card_le_card_of_injOn (fun p => p.1) ?_ ?_
  · intro p hp
    have h : p.1 * p.2 = b := (mem_filter.mp hp).2
    exact Nat.mem_divisors.mpr ⟨h ▸ dvd_mul_right _ _,hb.ne'⟩
  · rintro ⟨q,d⟩ hd ⟨q',d'⟩ hd' h
    change q = q' at h
    subst q'
    have h₁ : q*d = b := (mem_filter.mp hd).2
    have h₂ : q*d' = b := (mem_filter.mp hd').2
    have h₀ : 0 < q := Nat.pos_of_ne_zero (fun hz => hb.ne' (by simpa [hz] using h₁.symm))
    have hd₁ := Nat.eq_of_mul_eq_mul_left h₀ (h₁.trans h₂.symm)
    subst d'
    rfl

theorem r5_mod_sq {Y q d : ℕ} (J : ℕ) (hy : 0 < Y) (hqd : Y ≤ q*d) :
    ((d.divisors.card:ℝ)^J / ((q*d).totient:ℝ))^2 ≤
      ((q*d).divisors.card:ℝ)^(2*(J+1)) / (Y:ℝ)^2 := by
  have hpos := hy.trans_le hqd
  have hd : (d.divisors.card:ℝ) ≤ ((q*d).divisors.card:ℝ) :=
    by exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hpos.ne' (dvd_mul_left _ _))
  have hφ : ((q*d).totient:ℝ)⁻¹ ≤ ((q*d).divisors.card:ℝ) / (Y:ℝ) :=
    (reciprocal_totient_le_divisor_card_div hpos).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hqd))
  rw [div_eq_mul_inv]
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul
    (pow_le_pow_left₀ (by positivity) hd J) hφ (by positivity) (by positivity)) 2).trans_eq ?_
  rw [Nat.mul_comm 2 (J+1),pow_mul,pow_succ _ J,← div_pow,mul_div_assoc]

theorem r5_mod_sumsq {Y : ℕ} (J : ℕ) (hy : 0 < Y) (T : Finset (ℕ × ℕ))
    (hT : ∀ p ∈ T, Y ≤ p.1*p.2 ∧ p.1*p.2 ≤ 4*Y) :
    (∑ p ∈ T, ((p.2.divisors.card:ℝ)^J / ((p.1*p.2).totient:ℝ))^2) ≤
      (∑ b ∈ Ioc 0 (4*Y), (b.divisors.card:ℝ)^(2*(J+1)+1)) / (Y:ℝ)^2 := by
  have hm : ∀ p ∈ T, p.1*p.2 ∈ Ioc 0 (4*Y) := fun p hp =>
    mem_Ioc.mpr ⟨hy.trans_le (hT p hp).1,(hT p hp).2⟩
  rw [← sum_fiberwise_of_maps_to hm,sum_div]
  refine sum_le_sum fun b hb => ?_
  let V := T.filter (fun p => p.1*p.2 = b)
  have h (p : ℕ × ℕ) (hp : p ∈ V) :
      ((p.2.divisors.card:ℝ)^J / ((p.1*p.2).totient:ℝ))^2 ≤
        (b.divisors.card:ℝ)^(2*(J+1)) / (Y:ℝ)^2 := by
    exact (r5_mod_sq J hy (hT p (mem_filter.mp hp).1).1).trans_eq
      (by rw [(mem_filter.mp hp).2])
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : (V.card:ℝ) ≤ (b.divisors.card:ℝ) :=
    by exact_mod_cast r5_mod_fiber_card T (mem_Ioc.mp hb).1
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by rw [pow_succ]; ring)

theorem r5_mod_energy {H Q D : ℕ} (J : ℕ) (hq : 0 < Q) (hd : 0 < D)
    (hH : 4*(Q*D) ≤ H) (hl : 2 ≤ Real.log H) :
    (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D,
      ((d.divisors.card:ℝ)^J / ((q*d).totient:ℝ))^2) ≤
    (Real.log H)^(2+2*(2^(2*(J+1)+1)-1))/((Q:ℝ)*D) := by
  let T := r4Band Q ×ˢ r4Ds H D
  let Y := Q*D
  have hy : 0 < Y := Nat.mul_pos hq hd
  have hT : ∀ p ∈ T, Y ≤ p.1*p.2 ∧ p.1*p.2 ≤ 4*Y := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp ha).1
    obtain ⟨h₃,h₄⟩ := mem_Ico.mp (mem_filter.mp (mem_filter.mp hb).1).1
    exact ⟨Nat.mul_le_mul h₁ h₃,(Nat.mul_le_mul h₂.le h₄.le).trans_eq (by unfold Y; ring)⟩
  let K := 2*(J+1)+1
  have hx : 1 ≤ ((4*Y:ℕ):ℝ) := by exact_mod_cast (show 0 < 4*Y by positivity)
  have h := sum_fouvryTau_pow_le_real (k := 2) (by decide) K hx
  simp only [fouvryTau_two,Nat.floor_natCast] at h
  have hl₀ := Real.log_nonneg hx
  have hlg := Real.log_le_log (zero_lt_one.trans_le hx)
    (show ((4*Y:ℕ):ℝ) ≤ H by exact_mod_cast hH)
  have hl₂ : 1 + Real.log ((4*Y:ℕ):ℝ) ≤ (Real.log H)^2 := by nlinarith
  have h4 : (4:ℝ) ≤ Real.log H ^ 2 := by nlinarith
  rw [← sum_product']
  refine (r5_mod_sumsq J hy T hT).trans
    (div_le_div_of_nonneg_right h (sq_nonneg _) |>.trans ?_)
  rw [Nat.cast_mul,Nat.cast_ofNat,show (Q:ℝ)*D = (Y:ℝ) by unfold Y; norm_cast]
  rw [Nat.cast_mul,Nat.cast_ofNat] at hl₂ hl₀
  calc
    _ ≤ ((Real.log H)^2*Y * ((Real.log H)^2)^(2^K-1)) / (Y:ℝ)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _))
        (pow_le_pow_left₀ (by positivity) hl₂ _) (by positivity) (by positivity)) (sq_nonneg _)
    _ = _ := by rw [pow_add (Real.log H),pow_mul (Real.log H)]; field_simp; rfl

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5Energy

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_outer_factor (H M N Q D : ℕ) (F G : ℕ → ℕ → ℝ) :
    (∑ w ∈ r4Outer H M N Q D, (F w.2.2.1 w.2.2.2 * G w.1.1 w.1.2)^2) =
      ((r4MS M).card:ℝ) * (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D, F q d ^ 2) *
        (∑ e ∈ r4Aux H N, ∑ u ∈ range e, G e u ^ 2) := by
  rw [r4Outer,sum_product,sum_sigma]
  simp only [sum_product,mul_pow,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum,mul_assoc]

theorem r5_energy_ranges :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ),
      R4Physical H P M N B A → R4Scale H (r4X H N) Q D R →
      2*r4ZeroE H N ≤ N ∧ 4*(Q*D) ≤ H := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [r4_zero_scales,eventually_gt_atTop 0,
    ht.eventually ((tendsto_rpow_atTop (show 0 < (1/1000000:ℝ) by norm_num)).eventually_ge_atTop 4)]
    with H hs hH hu P M N Q D R B A hp h
  change 4 ≤ (H:ℝ)^(1/1000000:ℝ) at hu
  have hn := hp.short
  have h₀ := (hs N Q D R (by omega) hp.exponent h).1
  have h₁ : Q*D*r4ZeroE H N*4 ≤ N :=
    by exact_mod_cast (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans h₀
  have h₂ := Nat.le_mul_of_pos_left (r4ZeroE H N) (Nat.mul_pos h.qpos h.dpos)
  have h₃ := Nat.le_mul_of_pos_right (Q*D) (r4_zero_e_pos hH N)
  have h₄ := (Nat.le_mul_of_pos_left N (by have := hp.order; omega : 0 < M)).trans hp.upper
  constructor <;> omega

theorem r5_outer_energy :
    ∀ᶠ H : ℕ in atTop, ∀ (J P M N Q D R : ℕ) (B A : ℕ → ℝ),
      R4Physical H P M N B A → R4Scale H (r4X H N) Q D R →
      (∑ w ∈ r4Outer H M N Q D,
        ((w.2.2.2.divisors.card:ℝ)^J / ((w.2.2.1*w.2.2.2).totient:ℝ) *
          r5RowMass N A w.1.1 w.1.2)^2) ≤
        (M:ℝ)*N^2/((Q:ℝ)*D)*(Real.log H)^r5EnergyPow J := by
  filter_upwards [r5_energy_ranges,eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2]
    with H hh hH hl J P M N Q D R B A hp hs
  have hl' : 2 ≤ Real.log H := hl
  have hl₀ := Real.log_natCast_nonneg H
  obtain ⟨he,hqd⟩ := hh P M N Q D R B A hp hs
  have hm : ((r4MS M).card:ℝ) ≤ (M:ℝ) := by
    have hc : (r4MS M).card ≤ M := (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    exact_mod_cast hc
  rw [r5_outer_factor H M N Q D (fun q d => (d.divisors.card:ℝ)^J / ((q*d).totient:ℝ))
    (r5RowMass N A)]
  refine (mul_le_mul (mul_le_mul hm (r5_mod_energy J hs.qpos hs.dpos hqd hl')
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      (r5_aux_row_energy hp hH hl' he) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)).trans_eq ?_
  have hpow : r5EnergyPow J = (2+2*(2^(2*(J+1)+1)-1))+530 := by unfold r5EnergyPow; omega
  rw [hpow,pow_add (Real.log H) _ 530]
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5Closure

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_replacement (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → R4Scale H (r4X H N) Q D R → R4Lambda J D R H ell →
      r5VarianceError H M N Q D R A ell ≤ r4V0 H M N Q D a := by
  filter_upwards [r5_control J (a+r5EnergyPow J),r5_outer_energy] with
    H hh hu P M N Q D R B A ell hp hs he
  have hl := Real.log_natCast_nonneg H
  refine (hh _ _ _ _ _ _ _ _ _ hp hs he).trans ?_
  refine (mul_le_mul_of_nonneg_right (hu J _ _ _ _ _ _ _ _ hp hs) (by positivity)).trans ?_
  have h₀ : 1 < H := calc
    1 < M*N := by have := hp.short; have := hp.order; nlinarith
    _ ≤ H := hp.upper
  have hL := Real.log_pos (by exact_mod_cast h₀ : (1:ℝ) < H)
  have hq := hs.qpos
  have hd := hs.dpos
  rw [r4V0,pow_add]
  exact le_of_eq (by field_simp)

def r5Remainder (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  r5Smooth H M N Q D R A ell -
    r5Integral * M * r4ZeroMain H N Q D R ell (fun n => (A n:ℂ))

def R5Bound (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℕ → ℂ) → ℝ) : Prop :=
  ∀ J P a : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
    ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A →
    ∀ Q D R : ℕ, R4Scale H (r4X H N) Q D R →
    ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell →
    f H M N Q D R A ell ≤ r4V0 H M N Q D a

theorem r5_pay {H : ℕ} (M N Q D a : ℕ) {c : ℝ} (hc : c ≤ Real.log H)
    (hl : 0 < Real.log H) : c * r4V0 H M N Q D (a+1) ≤ r4V0 H M N Q D a := by
  have ht : 0 ≤ r4V0 H M N Q D (a+1) := by unfold r4V0; positivity
  refine (mul_le_mul_of_nonneg_right hc ht).trans_eq ?_
  simp only [r4V0,pow_succ,div_eq_mul_inv,mul_inv]
  field_simp

theorem r5_residual_of_smooth (h : R5Bound r5Remainder) : R4Residual := by
  intro J P a
  have hI := r5_integral_nonneg
  refine ⟨2*r5Integral,by positivity,?_⟩
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [h J P (a+1),ht.eventually (r5_replacement J (a+1)),
    hlog.eventually_ge_atTop 4] with k hb he hl
  dsimp only [R4ResidualAt]
  intro M N B A hp Q D R hs ell hℓ
  have hu := hb M N B A hp Q D R hs ell hℓ
  unfold r5Remainder at hu
  have hm := r5_smooth (2^k) M N Q D R A ell
  have hv := he _ _ _ _ _ _ _ _ _ hp hs hℓ
  have hz := mul_le_mul_of_nonneg_left (r4_zero_main_le (2^k) N Q D R ell (fun n => (A n:ℂ)))
    (show 0 ≤ r5Integral * M by positivity)
  have hl' : 4 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  have ht' := r5_pay M N Q D a hl' (by linarith)
  refine (r5_split _ _ _ _ _ _ _ _).trans ?_
  linarith only [hu,hm,hv,hz,ht']

theorem frozen_of_smoothed_remainder (h : R5Bound r5Remainder) : Frozen :=
  frozen_of_residual (r5_residual_of_smooth h)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4ShortZeroClass

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r4Classes (s : ℕ) [NeZero s] (I : Finset ℕ) (a : ℕ → ℂ) : ℝ :=
  ∑ u : (ZMod s)ˣ, ‖ablUnitClassMass I a u‖^2

private theorem r4_class_total {s : ℕ} [NeZero s] (I : Finset ℕ) (a : ℕ → ℂ) :
    (∑ u : (ZMod s)ˣ, ablUnitClassMass I a u) = ∑ n ∈ I.filter (fun n => n.Coprime s), a n := by
  have h := abl_sum_unitClassMass (s := s) I a (1 : DirichletCharacter ℂ s)
  simp only [MulChar.one_apply (Units.isUnit _),mul_one] at h
  rw [h,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n.Coprime s
  · rw [ite_eq_left hn,MulChar.one_apply ((ZMod.isUnit_iff_coprime n s).mpr hn),mul_one]
  · rw [ite_eq_right hn,MulChar.map_nonunit _
      (fun h => hn ((ZMod.isUnit_iff_coprime n s).mp h)),mul_zero]

theorem r4_class_unfold {s : ℕ} [NeZero s] (I : Finset ℕ) (a : ℕ → ℂ) :
    hbClassVar s I a = r4Classes s I a -
      ‖∑ n ∈ I.filter (fun n => n.Coprime s), a n‖^2/(s.totient:ℝ) := by
  apply Complex.ofReal_injective
  have hs : 0 < s := NeZero.pos _
  rw [r4_self_covariance hs,ablModulusCovariance,dite_eq_left hs, ablClassCovariance,
    r4_class_total]
  simp only [r4Classes,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_sum,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem r4_zero_pair_classes {m e : ℕ} [NeZero m] [NeZero e] (hc : m.Coprime e)
    (I : Finset ℕ) (a : ℕ → ℂ) :
    r4ZeroPair m e I a =
      ((r4Classes (m*e) I a - r4Classes e (I.filter (fun n => n.Coprime m)) a /
        (m.totient:ℝ):ℝ):ℂ) := by
  have hi : (I.filter (fun n => n.Coprime m)).filter (fun n => n.Coprime e) =
      I.filter (fun n => n.Coprime (m*e)) := by
    ext n
    simp only [mem_filter,Nat.coprime_mul_iff_right,and_assoc]
  rw [r4_zero_pair_diff (NeZero.pos _) (NeZero.pos _) hc,r4_class_unfold,r4_class_unfold,hi,
    Nat.totient_mul hc,Nat.cast_mul,← Complex.ofReal_natCast,← Complex.ofReal_div,
    ← Complex.ofReal_sub]
  congr 1
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem r4_zero_u_coprime (H R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) (q d e : ℕ)
    {n : ℕ} (hn : ¬ n.Coprime (q*d)) : r4ZeroU H R ell a q d e n = 0 := by
  have h (r : ℕ) : ¬ n.Coprime (r*(q*d)) := fun h =>
    hn (Nat.coprime_mul_iff_right.mp h).2
  simp [r4ZeroU,hbMasked,h]

theorem r4_zero_pair_u_classes {q d e : ℕ} [NeZero q] [NeZero d] [NeZero e]
    (hc : (q*d).Coprime e) (H R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) (I : Finset ℕ) :
    let U := r4ZeroU H R ell a q d e
    r4ZeroPair (q*d) e I U =
      ((r4Classes (q*d*e) I U - r4Classes e I U / ((q*d).totient:ℝ):ℝ):ℂ) := by
  let U := r4ZeroU H R ell a q d e
  have h : r4Classes e (I.filter (fun n => n.Coprime (q*d))) U = r4Classes e I U := by
    refine sum_congr rfl fun u _ => ?_
    have he : ablUnitClassMass (I.filter (fun n => n.Coprime (q*d))) U u =
        ablUnitClassMass I U u := by
      refine sum_subset (filter_subset _ _) fun n hn hn' => ?_
      have hz : U n = 0 := r4_zero_u_coprime _ _ _ _ _ _ _
        (fun hp => hn' (mem_filter.mpr ⟨hn,hp⟩))
      simp [hz]
    rw [he]
  dsimp only
  rw [r4_zero_pair_classes hc,h]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4ShortZeroRaw

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r4ZeroCoords (H N R q d e : ℕ) :=
  ((Ioc N (2*N)) ×ˢ r4Rs H R).filter (fun p =>
    p.1.Coprime e ∧ (q*d*p.2).Coprime e ∧ p.1.Coprime (q*d*p.2))

def r4ZeroTerm (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) (d : ℕ) (p : ℕ × ℕ) : ℂ :=
  a p.1 * ell d p.2 / (p.2:ℂ)

theorem r4_zero_expand_linear (H N R q d e : ℕ) (hc : (q*d).Coprime e)
    (ell : ℕ → ℕ → ℂ) (a W : ℕ → ℂ) :
    (∑ n ∈ (Ioc N (2*N)).filter (fun n => n.Coprime (q*d*e)),
      r4ZeroU H R ell a q d e n * W n) =
    ∑ p ∈ r4ZeroCoords H N R q d e, r4ZeroTerm ell a d p * W p.1 := by
  unfold r4ZeroCoords
  rw [sum_filter,sum_filter,sum_product]
  refine sum_congr rfl fun n _ => ?_
  have h (r : ℕ) : n.Coprime e ∧ (q*d*r).Coprime e ∧ n.Coprime (q*d*r) ↔
      n.Coprime (q*d*e) ∧ r.Coprime e ∧ n.Coprime (r*(q*d)) := by
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right] at hc ⊢
    tauto
  by_cases hn : n.Coprime (q*d*e)
  · rw [ite_eq_left hn,r4ZeroU,sum_mul,sum_filter]
    refine sum_congr rfl fun r _ => ?_
    simp only [h,hbMasked,r4ZeroTerm]
    split_ifs <;> first | tauto | ring
  · rw [ite_eq_right hn]
    symm
    exact sum_eq_zero fun r _ => ite_eq_right (fun ht => hn ((h r).mp ht).1)

theorem r4_zero_expand_star (H N R q d e : ℕ) (hc : (q*d).Coprime e)
    (ell : ℕ → ℕ → ℂ) (a W : ℕ → ℂ) :
    (∑ n ∈ (Ioc N (2*N)).filter (fun n => n.Coprime (q*d*e)),
      star (r4ZeroU H R ell a q d e n) * W n) =
    ∑ p ∈ r4ZeroCoords H N R q d e, star (r4ZeroTerm ell a d p) * W p.1 := by
  have hh := congrArg star (r4_zero_expand_linear H N R q d e hc ell a (fun n => star (W n)))
  simpa only [star_sum,star_mul,star_star,mul_comm] using hh

theorem r4_zero_expand_pair (H N R q d e : ℕ) (hc : (q*d).Coprime e)
    (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) :
    r4ZeroPair (q*d) e (Ioc N (2*N)) (r4ZeroU H R ell a q d e) =
    ∑ x ∈ r4ZeroCoords H N R q d e, ∑ y ∈ r4ZeroCoords H N R q d e,
      r4ZeroTerm ell a d x * star (r4ZeroTerm ell a d y) * r4ZeroKernel (q*d) e x.1 y.1 := by
  let I := (Ioc N (2*N)).filter (fun n => n.Coprime (q*d*e))
  let U := r4ZeroU H R ell a q d e
  let K := r4ZeroKernel (q*d) e
  have h : r4ZeroPair (q*d) e (Ioc N (2*N)) U =
      ∑ x ∈ r4ZeroCoords H N R q d e, r4ZeroTerm ell a d x * ∑ n ∈ I, star (U n) * K x.1 n := by
    rw [← r4_zero_expand_linear H N R q d e hc ell a (fun m => ∑ n ∈ I, star (U n)*K m n)]
    simp only [r4ZeroPair,U,K,I,mul_sum,mul_assoc]
  rw [show r4ZeroU H R ell a q d e = U from rfl,h]
  refine sum_congr rfl fun x _ => ?_
  rw [r4_zero_expand_star H N R q d e hc ell a (K x.1),mul_sum]
  simp only [K,mul_assoc]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5Coords

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5Pairs (H N R q d e : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (F : ℕ × ℕ → ℕ × ℕ → ℂ) : ℂ :=
  ∑ x ∈ r4ZeroCoords H N R q d e, ∑ y ∈ r4ZeroCoords H N R q d e,
    if x.1 % e=y.1 % e then r4ZeroTerm ell (fun n => (A n:ℂ)) d x *
      star (r4ZeroTerm ell (fun n => (A n:ℂ)) d y) * F x y else 0

def r5PPerr (M l : ℕ) : ℝ :=
  ((∑ m ∈ r5MS M, if m.Coprime l then r5Weight M m else 0) -
    (M:ℝ)*r5Integral*l.totient/l)/(l.totient:ℝ)^2

def r5PPcost (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  r5Sum H N Q D (fun q d e =>
    (r5Pairs H N R q d e A ell (fun _ _ => (r5PPerr M (q*d):ℂ))).re)

def r5S (H l m : ℕ) (x : ℕ × ℕ) : ℂ :=
  if m*x.1 % (l*x.2) = H % (l*x.2) then (x.2:ℂ) else 0

def r5P (l m : ℕ) : ℂ := if m.Coprime l then (l.totient:ℂ)⁻¹ else 0

theorem r5_S_eq (H e q d m : ℕ) (he : 0 < e) (x : ℕ × ℕ) :
    r5S H (q*d) m x = (x.2:ℂ) * hbDispSharp H ⟨e,q,d,m,he⟩ x.1 x.2 := by
  simp only [r5S,hbDispSharp,mul_ite,mul_one,mul_zero]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5Exact

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_single {H l m n r : ℕ} (hr : 0 < r) (hH : H.Coprime (l*r)) (a v : ℂ) :
    a * v * r5Kernel H l m n r =
      if n.Coprime (l*r) then a*v/(r:ℂ)*(r5S H l m (n,r) - r5P l m) else 0 := by
  by_cases hn : n.Coprime (l*r)
  · have hr₀ : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [ite_eq_left hn]
    simp only [r5Kernel,r5S,r5P]
    split_ifs <;> first | tauto | (field_simp <;> ring)
  · have h : ¬m*n % (l*r) = H % (l*r) := by
      intro he
      have hc : (m*n).Coprime (l*r) := (show m*n ≡ H [MOD l*r] from he).gcd_eq.trans hH.gcd_eq_one
      exact hn (Nat.coprime_mul_iff_left.mp hc).2
    simp [r5Kernel,h,hn]

theorem r5_inner_coords (k N R q d m e u : ℕ) (hq : Odd q) (hd : Odd d)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    r5Inner (2^k) N R A ell e u m q d =
      ∑ x ∈ r4ZeroCoords (2^k) N R q d e,
        if x.1 % e=u then r4ZeroTerm ell (fun n => (A n:ℂ)) d x *
          (r5S (2^k) (q*d) m x - r5P (q*d) m) else 0 := by
  unfold r5Inner r4ZeroCoords
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun n _ => sum_congr rfl fun r hr => ?_
  have ho : Odd r := (mem_filter.mp (mem_filter.mp hr).1).2.1
  have hh : Nat.Coprime (2^k) (q*d*r) := ((hq.mul hd).mul ho).coprime_two_left.pow_left k
  simp only [r5_single (r4_zero_r_range hr).1 hh,r4ZeroTerm]
  split_ifs <;> first | rfl | tauto

theorem r5_range_square {ι : Type*} (S : Finset ι) (e : ℕ) (he : 0 < e)
    (n : ι → ℕ) (f : ι → ℂ) :
    ((∑ u ∈ range e, ‖∑ x ∈ S, if n x % e = u then f x else 0‖^2 : ℝ):ℂ) =
    ∑ x ∈ S, ∑ y ∈ S, if n x % e = n y % e then f x * star (f y) else 0 := by
  simp only [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    map_sum,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [apply_ite (starRingEnd ℂ),dyadicClosureGlobalMapZero,Complex.star_def]
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_range,Nat.mod_lt _ he,ite_true]
  split <;> simp_all

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5Gram

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5Gram (H M l : ℕ) (x y : ℕ × ℕ) : ℂ :=
  ∑ m ∈ r5MS M, (r5Weight M m:ℂ) *
    ((r5S H l m x - r5P l m) * star (r5S H l m y - r5P l m))

def r5Mean (M l : ℕ) (x y : ℕ × ℕ) : ℂ :=
  ((r5Integral:ℂ)*M/(l:ℂ)) *
    ((if x.1 % l=y.1 % l then (1:ℂ) else 0) - (l.totient:ℂ)⁻¹)

theorem r5_gram (k M N R q d e : ℕ) (hq : Odd q) (hd : Odd d) (he : 0 < e)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    (r5SmoothBlock (2^k) M N R q d e A ell:ℂ) =
    r5Pairs (2^k) N R q d e A ell (r5Gram (2^k) M (q*d)) := by
  unfold r5SmoothBlock
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,r5_inner_coords k N R q d _ e _ hq hd]
  unfold r5Pairs r5Gram
  simp_rw [r5_range_square (r4ZeroCoords (2^k) N R q d e) e he (fun x => x.1)]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : x.1 % e=y.1 % e
  · simp only [h,ite_true,star_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  · simp [h]

theorem r5_mean (H M N R q d e : ℕ) (hc : (q*d).Coprime e)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    (r5Integral:ℂ) * M *
      (r4ZeroPair (q*d) e (Ioc N (2*N)) (r4ZeroU H R ell (fun n => (A n:ℂ)) q d e) /
        ((q:ℂ)*d)) =
      r5Pairs H N R q d e A ell (r5Mean M (q*d)) := by
  rw [r4_zero_expand_pair H N R q d e hc]
  simp only [r5Pairs,r5Mean,r4ZeroKernel,sum_div,mul_sum,Nat.cast_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

theorem r5_pairs_sub (H N R q d e : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (F G : ℕ × ℕ → ℕ × ℕ → ℂ) :
    r5Pairs H N R q d e A ell F - r5Pairs H N R q d e A ell G =
    r5Pairs H N R q d e A ell (fun x y => F x y - G x y) := by
  unfold r5Pairs
  simp only [← sum_sub_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split <;> ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5Pieces

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5JJ (H M l : ℕ) (x y : ℕ × ℕ) : ℂ :=
  (∑ m ∈ r5MS M, (r5Weight M m:ℂ) * (r5S H l m x * star (r5S H l m y))) -
    (if x.1 % l=y.1 % l then (r5Integral:ℂ)*M/(l:ℂ) else 0)

def r5IsGood (x y : ℕ × ℕ) : Prop := x.1.Coprime y.1 ∧ x.2.Coprime y.2

instance (x y : ℕ × ℕ) : Decidable (r5IsGood x y) := by unfold r5IsGood; infer_instance

def r5GoodJJ (H M l : ℕ) (x y : ℕ × ℕ) : ℂ := if r5IsGood x y then r5JJ H M l x y else 0

def r5BadJJ (H M l : ℕ) (x y : ℕ × ℕ) : ℂ := if r5IsGood x y then 0 else r5JJ H M l x y

def r5Mixed (H M l : ℕ) (x : ℕ × ℕ) : ℂ :=
  (r5Integral:ℂ)*M/(l:ℂ)*(l.totient:ℂ)⁻¹ -
    ∑ m ∈ r5MS M, (r5Weight M m:ℂ) * (r5S H l m x * star (r5P l m))

def r5GoodCost (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  r5Sum H N Q D (fun q d e => (r5Pairs H N R q d e A ell (r5GoodJJ H M (q*d))).re)

def r5BadCost (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  r5Sum H N Q D (fun q d e => (r5Pairs H N R q d e A ell (r5BadJJ H M (q*d))).re)

def r5MixedCost (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  r5Sum H N Q D (fun q d e => (r5Pairs H N R q d e A ell (fun x _ => r5Mixed H M (q*d) x)).re)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispShift

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open MeasureTheory Set
open scoped FourierTransform

theorem abl_moving_fourier_shift (ψ : ℝ → ℂ) {q : ℝ} (hq : 0 < q) (ω A : ℝ) :
    ((q⁻¹ : ℝ) : ℂ) * (𝓕 ψ) (ω / q) * crossCuspExp (ω * A / q) =
      ∫ t : ℝ, ψ (q * t + A) * crossCuspExp (-ω * t) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  let G (x : ℝ) := Complex.exp ((↑(-2 * Real.pi * x * (ω / q)) : ℂ) * Complex.I) * ψ x
  have hInt : (∫ t : ℝ, G (q * t + A)) = ((q⁻¹ : ℝ) : ℂ) * ∫ x : ℝ, G x := by
    calc
      _ = |q⁻¹| • ∫ x : ℝ, G (x + A) := Measure.integral_comp_mul_left (fun x ↦ G (x + A)) q
      _ = _ := by rw [abs_of_pos (inv_pos.mpr hq), integral_add_right_eq_self, Complex.real_smul]
  change ((q⁻¹ : ℝ) : ℂ) * (∫ x : ℝ, G x) * crossCuspExp (ω * A / q) = _
  rw [← hInt, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [G, crossCuspExp]
  rw [mul_comm (Complex.exp _) (ψ _), mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp [hq.ne']; ring

theorem abl_moving_fourier_support (ψ : ℝ → ℂ)
    (hψ : ∀ x ∉ Icc (1 / 2 : ℝ) (5 / 2), ψ x = 0)
    {Q q P A t : ℝ} (hQ : 0 < Q) (hq : Q / 2 ≤ q) (hA : |A| ≤ P)
    (ht : t ∉ Icc (-((5 + 2 * P) / Q)) ((5 + 2 * P) / Q)) : ψ (q * t + A) = 0 := by
  apply hψ
  intro h
  have hq₀ : 0 < q := (half_pos hQ).trans_le hq
  have h₁ : |q * t + A| ≤ 5 / 2 := abs_le.mpr ⟨by linarith [h.1], h.2⟩
  have h₂ : q * |t| ≤ 5 / 2 + P := by
    calc
      _ = |(q * t + A) - A| := by rw [add_sub_cancel_right, abs_mul, abs_of_pos hq₀]
      _ ≤ |q * t + A| + |A| := abs_sub _ _
      _ ≤ _ := add_le_add h₁ hA
  have h₃ := (mul_le_mul_of_nonneg_right hq (abs_nonneg t)).trans h₂
  exact ht (abs_le.mp ((le_div_iff₀ hQ).2 (by linarith only [h₃])))

 

 
theorem abl_moving_reciprocity_integral (ψ : ℝ → ℂ)
    (hψ : ∀ x ∉ Icc (1 / 2 : ℝ) (5 / 2), ψ x = 0)
    {Q q M n d r₁ r₂ a h P : ℝ} (hQ : 0 < Q) (hq : Q / 2 ≤ q)
    (hM : 0 < M) (hn : 0 < n) (hd : 0 < d) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hA : |a / (M * n)| ≤ P) :
    ((q⁻¹ : ℝ) : ℂ) * (𝓕 ψ) (h * M / (q * d * r₁ * r₂)) *
        crossCuspExp (a * h / (q * d * r₁ * r₂ * n)) =
      ∫ t in Icc (-((5 + 2 * P) / Q)) ((5 + 2 * P) / Q),
        ψ (q * t + a / (M * n)) * crossCuspExp (-(h * M / (d * r₁ * r₂)) * t) := by
  have hq₀ : 0 < q := (half_pos hQ).trans_le hq
  let ω := h * M / (d * r₁ * r₂)
  let A := a / (M * n)
  have hω : h * M / (q * d * r₁ * r₂) = ω / q := by
    dsimp only [ω]
    field_simp [hq₀.ne', hd.ne', hr₁.ne', hr₂.ne']
  have hPhase : a * h / (q * d * r₁ * r₂ * n) = ω * A / q := by
    dsimp only [ω, A]
    field_simp [hq₀.ne', hM.ne', hn.ne', hd.ne', hr₁.ne', hr₂.ne']
  rw [hω, hPhase, abl_moving_fourier_shift ψ hq₀, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Icc (-((5 + 2 * P) / Q)) ((5 + 2 * P) / Q)
  · rw [indicator_of_mem ht]
  · rw [indicator_of_notMem ht]
    have hz : ψ (q * t + A) = 0 := abl_moving_fourier_support ψ hψ hQ hq hA ht
    change ψ (q * t + A) * crossCuspExp (-ω * t) = 0
    rw [hz, zero_mul]

end Goldbach.Dyadic2k.HighModulus
end

