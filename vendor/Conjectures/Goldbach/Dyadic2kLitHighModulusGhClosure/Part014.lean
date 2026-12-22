import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part013


/- Source module HBWideZero

-/
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Goldbach.Dyadic2k.HighModulus.WideZero
noncomputable section

def cuspPhase (m : ℤ) (x : ℝ) : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (x : ℂ))

theorem cuspPhase_int_div_eq_stdAddChar (q : ℕ) [NeZero q] (m a : ℤ) :
    cuspPhase m ((a : ℝ) / (q : ℝ)) = ZMod.stdAddChar ((m : ZMod q) * (a : ZMod q)) := by
  rw [← Int.cast_mul, ZMod.stdAddChar_coe]
  unfold cuspPhase
  congr 1
  push_cast
  ring

theorem cuspPhase_rep_eq_stdAddChar {q : ℕ} [NeZero q] (m : ℤ) (u : ZMod q) :
    cuspPhase m ((u.val : ℝ) / (q : ℝ)) = ZMod.stdAddChar ((m : ZMod q) * u) := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
    cuspPhase_int_div_eq_stdAddChar q m (u.val : ℤ)

private theorem ramanujan_sum_range (q : ℕ) [NeZero q] (n : ℤ) :
    kloostermanSum q (n : ZMod q) 0 =
      ∑ x ∈ (range q).filter (fun x => x.Coprime q),
        cuspPhase n ((x : ℝ) / q) := by
  classical
  unfold kloostermanSum
  simp only [zero_mul, add_zero]
  refine sum_bij (fun u _ => (u : ZMod q).val) ?_ ?_ ?_ ?_
  · intro u _
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ?_⟩
    exact (ZMod.isUnit_iff_coprime _ q).mp (by simp)
  · intro u _ v _ huv
    apply Units.ext
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun a : ℕ => (a : ZMod q)) huv
  · intro x hx
    obtain ⟨hx, hcop⟩ := mem_filter.mp hx
    refine ⟨ZMod.unitOfCoprime x hcop, mem_univ _, ?_⟩
    simpa using ZMod.val_natCast_of_lt (mem_range.mp hx)
  · intro u _
    exact (cuspPhase_rep_eq_stdAddChar n (u : ZMod q)).symm

  
theorem sum_moebius_gcd_eq_coprime (x q : ℕ) (hq : q ≠ 0) :
    (∑ d ∈ q.divisors, if d ∣ x then (μ d : ℂ) else 0) =
      if x.Coprime q then 1 else 0 := by
  have hg : (x.gcd q) ≠ 0 := (Nat.gcd_pos_of_pos_right x (Nat.pos_of_ne_zero hq)).ne'
  rw [← sum_filter]
  have hd : q.divisors.filter (fun d => d ∣ x) = (x.gcd q).divisors := by
    ext d
    simp [Nat.mem_divisors, hq, hg, Nat.dvd_gcd_iff, and_comm]
  rw [hd]
  have h := congrArg (fun f : ArithmeticFunction ℤ => f (x.gcd q))
    ArithmeticFunction.moebius_mul_coe_zeta
  change ((μ * ArithmeticFunction.zeta : ArithmeticFunction ℤ) (x.gcd q)) =
    (1 : ArithmeticFunction ℤ) (x.gcd q) at h
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact_mod_cast h

private theorem sum_cuspPhase_multiples (q : ℕ) [NeZero q] {d : ℕ}
    (hd : d ∣ q) (n : ℤ) :
    (∑ x ∈ (range q).filter (fun x => d ∣ x), cuspPhase n ((x : ℝ) / q)) =
      if ((q / d : ℕ) : ℤ) ∣ n then (q / d : ℕ) else 0 := by
  have hq : q ≠ 0 := NeZero.ne q
  have hq' : 0 < q := Nat.pos_of_ne_zero hq
  have hde : (q / d) * d = q := Nat.div_mul_cancel hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hq'
  have he0 : 0 < q / d := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at hde
    exact hq hde.symm
  let : NeZero (q / d) := ⟨he0.ne'⟩
  have hreindex :
      (∑ x ∈ (range q).filter (fun x => d ∣ x), cuspPhase n ((x : ℝ) / q)) =
        ∑ k ∈ range (q / d), cuspPhase n ((k : ℝ) / (q / d : ℕ)) := by
    symm
    refine sum_bij (fun k _ => k * d) ?_ ?_ ?_ ?_
    · intro k hk
      exact mem_filter.mpr ⟨mem_range.mpr
        (hde ▸ Nat.mul_lt_mul_of_pos_right (mem_range.mp hk) hd0), dvd_mul_left _ _⟩
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_right hd0 hij
    · intro x hx
      obtain ⟨hx, hxD⟩ := mem_filter.mp hx
      refine ⟨x / d, mem_range.mpr ?_, Nat.div_mul_cancel hxD⟩
      apply Nat.lt_of_mul_lt_mul_right
      rw [Nat.div_mul_cancel hxD, hde]
      exact mem_range.mp hx
    · intro k _
      congr 1
      have hcast : ((q / d : ℕ) : ℝ) * (d : ℝ) = q := by exact_mod_cast hde
      rw [Nat.cast_mul, ← hcast]
      have hdR : (d : ℝ) ≠ 0 := by positivity
      have heR : ((q / d : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
  rw [hreindex]
  have hZ :
      (∑ k ∈ range (q / d), cuspPhase n ((k : ℝ) / (q / d : ℕ))) =
        ∑ u : ZMod (q / d), ZMod.stdAddChar (u * (n : ZMod (q / d))) := by
    symm
    refine sum_bij (fun u _ => u.val) ?_ ?_ ?_ ?_
    · exact fun u _ => mem_range.mpr (ZMod.val_lt u)
    · intro u _ v _ huv
      simpa only [ZMod.natCast_zmod_val] using
        congrArg (fun a : ℕ => (a : ZMod (q / d))) huv
    · intro k hk
      exact ⟨(k : ZMod (q / d)), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hk)⟩
    · intro u _
      rw [cuspPhase_rep_eq_stdAddChar, mul_comm]
  rw [hZ, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar (q / d)), ZMod.card]
  simp [ZMod.intCast_zmod_eq_zero_iff_dvd]

  
theorem kloostermanSum_zero_eq_moebius (q : ℕ) [NeZero q] (n : ℤ) :
    kloostermanSum q (n : ZMod q) 0 =
      ∑ d ∈ q.divisors, (μ d : ℂ) * (if ((q / d : ℕ) : ℤ) ∣ n then (q / d : ℕ) else 0) := by
  classical
  rw [ramanujan_sum_range, sum_filter]
  have h (x : ℕ) :
      (if x.Coprime q then cuspPhase n ((x : ℝ) / q) else 0) =
        ∑ d ∈ q.divisors, if d ∣ x then (μ d : ℂ) * cuspPhase n ((x : ℝ) / q) else 0 := by
    calc
      _ = (if x.Coprime q then (1 : ℂ) else 0) * cuspPhase n ((x : ℝ) / q) := by
        split <;> simp_all
      _ = _ := by
        rw [← sum_moebius_gcd_eq_coprime x q (NeZero.ne q), sum_mul]
        refine sum_congr rfl fun d _ => ?_
        by_cases hd : d ∣ x <;> simp [hd]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  calc
    _ = (μ d : ℂ) * ∑ x ∈ range q, if d ∣ x then cuspPhase n ((x : ℝ) / q) else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : d ∣ x <;> simp [hx]
    _ = _ := by rw [← sum_filter, sum_cuspPhase_multiples q (Nat.dvd_of_mem_divisors hd) n]

  
theorem kloostermanSum_zero_eq_sum_natAbs_divisors (q : ℕ) [NeZero q]
    {n : ℤ} (hn : n ≠ 0) :
    kloostermanSum q (n : ZMod q) 0 =
      ∑ d ∈ n.natAbs.divisors, if d ∣ q then (d : ℂ) * (μ (q / d) : ℂ) else 0 := by
  have hq := NeZero.ne q
  have hn0 := Int.natAbs_ne_zero.mpr hn
  let f (p : ℕ × ℕ) : ℂ := (if p.1 ∣ n.natAbs then (p.1 : ℂ) else 0) * (μ p.2 : ℂ)
  have hD (d : ℕ) : (d : ℤ) ∣ n ↔ d ∣ n.natAbs :=
    Int.dvd_natAbs.symm.trans Int.natCast_dvd_natCast
  calc
    _ = ∑ d ∈ q.divisors, (μ d : ℂ) * (if ((q / d : ℕ) : ℤ) ∣ n then (q / d : ℕ) else 0) :=
      kloostermanSum_zero_eq_moebius q n
    _ = ∑ p ∈ q.divisorsAntidiagonal, f p := by
      rw [← Nat.map_div_left_divisors, sum_map]
      refine sum_congr rfl fun d _ => ?_
      change (μ d : ℂ) * ((if ((q / d : ℕ) : ℤ) ∣ n then q / d else 0 : ℕ) : ℂ) =
        (if q / d ∣ n.natAbs then ((q / d : ℕ) : ℂ) else 0) * (μ d : ℂ)
      simp only [hD]
      by_cases h : q / d ∣ n.natAbs <;> simp [h, mul_comm]
    _ = ∑ d ∈ q.divisors, f (d, q / d) := by
      rw [← Nat.map_div_right_divisors, sum_map]
      rfl
    _ = ∑ d ∈ q.divisors.filter (fun d => d ∣ n.natAbs), (d : ℂ) * (μ (q / d) : ℂ) := by
      rw [sum_filter]
      refine sum_congr rfl fun d _ => ?_
      by_cases hd : d ∣ n.natAbs <;> simp [f, hd]
    _ = _ := by
      rw [← sum_filter]
      congr 1
      ext d
      simp [Nat.mem_divisors, hq, hn0, and_comm]

private theorem abl_kloosterman_zero_symm (q : ℕ) [NeZero q] (x : ZMod q) :
    kloostermanSum q 0 x = kloostermanSum q x 0 := by
  simp only [kloostermanSum, zero_mul, zero_add, add_zero]
  exact Equiv.sum_comp (Equiv.inv (ZMod q)ˣ) (fun t : (ZMod q)ˣ =>
    ZMod.stdAddChar (x * (t : ZMod q)))

private theorem abl_dvd_mul_iff_div_gcd_dvd {l : ℕ} (hl : 0 < l) (s c : ℕ) :
    l ∣ s * c ↔ l / l.gcd s ∣ c := by
  let g := l.gcd s
  let a := l / g
  let b := s / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s hl
  have ha : a * g = l := Nat.div_mul_cancel (Nat.gcd_dvd_left l s)
  have hb : b * g = s := Nat.div_mul_cancel (Nat.gcd_dvd_right l s)
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hbc : b * c * g = s * c := by rw [mul_right_comm, hb]
  change l ∣ s * c ↔ a ∣ c
  rw [← ha, ← hbc, Nat.mul_dvd_mul_iff_right hg]
  exact ⟨hab.dvd_of_dvd_mul_left, fun hc => dvd_mul_of_dvd_right hc b⟩

 
 
theorem abl_sum_common_divisors_le (s X n : ℕ) (hn : 0 < n) :
    (∑ c ∈ Ioc 0 X, ∑ l ∈ n.divisors, if l ∣ s * c then l else 0) ≤
      X * n.divisors.card * n.gcd s := by
  calc
    _ = ∑ l ∈ n.divisors, l * (X / (l / l.gcd s)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro l hl
      have hl₀ := Nat.pos_of_mem_divisors hl
      simp_rw [abl_dvd_mul_iff_div_gcd_dvd hl₀ s]
      rw [← sum_filter, sum_const, smul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, mul_comm]
    _ ≤ ∑ l ∈ n.divisors, X * n.gcd s := by
      apply sum_le_sum
      intro l hl
      have h := Nat.mul_div_cancel' (Nat.gcd_dvd_left l s)
      have hlg : l.gcd s ≤ n.gcd s :=
        Nat.le_of_dvd (Nat.gcd_pos_of_pos_left s hn)
          (Nat.dvd_gcd ((Nat.gcd_dvd_left l s).trans (Nat.dvd_of_mem_divisors hl)) (Nat.gcd_dvd_right l s))
      calc
        l * (X / (l / l.gcd s)) =
            l.gcd s * ((l / l.gcd s) * (X / (l / l.gcd s))) := by rw [← mul_assoc, h]
        _ ≤ l.gcd s * X := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
        _ ≤ X * n.gcd s := by rw [mul_comm X]; exact Nat.mul_le_mul_right X hlg
    _ = _ := by rw [sum_const, smul_eq_mul, mul_left_comm, mul_assoc]

private theorem abl_norm_moebius_le_one (j : ℕ) : ‖(μ j : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := j)

theorem hbWide_zero_majorant {d : ℕ} [NeZero d] {t : ℤ} (ht : t ≠ 0)
    (u : (ZMod d)ˣ) :
    ‖kloostermanSum d 0 ((t : ZMod d) * (u : ZMod d))‖ ≤
      ∑ l ∈ t.natAbs.divisors, if l ∣ d then (l : ℝ) else 0 := by
  rw [mul_comm, kloostermanSum_transfer_unit, mul_zero, abl_kloosterman_zero_symm,
    kloostermanSum_zero_eq_sum_natAbs_divisors d ht]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  by_cases hl : l ∣ d
  · simp only [hl, ite_true, norm_mul, Complex.norm_natCast]
    simpa using mul_le_mul_of_nonneg_left (abl_norm_moebius_le_one (d / l)) (Nat.cast_nonneg l)
  · simp [hl]

  
def hbWideZeroKernel (q s : ℕ) (t : ℤ) (U : Finset ℕ) (F : ℕ → ℂ)
    (u : ∀ c : ℕ, (ZMod (s * c))ˣ) : ℂ :=
  ∑ c ∈ U, if hd : 0 < s * c then
    letI : NeZero (s * c) := ⟨hd.ne'⟩
    F c / ((q : ℂ) * s * c) *
      kloostermanSum (s * c) 0 ((t : ZMod (s * c)) * (u c : ZMod (s * c)))
    else 0

theorem norm_hbWideZeroKernel_le {q s C : ℕ} {t : ℤ} (hq : 0 < q) (hs : 0 < s) (hC : 0 < C)
    (ht : t ≠ 0) (U : Finset ℕ) (hU : U ⊆ Icc C (2 * C))
    (F : ℕ → ℂ) (u : ∀ c : ℕ, (ZMod (s * c))ˣ) {D : ℝ} (hD : 0 ≤ D) (hF : ∀ c ∈ U, ‖F c‖ ≤ D) :
    ‖hbWideZeroKernel q s t U F u‖ ≤
      (2 * D / ((q : ℝ) * s)) * t.natAbs.divisors.card * t.natAbs.gcd s := by
  let a := D / ((q : ℝ) * s * C)
  let v (c : ℕ) := ∑ l ∈ t.natAbs.divisors, if l ∣ s * c then (l : ℝ) else 0
  have ha : 0 ≤ a := by positivity
  have hv (c : ℕ) : 0 ≤ v c := by
    apply sum_nonneg
    intro l _
    split_ifs <;> positivity
  unfold hbWideZeroKernel
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ c ∈ U, a * v c := by
      apply sum_le_sum
      intro c hc
      have hc₀ := (mem_Icc.mp (hU hc)).1
      by_cases ho : 0 < s * c
      · let : NeZero (s * c) := ⟨ho.ne'⟩
        rw [dite_eq_left ho, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_natCast,
          Complex.norm_natCast, Complex.norm_natCast]
        apply mul_le_mul _ (hbWide_zero_majorant ht (u c)) (norm_nonneg _) ha
        refine (div_le_div_of_nonneg_right (hF c hc) (by positivity)).trans ?_
        exact div_le_div_of_nonneg_left hD (by positivity) (by gcongr)
      · rw [dite_eq_right ho, norm_zero]
        exact mul_nonneg ha (hv _)
    _ ≤ ∑ c ∈ Ioc 0 (2 * C), a * v c :=
      sum_le_sum_of_subset_of_nonneg
        (fun c hc => mem_Ioc.mpr ⟨hC.trans_le (mem_Icc.mp (hU hc)).1, (mem_Icc.mp (hU hc)).2⟩)
        (fun c _ _ => mul_nonneg ha (hv c))
    _ = a * ∑ c ∈ Ioc 0 (2 * C), v c := by rw [mul_sum]
    _ ≤ a * ((2 * (C : ℝ)) * t.natAbs.divisors.card * t.natAbs.gcd s) := by
      apply mul_le_mul_of_nonneg_left _ ha
      have h := abl_sum_common_divisors_le s (2 * C) t.natAbs (Int.natAbs_pos.mpr ht)
      have hvsum : (∑ c ∈ Ioc 0 (2 * C), v c) =
          ((∑ c ∈ Ioc 0 (2 * C), ∑ l ∈ t.natAbs.divisors, if l ∣ s * c then l else 0 : ℕ) : ℝ) := by
        simp only [Nat.cast_sum, v]
        apply sum_congr rfl
        intro c _
        apply sum_congr rfl
        intro l _
        split_ifs <;> norm_cast
      rw [hvsum]
      exact_mod_cast h
    _ = _ := by dsimp only [a]; field_simp

 
 
theorem norm_hbWideZeroKernel_divisor {q s C : ℕ} {t : ℤ}
    (hq : 0 < q) (hs : 0 < s) (hC : 0 < C) (ht : t ≠ 0)
    (U : Finset ℕ) (hU : U ⊆ Icc C (2 * C))
    (F : ℕ → ℂ) (u : ∀ c : ℕ, (ZMod (s * c))ˣ)
    {D : ℝ} (hD : 0 ≤ D) (hF : ∀ c ∈ U, ‖F c‖ ≤ D) :
    ‖hbWideZeroKernel q s t U F u‖ ≤ (2 * D / q) * t.natAbs.divisors.card := by
  refine (norm_hbWideZeroKernel_le hq hs hC ht U hU F u hD hF).trans ?_
  have hg : (t.natAbs.gcd s : ℝ) ≤ s := by
    exact_mod_cast Nat.le_of_dvd hs (Nat.gcd_dvd_right t.natAbs s)
  calc
    _ ≤ (2 * D / ((q : ℝ) * s)) * t.natAbs.divisors.card * (s : ℝ) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by field_simp

end
end Goldbach.Dyadic2k.HighModulus.WideZero
end

/- Source module R3DispPoisson

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r3_lattice {e Q : ℕ} [NeZero e] [NeZero Q] [NeZero (e * Q)]
    (T : Finset ℕ) (g : ℤ → ℂ) (hg : ∀ m : ℤ, g m ≠ 0 → ∃ b ∈ T, m = b)
    (z : ZMod (e * Q)) :
    (∑ b ∈ T.filter (fun b : ℕ => (b : ZMod (e * Q)) = z), g b) =
      ∑' n : ℤ, g ((z.val : ℤ) + ((e * Q : ℕ) : ℤ) * n) := by
  have hn (b : ℕ) : ∃ n : ℤ, (b : ℤ) =
      ((b : ZMod (e * Q)).val : ℤ) + ((e * Q : ℕ) : ℤ) * n :=
    ((hbWide_repr_iff (b : ZMod (e * Q)) (b : ℤ)).mp (by simp)).exists
  choose f hf using hn
  let S := T.filter (fun b : ℕ => (b : ZMod (e * Q)) = z)
  let L (n : ℤ) := (z.val : ℤ) + ((e * Q : ℕ) : ℤ) * n
  have hL (b : ℕ) (hb : b ∈ S) : (b : ℤ) = L (f b) := by
    simpa only [L, (mem_filter.mp hb).2] using hf b
  have hinj : Set.InjOn f ↑S := by
    intro b hb c hc heq
    exact Int.ofNat_inj.mp ((hL b hb).trans ((congrArg L heq).trans (hL c hc).symm))
  have hzero (n : ℤ) (hn : n ∉ S.image f) : g (L n) = 0 := by
    by_contra h
    obtain ⟨b, hb, hbn⟩ := hg _ h
    have hbz : (b : ZMod (e * Q)) = z := by
      have hraw : ((b : ℤ) : ZMod (e * Q)) = z := by
        rw [← hbn]
        simp only [L, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
          ZMod.natCast_self, zero_mul, add_zero]
      simpa only [Int.cast_natCast] using hraw
    have hbS : b ∈ S := mem_filter.mpr ⟨hb, hbz⟩
    have huniq := (hbWide_repr_iff z (b : ℤ)).mp (by simpa only [Int.cast_natCast] using hbz)
    exact hn (mem_image.mpr ⟨b, hbS, huniq.unique (hL b hbS) hbn.symm⟩)
  rw [tsum_eq_sum (s := S.image f) hzero, sum_image hinj]
  exact sum_congr rfl fun b hb => congrArg g (hL b hb)

  
theorem r3_poisson {e Q σ c ρ : ℕ} [NeZero e] [NeZero Q] [NeZero (e * Q)]
    (he : e.Coprime Q) (hQ : Q = σ * c) (hρ : ρ.Coprime Q) (H y : ℤ)
    (G : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 < N)
    (T : Finset ℕ) (hg : ∀ m : ℤ, G ((m : ℝ) / N) ≠ 0 → ∃ b ∈ T, m = b) :
    (∑ b ∈ T.filter (fun b => b ≡ c [MOD e] ∧ (ρ * b).Coprime Q),
      G ((b : ℝ) / N) * dispersionInversePhase Q (H * e * y) (ρ * b)) =
    ∑' j : ℤ, (↑((((e * Q : ℕ) : ℝ) / N)⁻¹) : ℂ) *
      𝓕 (G : ℝ → ℂ) ((j : ℝ) / (((e * Q : ℕ) : ℝ) / N)) *
      (ZMod.stdAddChar ((j : ZMod e) * (σ : ZMod e)⁻¹) *
        kloostermanSum Q (j : ZMod Q) (((H * y : ℤ) : ZMod Q) * (ρ : ZMod Q)⁻¹)) := by
  rw [← hbWide_poisson he hQ hρ H y G hN]
  let S := T.filter (fun b => b ≡ c [MOD e] ∧ (ρ * b).Coprime Q)
  let Z (b : ℕ) := (b : ZMod (e * Q))
  let g (m : ℤ) := G ((m : ℝ) / N)
  have hmap : ∀ b ∈ S, Z b ∈ hbWideFiber he c :=
    fun b hb => (hbWide_mem_iff he hρ c b).mpr (mem_filter.mp hb).2
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro z hz
  have hfilter : S.filter (fun b => Z b = z) = T.filter (fun b => Z b = z) := by
    ext b
    rw [mem_filter, mem_filter, mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · intro h
      exact ⟨⟨h.1, (hbWide_mem_iff he hρ c b).mp (by change Z b ∈ _; rw [h.2]; exact hz)⟩, h.2⟩
  have hlat := r3_lattice T g hg z
  simp only [g, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hlat
  rw [hfilter, ← hlat, mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [← (mem_filter.mp hb).2, dispersionInversePhase_of_neZero, mul_comm]
  simp only [Z, map_natCast, Prod.snd_natCast, Nat.cast_mul]
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispMass

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus

 
 
theorem r3_mass (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ)) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (hP : ∀ r ∈ P, 0 < r.2)
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1) :
    (∑ j ∈ r3J B A P s, ‖r3β B A P s ξ j‖) ≤
      (A.card : ℝ) * P.card^2 * (2 * (B : ℝ))^2 := by
  let W := r3PhysicalModulusRows A P
  let S := dispersionIndices W B s
  let T (i : DispersionIndex) :=
    dispersionFrequencyPairs B (i.r₁ * i.r₂) (i.r₁' * i.r₂') (s * (i.r₂.gcd i.r₂' : ℤ) * i.k)
  have hW (r : DispersionModulusRow) (hr : r ∈ W) : 0 < r.r₂ :=
    hP _ (mem_r3PhysicalModulusRows.mp hr).2.1
  have hsum : (∑ i ∈ S, ((T i).card : ℝ)) = ∑ r ∈ W, ((r.signedPairs B s).card : ℝ) := by
    have h := (sum_dispersionRows_eq_sum_indices W B hs hW (fun _ _ => (1 : ℂ))).symm
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_natCast] using h
  have ht (r : DispersionModulusRow) :
      (r.signedPairs B s).card ≤ (2 * B)^2 := by
    have hsub : r.signedPairs B s ⊆ r3SignedFrequencies B ×ˢ r3SignedFrequencies B := by
      intro p hp
      obtain ⟨hx, ha, hb⟩ := mem_filter.mp (mem_filter.mp hp).1
      exact mem_product.mpr ⟨mem_erase.mpr ⟨ha, (mem_product.mp hx).1⟩,
        mem_erase.mpr ⟨hb, (mem_product.mp hx).2⟩⟩
    exact (card_le_card hsub).trans_eq (by rw [card_product, r3_card_freq, pow_two])
  have hwcard : W.card ≤ A.card * P.card^2 := by
    refine card_image_le.trans_eq ?_
    rw [card_product, card_product, pow_two]
  calc
    _ ≤ ∑ j ∈ r3J B A P s, ∑ i ∈ S.filter (fun i => i.output 1 = j), ((T i).card : ℝ) := by
      refine sum_le_sum fun j _ => (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
      refine (norm_sum_le _ _).trans ?_
      simpa only [sum_const, nsmul_eq_mul, mul_one] using
        (sum_le_sum (s := T i) (r3_norm_weight hξ i (mem_filter.mp hi).1))
    _ = ∑ i ∈ S, ((T i).card : ℝ) :=
      sum_fiberwise_of_maps_to (g := DispersionIndex.output 1)
        (fun i hi => mem_image_of_mem _ hi) _
    _ = ∑ r ∈ W, ((r.signedPairs B s).card : ℝ) := hsum
    _ ≤ ∑ _r ∈ W, (2 * (B : ℝ))^2 := sum_le_sum fun r _ => by exact_mod_cast ht r
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hwcard) (by positivity)

theorem r3_card_P {R D : ℕ} (hR : 0 < R) (hD : 0 < D) {P : Finset (ℕ × ℕ)}
    (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D)) :
    P.card ≤ 2 * R * (2 * D) := by
  have hsub : P ⊆ Icc 1 (2 * R) ×ˢ Icc 1 (2 * D) := by
    intro r hr
    obtain ⟨ha, hb⟩ := hP r hr
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hR.trans_le (mem_Icc.mp ha).1, (mem_Icc.mp ha).2⟩,
      mem_Icc.mpr ⟨hD.trans_le (mem_Icc.mp hb).1, (mem_Icc.mp hb).2⟩⟩
  exact (card_le_card hsub).trans_eq (by simp [card_product, Nat.card_Icc])

theorem r3_mass_dyadic {F R D : ℕ} (hR : 0 < R) (hD : 0 < D)
    (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ)) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hF : A ⊆ Icc 1 F) (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D))
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1) :
    (∑ j ∈ r3J B A P s, ‖r3β B A P s ξ j‖) ≤
      64 * (F : ℝ) * B^2 * R^2 * D^2 := by
  have hA : A.card ≤ F := (card_le_card hF).trans_eq (by simp [Nat.card_Icc])
  exact (r3_mass B A P hs (fun r hr => hD.trans_le (mem_Icc.mp (hP _ hr).2).1) ξ hξ).trans
    (calc
      _ ≤ (F : ℝ) * (2 * (R : ℝ) * (2 * (D : ℝ)))^2 * (2 * (B : ℝ))^2 := by
        have hc := r3_card_P hR hD hP
        have hc' : (P.card : ℝ) ≤ 2 * (R : ℝ) * (2 * (D : ℝ)) := by exact_mod_cast hc
        gcongr
      _ = _ := by ring)
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispZero

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r3Dual (e : ℕ) [NeZero e] (σ c ρ : ℕ) (H y : ℤ)
    (G : 𝓢(ℝ, ℂ)) (N : ℝ) (j : ℤ) : ℂ :=
  if h : 0 < σ * c then
    letI : NeZero (σ * c) := ⟨h.ne'⟩
    let L := ((e * (σ*c) : ℕ) : ℝ) / N
    (↑(L⁻¹) : ℂ) * 𝓕 (G : ℝ → ℂ) ((j : ℝ) / L) *
      (ZMod.stdAddChar ((j : ZMod e) * (σ : ZMod e)⁻¹) *
        kloostermanSum (σ*c) (j : ZMod (σ*c)) (((H*y : ℤ) : ZMod (σ*c)) *
          (ρ : ZMod (σ*c))⁻¹))
  else 0

theorem r3_summable (e : ℕ) [NeZero e] (σ c ρ : ℕ) (H y : ℤ)
    (G : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 < N) : Summable (r3Dual e σ c ρ H y G N) := by
  by_cases h : 0 < σ * c
  · let : NeZero (σ * c) := ⟨h.ne'⟩
    let L := ((e * (σ*c) : ℕ) : ℝ) / N
    have hL : 0 < L := div_pos (by exact_mod_cast Nat.mul_pos (NeZero.pos e) h) hN
    have hF := (summable_schwartz_fourier_scaled G hL).norm.mul_right
      (Fintype.card (ZMod (σ*c))ˣ : ℝ)
    refine Summable.of_norm_bounded hF (fun j => ?_)
    have ha {m : ℕ} [NeZero m] (x : ZMod m) : ‖ZMod.stdAddChar x‖ = 1 :=
      (ZMod.toCircle _).norm_coe
    rw [r3Dual, dite_eq_left h, norm_mul, norm_mul (ZMod.stdAddChar _), ha, one_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold kloostermanSum
    refine (norm_sum_le _ _).trans ?_
    simp only [ha, sum_const, card_univ, nsmul_eq_mul, mul_one, le_refl]
  · unfold r3Dual
    simp only [dite_eq_right h]
    exact summable_zero

def r3Inv (σ ρ c : ℕ) : (ZMod (σ*c))ˣ :=
  if h : ρ.Coprime (σ*c) then (ZMod.unitOfCoprime ρ h)⁻¹ else 1

theorem r3_zero_eq (e : ℕ) [NeZero e] (σ ρ : ℕ) (H y : ℤ)
    (G : 𝓢(ℝ, ℂ)) (N : ℝ) (U : Finset ℕ) (a : ℕ → ℂ)
    (hr : ∀ c ∈ U, ρ.Coprime (σ*c)) :
    (∑ c ∈ U, a c * r3Dual e σ c ρ H y G N 0) =
      WideZero.hbWideZeroKernel e σ (H*y) U
        (fun c => a c * N * 𝓕 (G : ℝ → ℂ) 0) (r3Inv σ ρ) := by
  unfold WideZero.hbWideZeroKernel
  refine sum_congr rfl fun c hc => ?_
  by_cases h : 0 < σ * c
  · let : NeZero (σ * c) := ⟨h.ne'⟩
    have hu : (r3Inv σ ρ c : ZMod (σ*c)) = (ρ : ZMod (σ*c))⁻¹ := by
      rw [r3Inv, dite_eq_left (hr c hc)]
      rfl
    simp only [r3Dual, dite_eq_left h, hu, Int.cast_zero, zero_div, zero_mul, AddChar.map_zero_eq_one,
      one_mul, inv_div, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_mul]
    ring
  · simp only [r3Dual, dite_eq_right h, mul_zero]

theorem r3_zero_bound {e σ ρ C : ℕ} [NeZero e] (hσ : 0 < σ) (hC : 0 < C)
    {H y : ℤ} (ht : H*y ≠ 0) (G : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 < N)
    (U : Finset ℕ) (hU : U ⊆ Icc C (2*C)) (a : ℕ → ℂ)
    (hr : ∀ c ∈ U, ρ.Coprime (σ*c)) {W : ℝ} (hW : 0 ≤ W) (ha : ∀ c ∈ U, ‖a c‖ ≤ W) :
    ‖∑ c ∈ U, a c * r3Dual e σ c ρ H y G N 0‖ ≤
      (2 * (W*N*‖𝓕 (G : ℝ → ℂ) 0‖) / e) * (H*y).natAbs.divisors.card := by
  rw [r3_zero_eq e σ ρ H y G N U a hr]
  refine WideZero.norm_hbWideZeroKernel_divisor (NeZero.pos e) hσ hC ht U hU _ _ (by positivity) ?_
  intro c hc
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  gcongr
  exact ha c hc

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispDiagonal

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Finset
open scoped ComplexConjugate
noncomputable section

 
 
theorem r3_dispersion_diagonal_fiber_card_le (R₁ R₂ : Finset ℕ) (T : Finset ℤ) (h : ℤ)
    (r₁' r₂' : ℕ) {D : ℕ} (hD : (h.natAbs * r₁' * r₂').divisors.card ≤ D)
    (hh : h ≠ 0) (h₁' : 0 < r₁') (h₂' : 0 < r₂')
    (h₁ : ∀ r ∈ R₁, 0 < r) (h₂ : ∀ r ∈ R₂, 0 < r) :
    (((R₁ ×ˢ R₂) ×ˢ T).filter (fun p => h * (r₁' : ℤ) * (r₂' : ℤ) =
      p.2 * (p.1.1 : ℤ) * (p.1.2 : ℤ))).card ≤ D ^ 2 := by
  let n := h.natAbs * r₁' * r₂'
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr hh) h₁') h₂'
  let U := ((R₁ ×ˢ R₂) ×ˢ T).filter (fun p => h * (r₁' : ℤ) * (r₂' : ℤ) =
    p.2 * (p.1.1 : ℤ) * (p.1.2 : ℤ))
  have hCard : U.card ≤ (n.divisors ×ˢ n.divisors).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨_, he⟩ := mem_filter.mp hp
      have he' := congrArg Int.natAbs he
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at he'
      change n = p.2.natAbs * p.1.1 * p.1.2 at he'
      apply mem_product.mpr
      rw [Nat.mem_divisors, Nat.mem_divisors]
      refine ⟨⟨?_, hn.ne'⟩, ⟨?_, hn.ne'⟩⟩
      · rw [he']
        exact ⟨p.2.natAbs * p.1.2, by ac_rfl⟩
      · rw [he']
        exact dvd_mul_left _ _
    · intro p hp q hq hEq
      obtain ⟨hp, heP⟩ := mem_filter.mp hp
      have heQ := (mem_filter.mp hq).2
      have hrP := (mem_product.mp hp).1
      have h₁₀ : (p.1.1 : ℤ) ≠ 0 := by exact_mod_cast (h₁ _ (mem_product.mp hrP).1).ne'
      have h₂₀ : (p.1.2 : ℤ) ≠ 0 := by exact_mod_cast (h₂ _ (mem_product.mp hrP).2).ne'
      change p.1 = q.1 at hEq
      rw [← hEq] at heQ
      have he : p.2 * (p.1.1 : ℤ) * (p.1.2 : ℤ) = q.2 * (p.1.1 : ℤ) * (p.1.2 : ℤ) :=
        heP.symm.trans heQ
      exact Prod.ext hEq (mul_right_cancel₀ h₁₀ (mul_right_cancel₀ h₂₀ he))
  refine hCard.trans ?_
  rw [card_product, pow_two]
  exact Nat.mul_le_mul hD hD

theorem r3_norm_phase (m : ℕ) (a : ℤ) (x : ℕ) :
    ‖dispersionInversePhase m a x‖ = 1 := by
  by_cases hm : m = 0
  · simp [hm, dispersionInversePhase]
  · let : NeZero m := ⟨hm⟩
    rw [dispersionInversePhase_of_neZero]
    exact (ZMod.toCircle _).norm_coe

theorem r3_second_exponential_diagonal_iff (r : DispersionModulusRow) (h h' : ℤ)
    (hr : 0 < r.r₂) :
    dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' h h' = 0 ↔
      h * (r.r₁' : ℤ) * r.r₂' = h' * (r.r₁ : ℤ) * r.r₂ := by
  have hg : ((r.r₂.gcd r.r₂' : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left _ hr).ne'
  have hEq := dispersionSignedFrequency_mul_gcd (r₁ := r.r₁) (r₁' := r.r₁')
    (r₂ := r.r₂) (r₂' := r.r₂') h h'
  push_cast at hEq
  constructor
  · intro hz
    rw [hz, zero_mul] at hEq
    linear_combination -hEq
  · intro hz
    apply (mul_eq_zero.mp ?_).resolve_right hg
    rw [hEq]
    linear_combination hz

 
 
theorem r3_second_exponential_diagonal_fiber_card_le (R : Finset (ℕ × ℕ)) (T : Finset ℤ)
    (h : ℤ) (r' : ℕ × ℕ) (hh : h ≠ 0) (hr'₁ : 0 < r'.1) (hr'₂ : 0 < r'.2)
    (hr : ∀ r ∈ R, 0 < r.1 ∧ 0 < r.2) {D : ℕ}
    (hD : (h.natAbs * r'.1 * r'.2).divisors.card ≤ D) :
    ((R ×ˢ T).filter (fun p => h * (r'.1 : ℤ) * r'.2 = p.2 * (p.1.1 : ℤ) * p.1.2)).card ≤ D ^ 2 := by
  let R₁ := R.image Prod.fst
  let R₂ := R.image Prod.snd
  have h₁ : ∀ r ∈ R₁, 0 < r := by
    intro r hr'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr'
    exact (hr _ hx).1
  have h₂ : ∀ r ∈ R₂, 0 < r := by
    intro r hr'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr'
    exact (hr _ hx).2
  refine (card_le_card ?_).trans (r3_dispersion_diagonal_fiber_card_le R₁ R₂ T h r'.1 r'.2
    hD hh hr'₁ hr'₂ h₁ h₂)
  intro p hp
  obtain ⟨hx, hy⟩ := mem_filter.mp hp
  obtain ⟨hR, hT⟩ := mem_product.mp hx
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_product.mpr ⟨mem_image_of_mem _ hR, mem_image_of_mem _ hR⟩, hT⟩, hy⟩

  
theorem r3_second_exponential_diagonal_sum_card_le (R : Finset (ℕ × ℕ)) (T : Finset ℤ)
    (hT : ∀ h ∈ T, h ≠ 0) (hr : ∀ r ∈ R, 0 < r.1 ∧ 0 < r.2) {D : ℕ}
    (hD : ∀ h ∈ T, ∀ r ∈ R, (h.natAbs * r.1 * r.2).divisors.card ≤ D) :
    (∑ r ∈ R, ∑ r' ∈ R, ∑ h ∈ T, ∑ h' ∈ T,
        if h * (r'.1 : ℤ) * r'.2 = h' * (r.1 : ℤ) * r.2 then (1 : ℕ) else 0) ≤
      T.card * R.card * D ^ 2 := by
  let A (r r' : ℕ × ℕ) (h h' : ℤ) :=
    if h * (r'.1 : ℤ) * r'.2 = h' * (r.1 : ℤ) * r.2 then (1 : ℕ) else 0
  change (∑ r ∈ R, ∑ r' ∈ R, ∑ h ∈ T, ∑ h' ∈ T, A r r' h h') ≤ _
  rw [sum_comm (s := R) (t := R)]
  calc
    _ ≤ ∑ r' ∈ R, ∑ _h ∈ T, D ^ 2 := by
      apply sum_le_sum
      intro r' hr'
      rw [sum_comm (s := R) (t := T)]
      apply sum_le_sum
      intro h hh
      have hEq : (∑ r ∈ R, ∑ h' ∈ T, A r r' h h') =
          ((R ×ˢ T).filter (fun p => h * (r'.1 : ℤ) * r'.2 = p.2 * (p.1.1 : ℤ) * p.1.2)).card := by
        calc
          _ = ∑ _p ∈ (R ×ˢ T).filter (fun p => h * (r'.1 : ℤ) * r'.2 =
              p.2 * (p.1.1 : ℤ) * p.1.2), (1 : ℕ) := by rw [sum_filter, sum_product]
          _ = _ := by simp
      rw [hEq]
      exact r3_second_exponential_diagonal_fiber_card_le R T h r' (hT h hh) (hr r' hr').1
        (hr r' hr').2 hr (hD h hh r' hr')
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ac_rfl

 
 
theorem norm_r3_second_exponential_diagonal_le (F : Finset ℕ) (R : Finset (ℕ × ℕ)) (T : Finset ℤ)
    (hT : ∀ h ∈ T, h ≠ 0) (hr : ∀ r ∈ R, 0 < r.1 ∧ 0 < r.2) {D : ℕ}
    (hD : ∀ h ∈ T, ∀ r ∈ R, (h.natAbs * r.1 * r.2).divisors.card ≤ D)
    (G : DispersionModulusRow → ℤ × ℤ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hG : ∀ r ∈ r3PhysicalModulusRows F R, ∀ h ∈ T ×ˢ T, ‖G r h‖ ≤ K) :
    ‖∑ r ∈ r3PhysicalModulusRows F R, ∑ h ∈ (T ×ˢ T).filter
      (fun h => dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' h.1 h.2 = 0), G r h‖ ≤
      (F.card : ℝ) * T.card * R.card * (D : ℝ) ^ 2 * K := by
  let row (f : ℕ) (r r' : ℕ × ℕ) : DispersionModulusRow := ⟨f, r.1, r'.1, r.2, r'.2⟩
  let A (r r' : ℕ × ℕ) (h h' : ℤ) :=
    if h * (r'.1 : ℤ) * r'.2 = h' * (r.1 : ℤ) * r.2 then (1 : ℕ) else 0
  let f (a : ℕ × (ℕ × ℕ) × (ℕ × ℕ)) := row a.1 a.2.1 a.2.2
  have hF : Function.Injective f := by
    intro a b h
    exact congrArg (fun r : DispersionModulusRow => (r.f, (r.r₁, r.r₂), (r.r₁', r.r₂'))) h
  change ‖∑ r ∈ (F ×ˢ (R ×ˢ R)).image f, _‖ ≤ _
  rw [sum_image hF.injOn, sum_product]
  simp_rw [sum_filter, sum_product]
  have hCount := r3_second_exponential_diagonal_sum_card_le R T hT hr hD
  calc
    _ ≤ ∑ _j ∈ F, ∑ r ∈ R, ∑ r' ∈ R, ∑ h ∈ T, ∑ h' ∈ T, (A r r' h h' : ℝ) * K := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun r hr₀ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun r' hr₀' => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun h hh => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun h' hh' => ?_)
      have hEq := r3_second_exponential_diagonal_iff (row j r r') h h' (hr r hr₀).2
      have hRow : row j r r' ∈ r3PhysicalModulusRows F R :=
        mem_r3PhysicalModulusRows.mpr ⟨hj, hr₀, hr₀'⟩
      by_cases hDg : h * (r'.1 : ℤ) * r'.2 = h' * (r.1 : ℤ) * r.2
      · rw [ite_eq_left (hEq.mpr hDg)]
        simpa only [A, hDg, ite_true, Nat.cast_one, one_mul] using hG _ hRow (h, h') (mem_product.mpr ⟨hh, hh'⟩)
      · rw [ite_eq_right (fun h => hDg (hEq.mp h))]
        simp only [A, hDg, ite_false, Nat.cast_zero, zero_mul, norm_zero, le_refl]
    _ ≤ _ := by
      simp_rw [← sum_mul]
      rw [sum_const, nsmul_eq_mul]
      rw [mul_assoc]
      have hCount' : (∑ r ∈ R, ∑ r' ∈ R, ∑ h ∈ T, ∑ h' ∈ T, (A r r' h h' : ℝ)) ≤
          (T.card : ℝ) * R.card * (D : ℝ) ^ 2 := by exact_mod_cast hCount
      calc
        _ ≤ (F.card : ℝ) * (((T.card : ℝ) * R.card * (D : ℝ) ^ 2) * K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCount' hK) (Nat.cast_nonneg _)
        _ = _ := by ring

 
 
theorem r3_card_congruent {V : Finset (ℕ × ℕ)} {M N e : ℕ}
    (hv : ∀ p ∈ V, p.1 ≤ M ∧ p.2 ≤ N ∧ p.2 ≡ p.1 [MOD e]) :
    V.card ≤ (M + 1) * (N / e + 1) := by
  rw [← card_range (M + 1), ← card_range (N / e + 1), ← card_product]
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1, p.2 / e))
  · intro p hp
    obtain ⟨ha, hb, _⟩ := hv p hp
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hb))⟩
  · intro p hp q hq h
    have ha : p.1 = q.1 := (Prod.mk.inj h).1
    have hb : p.2 / e = q.2 / e := (Prod.mk.inj h).2
    have hm : p.2 % e = q.2 % e :=
      ((hv p hp).2.2.trans ((show p.1 ≡ q.1 [MOD e] by rw [ha]).trans
        (hv q hq).2.2.symm))
    exact Prod.ext ha (by
      calc
        p.2 = p.2 % e + e * (p.2 / e) := (Nat.mod_add_div _ _).symm
        _ = q.2 % e + e * (q.2 / e) := by rw [hm, hb]
        _ = q.2 := Nat.mod_add_div _ _)

theorem r3_diag_finite {R D : ℕ} (hR : 0 < R) (hD : 0 < D)
    (B : ℕ) (H : ℤ) (A : Finset ℕ) (V P : Finset (ℕ × ℕ))
    (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D))
    (ξ : ℤ → ℕ × ℕ → ℂ) (Ψ : ℕ × ℕ → ℝ)
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1)
    {W : ℝ} (hW : 0 ≤ W) (hΨ : ∀ p ∈ V, |Ψ p| ≤ W) :
    ‖r3Diag B H A V P ξ Ψ‖ ≤
      (A.card : ℝ) * (2 * (B : ℝ)) * P.card * (r3Tau (B * (2 * R) * (2 * D)) : ℝ)^2 *
        (V.card * W) := by
  let T := r3SignedFrequencies B
  have hp (r : ℕ × ℕ) (hr : r ∈ P) : 0 < r.1 ∧ 0 < r.2 :=
    ⟨hR.trans_le (mem_Icc.mp (hP _ hr).1).1, hD.trans_le (mem_Icc.mp (hP _ hr).2).1⟩
  have ht (h : ℤ) (hh : h ∈ T) (r : ℕ × ℕ) (hr : r ∈ P) :
      (h.natAbs * r.1 * r.2).divisors.card ≤ r3Tau (B * (2 * R) * (2 * D)) := by
    have ha : h.natAbs ≤ B := by
      have := mem_Icc.mp (mem_erase.mp hh).2
      omega
    refine r3Tau_bound (Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr (mem_erase.mp hh).1)
      (hp _ hr).1) (hp _ hr).2) ?_
    exact Nat.mul_le_mul (Nat.mul_le_mul ha (mem_Icc.mp (hP _ hr).1).2)
      (mem_Icc.mp (hP _ hr).2).2
  have hG (r : DispersionModulusRow) (hr : r ∈ r3PhysicalModulusRows A P)
      (h : ℤ × ℤ) (hh : h ∈ T ×ˢ T) :
      ‖r3SecondExponentialRowTerm 1 H V ξ Ψ r h‖ ≤ V.card * W := by
    obtain ⟨_, hr₁, hr₂⟩ := mem_r3PhysicalModulusRows.mp hr
    obtain ⟨hh₁, hh₂⟩ := mem_product.mp hh
    rw [r3SecondExponentialRowTerm, norm_mul, norm_mul, Complex.norm_conj]
    refine (mul_le_mul (mul_le_mul (hξ _ hh₁ _ hr₁) (hξ _ hh₂ _ hr₂) (norm_nonneg _)
      zero_le_one) (norm_sum_le _ _) (norm_nonneg _) (by positivity)).trans ?_
    rw [one_mul, one_mul]
    refine (sum_le_sum (g := fun _ => W) ?_).trans ?_
    · intro p hpf
      simp only [dispersionOriginalPhase, norm_mul, r3_norm_phase, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      exact hΨ p (mem_filter.mp hpf).1
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hW
  simpa only [r3Diag, T, r3_card_freq, Nat.cast_mul, Nat.cast_ofNat] using
    norm_r3_second_exponential_diagonal_le A P T (fun _ h => (mem_erase.mp h).1)
      hp ht (r3SecondExponentialRowTerm 1 H V ξ Ψ) (show 0 ≤ (V.card : ℝ) * W by positivity) hG

 
 
theorem r3_diag {R D F M N e : ℕ} (hR : 0 < R) (hD : 0 < D)
    (B : ℕ) (H : ℤ) (A : Finset ℕ) (V P : Finset (ℕ × ℕ))
    (hF : A ⊆ Icc 1 F) (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D))
    (hv : ∀ p ∈ V, p.1 ≤ M ∧ p.2 ≤ N ∧ p.2 ≡ p.1 [MOD e])
    (ξ : ℤ → ℕ × ℕ → ℂ) (Ψ : ℕ × ℕ → ℝ)
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1)
    {W : ℝ} (hW : 0 ≤ W) (hΨ : ∀ p ∈ V, |Ψ p| ≤ W) :
    ‖r3Diag B H A V P ξ Ψ‖ ≤
      8 * (F : ℝ) * B * R * D * (r3Tau (B * (2 * R) * (2 * D)) : ℝ)^2 *
        (((M + 1) * (N / e + 1) : ℕ) : ℝ) * W := by
  have hA : A.card ≤ F := (card_le_card hF).trans_eq (by simp [Nat.card_Icc])
  have hc := r3_card_congruent hv
  have hp := r3_card_P hR hD hP
  refine (r3_diag_finite hR hD B H A V P hP ξ Ψ hξ hW hΨ).trans ?_
  calc
    _ ≤ (F : ℝ) * (2 * (B : ℝ)) * ((2 * R * (2 * D) : ℕ) : ℝ) *
      (r3Tau (B * (2 * R) * (2 * D)) : ℝ)^2 *
      ((((M + 1) * (N / e + 1) : ℕ) : ℝ) * W) := by gcongr
    _ = _ := by push_cast; ring
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispAssembly

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r3Congruent (e : ℕ) (U T : Finset ℕ) :=
  (U ×ˢ T).filter fun p => p.2 ≡ p.1 [MOD e]

def r3Mode (e : ℕ) [NeZero e] (H s : ℤ) (U : Finset ℕ) (a : ℕ → ℝ) (G : 𝓢(ℝ, ℂ))
    (N : ℝ) (j : ℕ × ℕ × ℕ) (op : (ℤ → ℂ) → ℂ) : ℂ :=
  ∑ c ∈ U.filter (fun c => j.2.1.Coprime (j.2.2*c)),
    (a c : ℂ) * op (r3Dual e j.2.2 c j.2.1 H (s * j.1) G N)

def r3Nonzero (w : ℤ → ℂ) : ℂ := ∑' n : ℤ, if n = 0 then 0 else w n

theorem r3_inner {e : ℕ} [NeZero e] (H s : ℤ) (U T : Finset ℕ) (a w : ℕ → ℝ)
    (G : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 < N)
    (hU : ∀ c ∈ U, 0 < c ∧ e.Coprime c)
    (hg : ∀ m : ℤ, G ((m : ℝ) / N) ≠ 0 → ∃ b ∈ T, m = b)
    (hw : ∀ b ∈ T, (w b : ℂ) = G ((b : ℝ) / N))
    (j : ℕ × ℕ × ℕ) (hσ : 0 < j.2.2) (he : e.Coprime j.2.2) :
    (∑ v ∈ (r3Congruent e U T).filter (fun v => (j.2.1 * v.2).Coprime (v.1 * j.2.2)),
      ((a v.1 * w v.2 : ℝ) : ℂ) * dispersionOutputPhase (H * e) s j v) =
      r3Mode e H s U a G N j (fun f => f 0) + r3Mode e H s U a G N j r3Nonzero := by
  rw [r3Congruent, filter_filter, sum_filter, sum_product, r3Mode, r3Mode,
    ← sum_add_distrib, sum_filter]
  apply sum_congr rfl
  intro c hc
  simp only [dispersionOutputPhase, mul_comm c j.2.2, mul_comm _ j.2.1]
  by_cases hρ : j.2.1.Coprime (j.2.2*c)
  · rw [ite_eq_left hρ, ← mul_add, r3Nonzero, ← (r3_summable e j.2.2 c j.2.1 H (s * j.1) G hN).tsum_eq_add_tsum_ite 0]
    have hq := Nat.mul_pos hσ (hU c hc).1
    let : NeZero (j.2.2*c) := ⟨hq.ne'⟩
    let : NeZero (e * (j.2.2*c)) := ⟨(Nat.mul_pos (NeZero.pos e) hq).ne'⟩
    simp only [r3Dual, dite_eq_left hq]
    rw [← r3_poisson (he.mul_right (hU c hc).2) rfl hρ H (s*j.1) G hN T hg, mul_sum, sum_filter]
    refine sum_congr rfl fun b hb => ?_
    simp only [Complex.ofReal_mul, hw b hb, mul_assoc]
  · rw [ite_eq_right hρ]
    refine sum_eq_zero fun b _ => ite_eq_right ?_
    exact fun h => hρ (h.2.coprime_mul_right)

theorem r3_sigma_aux {e B : ℕ} {A : Finset ℕ} {P : Finset (ℕ × ℕ)} {s : ℤ}
    (hP : ∀ p ∈ P, 0 < p.2 ∧ e.Coprime p.2)
    (j : ℕ × ℕ × ℕ) (hj : j ∈ r3J B A P s) : 0 < j.2.2 ∧ e.Coprime j.2.2 := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  obtain ⟨_, ha, hb, _⟩ := r3_index hi
  refine ⟨Nat.lcm_pos (hP _ ha).1 (hP _ hb).1,
    ((hP _ ha).2.mul_right (hP _ hb).2).coprime_dvd_right ?_⟩
  exact Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)

def r3Combined (e : ℕ) [NeZero e] (H s : ℤ) (U : Finset ℕ) (a : ℕ → ℝ)
    (G : 𝓢(ℝ, ℂ)) (N : ℝ) (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ))
    (ξ : ℤ → ℕ × ℕ → ℂ) (op : (ℤ → ℂ) → ℂ) : ℂ :=
  ∑ j ∈ r3J B A P s, r3β B A P s ξ j * r3Mode e H s U a G N j op

theorem r3_off_split {e : ℕ} [NeZero e] (H s : ℤ) (U T : Finset ℕ) (a w : ℕ → ℝ)
    (G : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 < N)
    (hU : ∀ c ∈ U, 0 < c ∧ e.Coprime c)
    (hg : ∀ m : ℤ, G ((m : ℝ) / N) ≠ 0 → ∃ b ∈ T, m = b)
    (hw : ∀ b ∈ T, (w b : ℂ) = G ((b : ℝ) / N))
    (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ)
    (hP : ∀ p ∈ P, 0 < p.2 ∧ e.Coprime p.2) :
    r3Off B (H*e) A (r3Congruent e U T) P ξ (fun v => a v.1 * w v.2) s =
      r3Combined e H s U a G N B A P ξ (fun f => f 0) +
      r3Combined e H s U a G N B A P ξ r3Nonzero := by
  rw [r3Off, r3Combined, r3Combined, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_add]
  exact congrArg (_ * ·) (r3_inner H s U T a w G hN hU hg hw j
    (r3_sigma_aux hP j hj).1 (r3_sigma_aux hP j hj).2)

 
 
theorem r3_zero_total {F R D K C e : ℕ} [NeZero e] (hR : 0 < R) (hD : 0 < D)
    (hK : R ≤ K * D) (hC : 0 < C) {H s : ℤ} (hH : H ≠ 0) (hs : s = 1 ∨ s = -1)
    (U : Finset ℕ) (hU : U ⊆ Icc C (2*C))
    (a : ℕ → ℝ) {W : ℝ} (hW : 0 ≤ W) (ha : ∀ c ∈ U, |a c| ≤ W)
    (G : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 < N)
    (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ))
    (hF : A ⊆ Icc 1 F) (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D))
    (hX : ∀ r ∈ P, ∀ r' ∈ P, (r.1 * r'.1).Coprime (r.2 * r'.2))
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1) :
    ‖r3Combined e H s U a G N B A P ξ (fun f => f 0)‖ ≤
      64 * (F:ℝ) * B^2 * R^2 * D^2 *
        ((2 * (W*N*‖𝓕 (G : ℝ → ℂ) 0‖) / e) *
          r3Tau (H.natAbs * r3Height B F R D K)) := by
  let M := (2 * (W*N*‖𝓕 (G : ℝ → ℂ) 0‖) / e) *
    r3Tau (H.natAbs * r3Height B F R D K)
  have hmode (j : ℕ × ℕ × ℕ) (hj : j ∈ r3J B A P s) :
      ‖r3Mode e H s U a G N j (fun f => f 0)‖ ≤ M := by
    obtain ⟨hj₀, hj₁, _, hσ, _⟩ := r3_support hR hD hK B A P s hF hP hX j hj
    have hs₀ : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
    have ht : H * (s * (j.1 : ℤ)) ≠ 0 :=
      mul_ne_zero hH (mul_ne_zero hs₀ (Nat.cast_ne_zero.mpr hj₀.ne'))
    have hy : (H * (s * (j.1 : ℤ))).natAbs ≤ H.natAbs * r3Height B F R D K := by
      have hs₁ : s.natAbs = 1 := by rcases hs with rfl | rfl <;> decide
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, hs₁, one_mul]
      refine Nat.mul_le_mul_left _ (hj₁.trans ?_)
      have hu := Nat.mul_le_mul_left (4*F*B*K) (mem_Icc.mp hσ).2
      unfold r3Height
      omega
    let V := U.filter (fun c => j.2.1.Coprime (j.2.2*c))
    have hV : V ⊆ U := filter_subset _ _
    refine (r3_zero_bound (e := e) (ρ := j.2.1) (hD.trans_le (mem_Icc.mp hσ).1)
      hC ht G hN V (hV.trans hU) (fun c => (a c : ℂ))
      (fun _ hc => (mem_filter.mp hc).2) hW ?_).trans ?_
    · intro c hc
      simpa only [Complex.norm_real, Real.norm_eq_abs] using ha c (hV hc)
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (r3Tau_bound (Int.natAbs_pos.mpr ht) hy))
        (by positivity)
  unfold r3Combined
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ r3J B A P s, ‖r3β B A P s ξ j‖ * M := by
      refine sum_le_sum fun j hj => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hmode j hj) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (r3_mass_dyadic hR hD B A P hs hF hP ξ hξ)
        (by unfold M; positivity)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispOuter

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

structure R3Outer where
  f : ℕ
  q : ℕ
  n : ℕ
  b : ℕ
  w : ℕ
  deriving DecidableEq

def R3Outer.v (p : R3Outer) := (p.n * p.w, p.b)
def R3Outer.out (p : R3Outer) := (p.f, p.v)

structure R3Admissible (d e : ℕ) (t : ℤ) (A Q I W : Finset ℕ) (p : R3Outer) : Prop where
  hf : p.f ∈ A
  hq : p.q ∈ Q
  hn : p.n ∈ I
  hw : p.w ∈ W
  posf : 0 < p.f
  posn : 0 < p.n
  posw : 0 < p.w
  cop : p.n.Coprime p.b
  copw : p.w.Coprime p.b
  eq : (p.n:ℤ) - p.b = p.q * (d * (e * (t * p.f)))

variable {d e : ℕ} {t : ℤ} {A Q I W : Finset ℕ} {S : Finset R3Outer}

theorem r3_outer_count (h : ∀ p ∈ S, R3Admissible d e t A Q I W p) :
    S.card ≤ A.card * Q.card * I.card * W.card := by
  have hcard : S.card ≤ (A ×ˢ Q ×ˢ I ×ˢ W).card := by
    apply card_le_card_of_injOn (fun p => (p.f, p.q, p.n, p.w))
    · intro p hp
      exact mem_product.mpr ⟨(h p hp).hf, mem_product.mpr ⟨(h p hp).hq,
        mem_product.mpr ⟨(h p hp).hn,(h p hp).hw⟩⟩⟩
    · rintro ⟨f,q,n,b,w⟩ hp ⟨f',q',n',b',w'⟩ hp' heq
      have h₁ := (h _ hp).eq
      have h₂ := (h _ hp').eq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl,rfl,rfl,rfl⟩ := heq
      have : b = b' := by dsimp only at h₁ h₂; omega
      rw [this]
  simpa only [card_product, mul_assoc] using hcard

theorem r3_outer_fibre (hd : 0 < d) (he : 0 < e) (ht : t ≠ 0)
    (h : ∀ p ∈ S, R3Admissible d e t A Q I W p) (x : ℕ × ℕ × ℕ) :
    (S.filter (fun p => p.out = x)).card ≤ x.2.1.divisors.card := by
  apply card_le_card_of_injOn R3Outer.n
  · intro p hp
    obtain ⟨hp,hx⟩ := mem_filter.mp hp
    rw [← hx]
    exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, (Nat.mul_pos (h _ hp).posn (h _ hp).posw).ne'⟩
  · rintro ⟨f,q,n,b,w⟩ hp ⟨f',q',n',b',w'⟩ hp' heq
    obtain ⟨hp,hx⟩ := mem_filter.mp hp
    obtain ⟨hp',hx'⟩ := mem_filter.mp hp'
    have hp₀ := h _ hp
    have hp₁ := h _ hp'
    have hf : 0 < f := hp₀.posf
    have hn : 0 < n := hp₀.posn
    have heq' := hx.trans hx'.symm
    simp only [R3Outer.out, R3Outer.v, Prod.mk.injEq] at heq'
    change n = n' at heq
    subst n'
    obtain ⟨rfl,hw,rfl⟩ := heq'
    have hww : w = w' := Nat.eq_of_mul_eq_mul_left hn hw
    have hnz : (d:ℤ) * (e * (t * f)) ≠ 0 :=
      mul_ne_zero (by positivity) (mul_ne_zero (by positivity) (mul_ne_zero ht (by positivity)))
    have hqq : (q:ℤ) = q' := mul_right_cancel₀ hnz (hp₀.eq.symm.trans hp₁.eq)
    rw [Int.ofNat_inj.mp hqq, hww]

theorem r3_outer_coprime {p : R3Outer} (h : R3Admissible d e t A Q I W p) :
    p.v.1.Coprime p.v.2 :=
  h.cop.mul_left h.copw

theorem r3_outer_modEq {p : R3Outer} (h : R3Admissible d e t A Q I W p)
    (hslot : e = 1 ∨ p.w = 1) : p.b ≡ p.n * p.w [MOD e] := by
  rcases hslot with rfl|hw
  · simp only [Nat.ModEq,Nat.mod_one]
  rw [hw, mul_one]
  have hdiv : (e:ℤ) ∣ (p.n : ℤ) - p.b := by
    rw [h.eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
  exact (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdiv))

theorem r3_outer_e_coprime {p : R3Outer} (h : R3Admissible d e t A Q I W p)
    (hslot : e = 1 ∨ p.w = 1) : e.Coprime p.v.1 := by
  have hm := r3_outer_modEq h hslot
  have hd := Nat.gcd_dvd_left e p.v.1
  have hv := Nat.gcd_dvd_right e p.v.1
  have hb : e.gcd p.v.1 ∣ p.b := (hm.dvd_iff hd).mpr hv
  exact (Nat.dvd_one.mp ((Nat.dvd_gcd hv hb).trans (r3_outer_coprime h).gcd_eq_one.dvd))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispOuterCS

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r3Inner (B : ℕ) (H : ℤ) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ)
    (x : ℕ × ℕ × ℕ) :=
  ∑ r ∈ P.filter (fun r => x.2.1.Coprime r.1 ∧ x.2.2.Coprime r.2),
    ∑ h ∈ r3SignedFrequencies B, ξ h r *
      dispersionInversePhase (x.2.1 * r.2) (H * x.1 * h) (x.2.2 * r.1)

theorem r3_inner_square (B : ℕ) (H : ℤ) (A : Finset ℕ) (V P : Finset (ℕ × ℕ))
    (ξ : ℤ → ℕ × ℕ → ℂ) (Ψ : ℕ × ℕ → ℝ) :
    ∑ x ∈ A ×ˢ (V.filter fun v => v.1.Coprime v.2),
      Ψ x.2 * ‖r3Inner B H P ξ x‖^2 = r3SecondExponentialSquare B 1 H A V P ξ Ψ := by
  rw [sum_product]
  simp only [r3Inner, r3SecondExponentialSquare, Nat.cast_one, mul_one]

theorem r3_inner_sign (B : ℕ) (H : ℤ) (P : Finset (ℕ × ℕ))
    (ξ : ℤ → ℕ × ℕ → ℂ) (x : ℕ × ℕ × ℕ) {t : ℤ} (ht : t = 1 ∨ t = -1) :
    r3Inner B (H*t) P ξ x = r3Inner B H P (fun h r => ξ (t*h) r) x := by
  rcases ht with rfl|rfl
  · simp only [mul_one, one_mul]
  unfold r3Inner
  refine sum_congr rfl fun r _ => ?_
  let T := r3SignedFrequencies B
  have hneg : T.image (fun h : ℤ => -h) = r3SignedFrequencies B := by
    ext h
    simp only [T, r3SignedFrequencies, mem_image, mem_erase, mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      omega
    · intro hh
      exact ⟨-h, by omega, neg_neg _⟩
  have hi : Set.InjOn (fun h : ℤ => -h) ↑T := fun _ _ _ _ h => neg_injective h
  conv_lhs => rw [← hneg, sum_image hi]
  refine sum_congr rfl fun h _ => ?_
  simp only [neg_one_mul, show H*(-1)*x.1*(-h) = H*x.1*h by ring]

variable {d e : ℕ} {t : ℤ} {A Q I W : Finset ℕ} {S : Finset R3Outer}

  
theorem r3_outer_enlarge {X : ℕ} (hd : 0 < d) (he : 0 < e) (ht : t ≠ 0)
    (h : ∀ p ∈ S, R3Admissible d e t A Q I W p)
    (V : Finset (ℕ × ℕ)) (hv : ∀ p ∈ S, p.v ∈ V)
    (hx : ∀ p ∈ S, p.v.1 ≤ X)
    (Ψ : ℕ × ℕ → ℝ) (hΨ : ∀ v ∈ V, 0 ≤ Ψ v) (hm : ∀ p ∈ S, 1 ≤ Ψ p.v)
    (f : ℕ × ℕ × ℕ → ℂ) :
    (∑ p ∈ S, ‖f p.out‖^2) ≤
      (r3Tau X:ℝ) * ∑ x ∈ A ×ˢ (V.filter fun v => v.1.Coprime v.2), Ψ x.2 * ‖f x‖^2 := by
  let T := A ×ˢ (V.filter fun v => v.1.Coprime v.2)
  have hmap (p : R3Outer) (hp : p ∈ S) : p.out ∈ T :=
    mem_product.mpr ⟨(h p hp).hf, mem_filter.mpr ⟨hv _ hp, r3_outer_coprime (h _ hp)⟩⟩
  rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
  refine sum_le_sum fun x hxt => ?_
  have hxv := (mem_filter.mp (mem_product.mp hxt).2).1
  let U := S.filter fun p => p.out = x
  by_cases hu : U.Nonempty
  · obtain ⟨p,hp⟩ := hu
    obtain ⟨hp,hxp⟩ := mem_filter.mp hp
    have hc : U.card ≤ r3Tau X := by
      refine (r3_outer_fibre hd he ht h x).trans ?_
      rw [← hxp]
      exact r3Tau_bound (Nat.mul_pos (h p hp).posn (h p hp).posw) (hx p hp)
    have hm' : 1 ≤ Ψ x.2 := by rw [← hxp]; exact hm p hp
    calc
      _ = ∑ _p ∈ U, ‖f x‖^2 := sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul (Nat.cast_le.mpr hc) (le_mul_of_one_le_left (sq_nonneg _) hm')
          (sq_nonneg _) (Nat.cast_nonneg _)
  · change (∑ p ∈ U, ‖f p.out‖^2) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hu, sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hΨ _ hxv) (sq_nonneg _))

theorem r3_outer_CS {X : ℕ} (hd : 0 < d) (he : 0 < e) (ht : t = 1 ∨ t = -1)
    (h : ∀ p ∈ S, R3Admissible d e t A Q I W p)
    (hslot : ∀ p ∈ S, e = 1 ∨ p.w = 1)
    (U T : Finset ℕ) (hv : ∀ p ∈ S, p.n*p.w ∈ U ∧ p.b ∈ T)
    (hx : ∀ p ∈ S, p.n*p.w ≤ X) (Ψ : ℕ × ℕ → ℝ)
    (hΨ : ∀ v ∈ r3Congruent e U T, 0 ≤ Ψ v) (hm : ∀ p ∈ S, 1 ≤ Ψ p.v)
    (B : ℕ) (H : ℤ) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ)
    (u₀ : R3Outer → ℂ) (hu₀ : ∀ p ∈ S, ‖u₀ p‖ ≤ 1) :
    ‖∑ p ∈ S, u₀ p * r3Inner B (H*e*t) P ξ p.out‖^2 ≤
      ((A.card:ℝ) * Q.card * I.card * W.card) * ((r3Tau X:ℝ) *
        r3SecondExponentialSquare B 1 (H*e) A (r3Congruent e U T) P
          (fun h r => ξ (t*h) r) Ψ) := by
  have htv (p : R3Outer) (hp : p ∈ S) : p.v ∈ r3Congruent e U T :=
    mem_filter.mpr ⟨mem_product.mpr (hv _ hp), r3_outer_modEq (h _ hp) (hslot _ hp)⟩
  have ht' : t ≠ 0 := by rcases ht with rfl|rfl <;> decide
  let f := r3Inner B (H*e) P (fun h r => ξ (t*h) r)
  have hEn := r3_outer_enlarge hd he ht' h _ htv hx Ψ hΨ hm f
  simp only [f, r3_inner_square] at hEn
  have hsum : ‖∑ p ∈ S, u₀ p * r3Inner B (H*e*t) P ξ p.out‖ ≤
      ∑ p ∈ S, ‖f p.out‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
    rw [norm_mul, r3_inner_sign B (H*e) P ξ p.out ht]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu₀ p hp)
  have hcs : (∑ p ∈ S, ‖f p.out‖)^2 ≤ (S.card:ℝ) * ∑ p ∈ S, ‖f p.out‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun p => ‖f p.out‖)
  exact ((pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans hcs).trans
    (mul_le_mul (by exact_mod_cast r3_outer_count h) hEn
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispJoint

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {d e : ℕ} {t : ℤ} {A Q I W : Finset ℕ} {p : R3Outer}

theorem r3_outer_base (h : R3Admissible d e t A Q I W p) :
    (p.q*d).Coprime p.n ∧ (p.q*d).Coprime p.b := by
  have hm : p.b ≡ p.n [MOD p.q*d] := by
    apply Int.natCast_modEq_iff.mp
    apply Int.modEq_iff_dvd.mpr
    rw [h.eq, Nat.cast_mul, ← mul_assoc]
    exact dvd_mul_right _ _
  have hn : (p.q*d).Coprime p.n := by
    have hd := Nat.gcd_dvd_left (p.q*d) p.n
    have hv := Nat.gcd_dvd_right (p.q*d) p.n
    have hb := (hm.dvd_iff hd).mpr hv
    exact Nat.dvd_one.mp ((Nat.dvd_gcd hv hb).trans h.cop.gcd_eq_one.dvd)
  have hb : (p.q*d).Coprime p.b := by
    have hd := Nat.gcd_dvd_left (p.q*d) p.b
    have hv := Nat.gcd_dvd_right (p.q*d) p.b
    have hn := (hm.dvd_iff hd).mp hv
    exact Nat.dvd_one.mp ((Nat.dvd_gcd hn hv).trans h.cop.gcd_eq_one.dvd)
  exact ⟨hn,hb⟩

theorem r3_joint_poisson (h : R3Admissible d e t A Q I W p)
    (hd : 0 < d) (hq : 0 < p.q) (H : ℤ)
    (r : ℕ × ℕ) (hr : 0 < r.1 ∧ 0 < r.2 ∧ r.1.Coprime r.2)
    (hm : p.v.1.Coprime r.1 ∧ p.v.2.Coprime r.2)
    (G : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M) :
    let ℓ := p.q * d
    let R₂ := p.w * r.2
    ∃ μ : ℤ, (∀ v : ℤ, ((ℓ : ℤ) * r.1 ∣ v * p.n - H) ∧
        ((ℓ : ℤ) * R₂ ∣ v * p.b - H) ↔ (ℓ : ℤ) * r.1 * R₂ ∣ v - μ) ∧
    (∑' n : ℤ, G (((μ : ℝ) + (ℓ : ℝ) * r.1 * R₂ * n) / M)) =
    ∑' j : ℤ, (↑(((ℓ : ℝ) * r.1 * R₂ / M)⁻¹) : ℂ) *
      𝓕 (G : ℝ → ℂ) ((j : ℝ) / ((ℓ : ℝ) * r.1 * R₂ / M)) *
      (dispersionInversePhase (p.v.1 * r.2) (H * e * t * p.f * j) (p.v.2 * r.1) *
        crossCuspExp ((H : ℝ) * j / ((ℓ : ℝ) * r.1 * R₂ * p.n))) := by
  intro ℓ R₂
  have heq : (p.n : ℤ) - p.b = (ℓ:ℤ) * (e * (t*p.f)) := by
    rw [h.eq, show ℓ = p.q*d from rfl, Nat.cast_mul, mul_assoc]
  have hpr : p.n.Coprime r.1 ∧ p.w.Coprime r.1 := Nat.coprime_mul_iff_left.mp hm.1
  have hc : r.1.Coprime R₂ := hpr.2.symm.mul_right hr.2.2
  obtain ⟨h₁,h₂⟩ := r3_outer_base h
  obtain ⟨μ,hμ,hg⟩ := hbWide_joint_poisson H (Nat.mul_pos hq hd) hr.1
    (Nat.mul_pos h.posw hr.2.1) h.posn heq h.cop hc (h₁.mul_left hpr.1.symm)
      (h₂.mul_left (h.copw.mul_left hm.2.symm)) G hM
  refine ⟨μ, hμ, hg.trans (tsum_congr fun j => ?_)⟩
  rw [show H * j * e * (t*p.f) = H * e * t * p.f * j by ring,
    show p.v.1*r.2 = p.n*(p.w*r.2) from mul_assoc _ _ _]
  rfl

theorem r3_signed_weight {B : ℕ} {P : Finset (ℕ × ℕ)} (ht : t = 1 ∨ t = -1)
    {ξ : ℤ → ℕ × ℕ → ℂ} (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1) :
    ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ (t*h) r‖ ≤ 1 := by
  intro m hm r hr
  refine hξ _ ?_ _ hr
  rcases ht with rfl | rfl
  · rwa [one_mul]
  · simp only [r3SignedFrequencies, mem_erase, mem_Icc, neg_one_mul] at hm ⊢
    omega

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispGeom

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

def r3DispLeft (e : ℕ) [NeZero e] (σ : ℕ) (t : ℤ) (m : ℕ) : ℂ :=
  ZMod.stdAddChar (((t*m : ℤ) : ZMod e) * (σ : ZMod e)⁻¹)

theorem r3_left_norm (e : ℕ) [NeZero e] (σ : ℕ) (t : ℤ) (m : ℕ) :
    ‖r3DispLeft e σ t m‖ = 1 := (ZMod.toCircle _).norm_coe

theorem r3_left_sq (e : ℕ) [NeZero e] (σ : ℕ) (t : ℤ) (S : Finset ℕ) :
    coeffSq S (r3DispLeft e σ t) = S.card := by
  simp [coeffSq, r3_left_norm]

def r3Transformed (e σ c : ℕ) (G : 𝓢(ℝ, ℂ)) (N : ℝ) (t : ℤ) (m : ℕ) : ℂ :=
  𝓕 (G : ℝ → ℂ) (((t * m : ℤ) : ℝ) / (((e * (σ*c) : ℕ) : ℝ) / N))

def r3Norm (e ρ : ℕ) (N : ℝ) : ℂ := (N : ℂ) * (Real.sqrt ρ : ℂ) / e

private theorem r3_kloosterman_sign {q ρ : ℕ} [NeZero q] (hc : ρ.Coprime q)
    (H m n : ℕ) (s : ℤ) {t : ℤ} (ht : t = 1 ∨ t = -1) :
    kloostermanSum q ((t*m : ℤ) : ZMod q)
      (((H*(s*n) : ℤ) : ZMod q) * (ρ : ZMod q)⁻¹) =
    kloostermanSum q m ((↑(ZMod.unitOfCoprime ρ hc)⁻¹ : ZMod q) *
      (((t*s : ℤ) : ZMod q) * (↑(H*n : ℕ) : ZMod q))) := by
  let u : (ZMod q)ˣ := if t = 1 then 1 else -1
  have hu : (u : ZMod q) = (t : ZMod q) := by
    rcases ht with rfl | rfl <;> norm_num [u]
  have hρ : (↑(ZMod.unitOfCoprime ρ hc)⁻¹ : ZMod q) = (ρ : ZMod q)⁻¹ := rfl
  rw [hρ, Int.cast_mul, Int.cast_natCast, ← hu, ← kloostermanSum_transfer_unit, hu]
  congr 1
  push_cast
  ring

theorem r3_geom_term {e σ c ρ : ℕ} [NeZero e] (hp : 0 < ρ) (hq : 0 < σ*c)
    (hc : ρ.Coprime (σ*c)) (H m n : ℕ) (s : ℤ) {t : ℤ} (ht : t = 1 ∨ t = -1)
    (G : 𝓢(ℝ, ℂ)) (N : ℝ) :
    r3Dual e σ c ρ H (s*n) G N (t*m) =
      r3Norm e ρ N * r3DispLeft e σ t m *
        (r3Transformed e σ c G N t m * geomTerm ρ σ c (t*s) (fun _ => 1) m (H*n)) := by
  let : NeZero (σ*c) := ⟨hq.ne'⟩
  have hq' : ((σ*c : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have he' : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne e)
  have hρ' : (Real.sqrt ρ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hp : (0:ℝ) < ρ)).ne'
  rw [r3Dual, dite_eq_left hq, geomTerm, dite_eq_left (And.intro hc hq.ne')]
  simp only [r3Norm, r3DispLeft, r3Transformed, r3_kloosterman_sign hc H m n s ht, one_mul,
    inv_div, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [Nat.cast_mul e (σ*c)]
  field_simp

theorem r3_geom_reindex (e ρ σ c H n m : ℕ) (s t : ℤ) :
    geomTerm ρ σ (e*c) (t*s) (fun _ => 1) m (H*n) =
      geomTerm ρ (e*σ) c (t*s) (fun _ => 1) m (H*n) := by
  let g (d : ℕ) :=
    if h : ρ.Coprime d ∧ d ≠ 0 then
      letI : NeZero d := ⟨h.2⟩
      kloostermanSum d m ((↑(ZMod.unitOfCoprime ρ h.1)⁻¹ : ZMod d) *
        (((t*s : ℤ) : ZMod d) * (↑(H*n : ℕ) : ZMod d))) / ((d : ℝ) * Real.sqrt ρ : ℝ)
    else 0
  simp only [geomTerm, one_mul]
  exact congrArg g (show σ*(e*c) = e*σ*c by ring)

def r3Divided (U : Finset ℕ) (e : ℕ) :=
  (U.filter (fun c => e ∣ c)).image (fun c => c / e)

theorem r3_prime_subtract {e : ℕ} (he : Nat.Prime e) (U : Finset ℕ) (f : ℕ → ℂ) :
    (∑ c ∈ U.filter (fun c => e.Coprime c), f c) =
      (∑ c ∈ U, f c) - (∑ c ∈ r3Divided U e, f (e*c)) := by
  let V := U.filter (fun c => e ∣ c)
  have hdiv (c : ℕ) (hc : c ∈ V) : e * (c / e) = c :=
    Nat.mul_div_cancel' (mem_filter.mp hc).2
  have hi : Set.InjOn (fun c => c / e) ↑V := by
    intro c hc d hd h
    exact (hdiv c hc).symm.trans ((congrArg (e * ·) h).trans (hdiv d hd))
  rw [r3Divided, sum_image hi]
  have heq : U.filter (fun c => e.Coprime c) = U.filter (fun c => ¬e ∣ c) := by
    ext c
    simp only [mem_filter, he.coprime_iff_not_dvd]
  rw [heq, eq_sub_iff_add_eq, add_comm]
  refine Eq.trans (congrArg (· + _) (sum_congr (s₂ := V) rfl
    (fun c hc => congrArg f (hdiv c hc)))) ?_
  exact sum_filter_add_sum_filter_not U (fun c => e ∣ c) f

 
 
def r3Entry (ρ σ : ℕ) (s t : ℤ) (H : ℕ) (U : Finset ℕ)
    (w : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  ∑ c ∈ U, w m c * geomTerm ρ σ c (t*s) (fun _ => 1) m (H*n)

theorem r3_entry_tsum (ρ σ : ℕ) (s t : ℤ) (H : ℕ) (U : Finset ℕ)
    (w : ℕ → ℕ → ℂ) (m n : ℕ) :
    r3Entry ρ σ s t H U w m n =
      ∑' c, (if c ∈ U then w m c else 0) * geomTerm ρ σ c (t*s) (fun _ => 1) m (H*n) := by
  rw [tsum_eq_sum (s := U) (fun c hc => by simp [hc])]
  exact sum_congr rfl fun c hc => by rw [ite_eq_left hc]

theorem r3_entry_prime {e : ℕ} (he : Nat.Prime e) (ρ σ : ℕ) (s t : ℤ) (H : ℕ)
    (U : Finset ℕ) (w : ℕ → ℕ → ℂ) (m n : ℕ) :
    r3Entry ρ σ s t H (U.filter (fun c => e.Coprime c)) w m n =
      r3Entry ρ σ s t H U w m n -
      r3Entry ρ (e*σ) s t H (r3Divided U e) (fun j c => w j (e*c)) m n := by
  unfold r3Entry
  rw [r3_prime_subtract he]
  simp only [r3_geom_reindex]

def r3GeoWeight (e σ : ℕ) (a : ℕ → ℝ) (G : 𝓢(ℝ, ℂ)) (N : ℝ)
    (t : ℤ) (m c : ℕ) : ℂ :=
  (a c : ℂ) * r3Transformed e σ c G N t m

theorem r3_entry_dual {e ρ σ : ℕ} [NeZero e] (hρ : 0 < ρ) (hσ : 0 < σ)
    (s : ℤ) {t : ℤ} (ht : t = 1 ∨ t = -1) (H : ℕ)
    (U : Finset ℕ) (hu : ∀ c ∈ U, 0 < c) (a : ℕ → ℝ) (G : 𝓢(ℝ, ℂ)) (N : ℝ)
    (m n : ℕ) :
    (∑ c ∈ U.filter (fun c => ρ.Coprime (σ*c)),
      (a c : ℂ) * r3Dual e σ c ρ H (s*n) G N (t*m)) =
      r3Norm e ρ N * r3DispLeft e σ t m *
        r3Entry ρ σ s t H U (r3GeoWeight e σ a G N t) m n := by
  rw [sum_filter, r3Entry, mul_sum]
  apply sum_congr rfl
  intro c hc
  by_cases hcop : ρ.Coprime (σ*c)
  · rw [ite_eq_left hcop, r3_geom_term hρ (Nat.mul_pos hσ (hu c hc)) hcop H m n s ht]
    unfold r3GeoWeight
    ring
  · have h : ¬(ρ.Coprime (σ*c) ∧ σ*c ≠ 0) := fun a => hcop a.1
    rw [ite_eq_right hcop, geomTerm, dite_eq_right h, mul_zero, mul_zero]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispRows

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

def r3GeoBox (ρ σ : ℕ) (s t : ℤ) (H : ℕ) (U S T : Finset ℕ)
    (w : ℕ → ℕ → ℂ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ S, ∑ n ∈ T, a m * star (b n) * r3Entry ρ σ s t H U w m n

theorem r3_box_tsum (ρ σ : ℕ) (s t : ℤ) (H : ℕ) (U S T : Finset ℕ)
    (w : ℕ → ℕ → ℂ) (a b : ℕ → ℂ) (hw : ∀ m ∈ S, ∀ c ∉ U, w m c = 0) :
    r3GeoBox ρ σ s t H U S T w a b =
      ∑ m ∈ S, ∑ n ∈ T, a m * star (b n) *
        ∑' c, w m c * geomTerm ρ σ c (t*s) (fun _ => 1) m (H*n) := by
  refine sum_congr rfl fun m hm => sum_congr rfl fun n _ => ?_
  rw [r3_entry_tsum]
  refine congrArg (_ * ·) (tsum_congr fun c => ?_)
  by_cases hc : c ∈ U
  · rw [ite_eq_left hc]
  · rw [ite_eq_right hc, hw m hm c hc]

theorem r3_box_prime {e : ℕ} (he : Nat.Prime e) (ρ σ : ℕ) (s t : ℤ) (H : ℕ)
    (U S T : Finset ℕ) (w : ℕ → ℕ → ℂ) (a b : ℕ → ℂ) :
    r3GeoBox ρ σ s t H (U.filter (fun c => e.Coprime c)) S T w a b =
      r3GeoBox ρ σ s t H U S T w a b -
      r3GeoBox ρ (e*σ) s t H (r3Divided U e) S T (fun j c => w j (e*c)) a b := by
  simp only [r3GeoBox, r3_entry_prime he, mul_sub, sum_sub_distrib]

def r3Band (t : ℤ) (S : Finset ℕ) (f : ℤ → ℂ) : ℂ := ∑ m ∈ S, f (t * m)

def r3DispRight (β : ℕ × ℕ × ℕ → ℂ) (p : ℕ × ℕ) (n : ℕ) := star (β (n,p))

theorem r3_dual_box {e ρ σ : ℕ} [NeZero e] (hρ : 0 < ρ) (hσ : 0 < σ)
    (s : ℤ) {t : ℤ} (ht : t = 1 ∨ t = -1) (H : ℕ)
    (U S T : Finset ℕ) (hu : ∀ c ∈ U, 0 < c) (a : ℕ → ℝ) (G : 𝓢(ℝ, ℂ)) (N : ℝ)
    (β : ℕ × ℕ × ℕ → ℂ) :
    (∑ n ∈ T, β (n,ρ,σ) * r3Mode e H s U a G N (n,ρ,σ) (r3Band t S)) =
      r3Norm e ρ N * r3GeoBox ρ σ s t H U S T (r3GeoWeight e σ a G N t)
        (r3DispLeft e σ t) (r3DispRight β (ρ,σ)) := by
  rw [r3GeoBox, sum_comm (s := S) (t := T), mul_sum]
  refine sum_congr rfl fun n _ => ?_
  unfold r3Mode r3Band
  simp only [mul_sum]
  rw [sum_comm (t := S)]
  refine sum_congr rfl fun m _ => ?_
  rw [← mul_sum, r3_entry_dual hρ hσ s ht H U hu a G N m n]
  simp only [r3DispRight, star_star]
  ring

def r3Rows (J : Finset (ℕ × ℕ × ℕ)) := J.image Prod.snd

def r3Heights (J : Finset (ℕ × ℕ × ℕ)) (p : ℕ × ℕ) :=
  (J.filter (fun j => j.2 = p)).image Prod.fst

theorem r3_row_sum {M : Type*} [AddCommMonoid M] (J : Finset (ℕ × ℕ × ℕ))
    (f : ℕ × ℕ × ℕ → M) :
    ∑ j ∈ J, f j = ∑ p ∈ r3Rows J, ∑ n ∈ r3Heights J p, f (n,p) := by
  rw [← sum_fiberwise_of_maps_to (g := Prod.snd) (t := r3Rows J)
    (fun j hj => mem_image_of_mem _ hj)]
  refine sum_congr rfl fun p _ => ?_
  have hi : Set.InjOn (Prod.fst : ℕ × ℕ × ℕ → ℕ) ↑(J.filter (fun j => j.2 = p)) := by
    intro i hi j hj h
    exact Prod.ext h ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  rw [r3Heights, sum_image hi]
  exact sum_congr rfl (fun j hj => congrArg f (Prod.ext rfl (mem_filter.mp hj).2))

theorem r3_row_energy (J : Finset (ℕ × ℕ × ℕ)) (β : ℕ × ℕ × ℕ → ℂ) :
    ∑ p ∈ r3Rows J, coeffSq (r3Heights J p) (r3DispRight β p) = ∑ j ∈ J, ‖β j‖^2 := by
  rw [r3_row_sum]
  simp only [coeffSq, r3DispRight, norm_star]

  
theorem r3_rows {e : ℕ} [NeZero e] (s : ℤ) {t : ℤ} (ht : t = 1 ∨ t = -1) (H : ℕ)
    (U S : Finset ℕ) (hu : ∀ c ∈ U, 0 < c) (a : ℕ → ℝ) (G : 𝓢(ℝ, ℂ)) (N : ℝ)
    (J : Finset (ℕ × ℕ × ℕ)) (β : ℕ × ℕ × ℕ → ℂ)
    (hp : ∀ p ∈ r3Rows J, 0 < p.1 ∧ 0 < p.2) :
    (∑ j ∈ J, β j * r3Mode e H s U a G N j (r3Band t S)) =
      ∑ p ∈ r3Rows J, r3Norm e p.1 N *
        r3GeoBox p.1 p.2 s t H U S (r3Heights J p) (r3GeoWeight e p.2 a G N t)
          (r3DispLeft e p.2 t) (r3DispRight β p) := by
  rw [r3_row_sum]
  exact sum_congr rfl fun p h => r3_dual_box (hp _ h).1 (hp _ h).2 s ht H U S _ hu a G N β

theorem r3_divided_support {e : ℕ} (he : 0 < e) {U : Finset ℕ} (c : ℕ) :
    c ∈ r3Divided U e ↔ e*c ∈ U := by
  constructor
  · intro h
    obtain ⟨d, hd, rfl⟩ := mem_image.mp h
    rw [Nat.mul_div_cancel' (mem_filter.mp hd).2]
    exact (mem_filter.mp hd).1
  · intro h
    exact mem_image.mpr ⟨e*c, mem_filter.mpr ⟨h, dvd_mul_right _ _⟩, Nat.mul_div_cancel_left c he⟩

theorem r3_weight_shift (e σ : ℕ) (a : ℕ → ℝ) (G : 𝓢(ℝ, ℂ)) (N : ℝ)
    (t : ℤ) (m c : ℕ) :
    r3GeoWeight e σ a G N t m (e*c) =
      r3GeoWeight e (e*σ) (fun x => a (e*x)) G N t m c := by
  unfold r3GeoWeight r3Transformed
  rw [show σ*(e*c) = e*σ*c by ring]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispTail

-/
section
open Finset
open scoped FourierTransform SchwartzMap

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

private theorem r3_summable_int_inv_abs_sq :
    Summable (fun m : ℤ => (|(m : ℝ)| ^ (2 : ℕ))⁻¹) := by
  convert Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2) using 1
  ext m
  rw [show (-2 : ℝ) = -(2 : ℝ) by rfl, Real.rpow_neg (abs_nonneg _)]
  norm_cast

 

 
theorem norm_r3Completion_tail_le (g : 𝓢(ℝ, ℂ)) (k : ℕ) {L A B Y : ℝ}
    (hL : 0 < L) (hA : 0 < A) (hB : 0 ≤ B) (hY : A * L ≤ Y) (W : ℤ → ℂ) (hW : ∀ m, ‖W m‖ ≤ B) :
    ‖∑' m : ℤ, if Y < |(m : ℝ)| then
      (↑L⁻¹ : ℂ) * 𝓕 (g : ℝ → ℂ) ((m : ℝ) / L) * W m else 0‖ ≤
      (B * SchwartzMap.seminorm ℝ (k + 2) 0 (𝓕 g) * L / A ^ k) *
        ∑' m : ℤ, (|(m : ℝ)| ^ (2 : ℕ))⁻¹ := by
  let C := SchwartzMap.seminorm ℝ (k + 2) 0 (𝓕 g)
  let K := B * C * L / A ^ k
  let F (m : ℤ) := if Y < |(m : ℝ)| then
      (↑L⁻¹ : ℂ) * 𝓕 (g : ℝ → ℂ) ((m : ℝ) / L) * W m else 0
  let G (m : ℤ) := K * (|(m : ℝ)| ^ (2 : ℕ))⁻¹
  have hC : 0 ≤ C := apply_nonneg _ _
  have hK : 0 ≤ K := by positivity
  have hG := r3_summable_int_inv_abs_sq.mul_left K
  have hbound (m : ℤ) : ‖F m‖ ≤ G m := by
    dsimp only [F, G]
    by_cases hm : Y < |(m : ℝ)|
    · rw [ite_eq_left hm, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hL)]
      have hm₀ : 0 < |(m : ℝ)| := (mul_pos hA hL).trans (hY.trans_lt hm)
      let x := |(m : ℝ)| / L
      have hx : A < x := (lt_div_iff₀ hL).2 (hY.trans_lt hm)
      have hx₀ : 0 < x := hA.trans hx
      have hg₀ : x ^ (k + 2) * ‖𝓕 (g : ℝ → ℂ) ((m : ℝ) / L)‖ ≤ C := by
        simpa only [C, x, SchwartzMap.fourier_coe, Real.norm_eq_abs, abs_div, abs_of_pos hL] using
          SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 g) (k + 2) ((m : ℝ) / L)
      have hg : ‖𝓕 (g : ℝ → ℂ) ((m : ℝ) / L)‖ ≤ C / (A ^ k * x ^ 2) := by
        apply (le_div_iff₀ (by positivity)).2
        calc
          _ = (A ^ k * x ^ 2) * ‖𝓕 (g : ℝ → ℂ) ((m : ℝ) / L)‖ := by ring
          _ ≤ x ^ (k + 2) * ‖𝓕 (g : ℝ → ℂ) ((m : ℝ) / L)‖ := by
            rw [pow_add]
            gcongr
          _ ≤ C := hg₀
      calc
        _ ≤ L⁻¹ * (C / (A ^ k * x ^ 2)) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left hg (by positivity)) (hW m)
            (norm_nonneg _) (by positivity)
        _ = _ := by dsimp only [K, x]; field_simp
    · rw [ite_eq_right hm, norm_zero]
      positivity
  have hF : Summable (fun m : ℤ => ‖F m‖) :=
    hG.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  refine (norm_tsum_le_tsum_norm hF).trans ?_
  rw [← tsum_mul_left]
  exact hF.tsum_le_tsum hbound hG

 
 
theorem norm_r3Completion_truncation_le (g : 𝓢(ℝ, ℂ)) (k : ℕ) {L A B Y : ℝ}
    (hL : 0 < L) (hA : 0 < A) (hB : 0 ≤ B) (hY : A * L ≤ Y) (W : ℤ → ℂ) (hW : ∀ m, ‖W m‖ ≤ B) :
    let F (m : ℤ) := (↑L⁻¹ : ℂ) * 𝓕 (g : ℝ → ℂ) ((m : ℝ) / L) * W m
    ‖(∑' m : ℤ, F m) - ∑ m ∈ Icc (-⌊Y⌋) ⌊Y⌋, F m‖ ≤
      (B * SchwartzMap.seminorm ℝ (k + 2) 0 (𝓕 g) * L / A ^ k) *
        ∑' m : ℤ, (|(m : ℝ)| ^ (2 : ℕ))⁻¹ := by
  let P (m : ℤ) := (↑L⁻¹ : ℂ) * 𝓕 (g : ℝ → ℂ) ((m : ℝ) / L)
  let F (m : ℤ) := P m * W m
  let S := Icc (-⌊Y⌋) ⌊Y⌋
  let T (m : ℤ) := if Y < |(m : ℝ)| then F m else 0
  let I (m : ℤ) := if m ∈ S then F m else 0
  have hmem (m : ℤ) : m ∈ S ↔ |(m : ℝ)| ≤ Y := by
    change m ∈ Icc (-⌊Y⌋) ⌊Y⌋ ↔ |(m : ℝ)| ≤ Y
    rw [mem_Icc, abs_le]
    constructor
    · rintro ⟨hl, hu⟩
      have hl' : -m ≤ ⌊Y⌋ := by omega
      have hl'' := Int.le_floor.mp hl'
      rw [Int.cast_neg] at hl''
      exact ⟨by linarith, Int.le_floor.mp hu⟩
    · rintro ⟨hl, hu⟩
      have hl' : ((-m : ℤ) : ℝ) ≤ Y := by rw [Int.cast_neg]; linarith
      have hl'' := Int.le_floor.mpr hl'
      exact ⟨by omega, Int.le_floor.mpr hu⟩
  have hsumF : Summable (fun m => ‖F m‖) := by
    have hb := (summable_schwartz_fourier_scaled g hL).norm.mul_right B
    exact hb.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => by
      rw [show ‖F m‖ = ‖P m‖ * ‖W m‖ by exact norm_mul _ _]
      exact mul_le_mul_of_nonneg_left (hW m) (norm_nonneg _))
  have hsumT : Summable T := by
    apply Summable.of_norm
    refine hsumF.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    by_cases hm : Y < |(m : ℝ)| <;> simp [T, hm]
  have hI (m : ℤ) (hm : m ∉ S) : I m = 0 := by simp [I, hm]
  have hsumI : Summable I := summable_of_ne_finset_zero hI
  have htotal : (∑' m, F m) = (∑ m ∈ S, F m) + ∑' m, T m := by
    have hsplit (m : ℤ) : F m = I m + T m := by
      by_cases hm : m ∈ S
      · have hh := (hmem m).mp hm
        simp [I, T, hm, not_lt_of_ge hh]
      · have hh := not_le.mp ((hmem m).not.mp hm)
        simp [I, T, hm, hh]
    rw [tsum_congr hsplit, hsumI.tsum_add hsumT, tsum_eq_sum hI]
    congr 1
    exact sum_congr rfl fun m hm => by simp [I, hm]
  change ‖(∑' m, F m) - ∑ m ∈ S, F m‖ ≤ _
  rw [htotal, add_sub_cancel_left]
  exact norm_r3Completion_tail_le g k hL hA hB hY W hW

 
 
theorem r3_pair_bands (f : ℤ → ℂ) {Y : ℝ} (hy : 0 ≤ Y) :
    (∑ m ∈ Icc (-⌊Y⌋) ⌊Y⌋, f m) =
      f 0 + (r3Band 1 (Icc 1 ⌊Y⌋₊) f + r3Band (-1) (Icc 1 ⌊Y⌋₊) f) := by
  let S := Icc 1 ⌊Y⌋₊
  let p (m : ℕ) := (1 : ℤ)*m
  let n (m : ℕ) := (-1 : ℤ)*m
  have hf : (⌊Y⌋₊ : ℤ) = ⌊Y⌋ := Int.natCast_floor_eq_floor hy
  have hp : Function.Injective p := by intro a b h; simpa [p] using h
  have hn : Function.Injective n := by intro a b h; simpa [n] using h
  have hd : Disjoint (S.image p) (S.image n) := by
    refine disjoint_left.mpr fun m hm hm' => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
    obtain ⟨y, hy, heq⟩ := mem_image.mp hm'
    simp only [S, mem_Icc, p, n, one_mul, neg_one_mul] at hx hy heq
    omega
  have hz : (0:ℤ) ∉ (S.image p ∪ S.image n) := by
    simp only [mem_union, mem_image, S, p, n, mem_Icc, one_mul, neg_one_mul]
    rintro (⟨x,hx,h⟩|⟨y,hy,h⟩) <;> omega
  have heq : Icc (-⌊Y⌋) ⌊Y⌋ = insert (0:ℤ) (S.image p ∪ S.image n) := by
    ext m
    simp only [mem_insert, mem_union, mem_image, S, p, n, mem_Icc, one_mul, neg_one_mul]
    constructor
    · intro h
      rcases lt_trichotomy m 0 with h₀|h₀|h₀
      · exact Or.inr (Or.inr ⟨(-m).toNat, by omega, by omega⟩)
      · exact Or.inl h₀
      · exact Or.inr (Or.inl ⟨m.toNat, by omega, by omega⟩)
    · rintro (h|⟨x,hx,h⟩|⟨y,hy,h⟩) <;> omega
  rw [heq, sum_insert hz, sum_union hd, sum_image hp.injOn, sum_image hn.injOn]
  rfl

def r3TailCost (G : 𝓢(ℝ, ℂ)) (k : ℕ) (B L A : ℝ) : ℝ :=
  (B * SchwartzMap.seminorm ℝ (k + 2) 0 (𝓕 G) * L / A ^ k) *
        ∑' m : ℤ, (|(m : ℝ)| ^ (2 : ℕ))⁻¹

theorem r3_tail {e σ c ρ : ℕ} [NeZero e] (hp : 0 < σ*c)
    (H y : ℤ) (G : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 < N) (k : ℕ) {A Y : ℝ} (ha : 0 < A)
    (hy : A * (((e * (σ*c) : ℕ) : ℝ) / N) ≤ Y) :
    let F := r3Dual e σ c ρ H y G N
    ‖r3Nonzero F - (r3Band 1 (Icc 1 ⌊Y⌋₊) F + r3Band (-1) (Icc 1 ⌊Y⌋₊) F)‖ ≤
      r3TailCost G k ((σ*c:ℕ):ℝ) (((e*(σ*c):ℕ):ℝ)/N) A := by
  intro F
  let : NeZero (σ*c) := ⟨hp.ne'⟩
  let L := ((e * (σ*c) : ℕ) : ℝ) / N
  have hl : 0 < L := div_pos (by exact_mod_cast Nat.mul_pos (NeZero.pos e) hp) hN
  have hh := (mul_pos ha hl).le.trans hy
  let W (j : ℤ) := ZMod.stdAddChar ((j : ZMod e) * (σ : ZMod e)⁻¹) *
    kloostermanSum (σ*c) (j : ZMod (σ*c)) (((H*y : ℤ) : ZMod (σ*c)) *
      (ρ : ZMod (σ*c))⁻¹)
  have hw (j : ℤ) : ‖W j‖ ≤ ((σ*c:ℕ):ℝ) := by
    have hz {q : ℕ} [NeZero q] (z : ZMod q) : ‖ZMod.stdAddChar z‖ = 1 :=
      (ZMod.toCircle _).norm_coe
    rw [show W j = ZMod.stdAddChar ((j : ZMod e) * (σ : ZMod e)⁻¹) * kloostermanSum (σ*c) (j : ZMod (σ*c)) (((H*y : ℤ) : ZMod (σ*c)) * (ρ : ZMod (σ*c))⁻¹) from rfl, norm_mul, hz, one_mul]
    unfold kloostermanSum
    refine (norm_sum_le _ _).trans ?_
    simp only [hz, sum_const, card_univ, nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient]
    exact Nat.cast_le.mpr (Nat.totient_le _)
  have h : ‖(∑' j, F j) - ∑ j ∈ Icc (-⌊Y⌋) ⌊Y⌋, F j‖ ≤
      r3TailCost G k ((σ*c:ℕ):ℝ) L A := by
    simpa only [F, r3Dual, dite_eq_left hp, W, L, r3TailCost] using
      norm_r3Completion_truncation_le G k hl ha (Nat.cast_nonneg _) hy W hw
  have hsum : Summable F := r3_summable e σ c ρ H y G hN
  rw [hsum.tsum_eq_add_tsum_ite 0, r3_pair_bands F hh, add_sub_add_left_eq_sub] at h
  exact h

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispFirst

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

 
 
theorem r5_lattice {q : ℤ} (hq : q ≠ 0) (μ : ℤ) (T : Finset ℕ)
    (g : ℤ → ℂ) (hg : ∀ m : ℤ, g m ≠ 0 → ∃ b ∈ T, m = b) :
    (∑ m ∈ T.filter (fun m : ℕ => q ∣ (m : ℤ) - μ), g m) =
      ∑' j : ℤ, g (μ + q*j) := by
  let S := T.filter (fun m : ℕ => q ∣ (m : ℤ) - μ)
  let f (m : ℕ) := ((m:ℤ)-μ)/q
  let L (j : ℤ) := μ+q*j
  have hL (m : ℕ) (hm : m ∈ S) : (m:ℤ) = L (f m) := by
    unfold f L
    rw [Int.mul_ediv_cancel' (mem_filter.mp hm).2]
    ring
  have hi : Set.InjOn f ↑S := by
    intro b hb c hc heq
    exact Int.ofNat_inj.mp ((hL b hb).trans ((congrArg L heq).trans (hL c hc).symm))
  have hzero (j : ℤ) (hj : j ∉ S.image f) : g (L j) = 0 := by
    by_contra hn
    obtain ⟨m, hm, h⟩ := hg _ hn
    have heq : (m:ℤ) - μ = q*j := by rw [← h]; unfold L; ring
    have hS : m ∈ S := mem_filter.mpr ⟨hm, j, heq⟩
    exact hj (mem_image.mpr ⟨m,hS,by unfold f; rw [heq, Int.mul_ediv_cancel_left _ hq]⟩)
  rw [tsum_eq_sum (s := S.image f) hzero, sum_image hi]
  exact sum_congr rfl fun m hm => congrArg g (hL m hm)

  
def r5Sharp (H d e : ℕ) (he : 0 < e) (T : Finset ℕ) (G : 𝓢(ℝ, ℂ)) (M : ℝ)
    (p : R3Outer) (r : ℕ × ℕ) : ℂ :=
  ∑ m ∈ T, G ((m:ℝ)/M) *
    (hbDispSharp H ⟨e,p.q,d,m,he⟩ p.n r.1 *
      star (hbDispSharp H ⟨e,p.q,d,m,he⟩ p.b (p.w*r.2)))

def r5Length (d : ℕ) (M : ℝ) (p : R3Outer) (r : ℕ × ℕ) : ℝ :=
  ((p.q*d:ℕ):ℝ) * r.1 * ((p.w*r.2:ℕ):ℝ) / M

def r5Phase (H d e : ℕ) (t : ℤ) (p : R3Outer) (r : ℕ × ℕ) (j : ℤ) : ℂ :=
  dispersionInversePhase (p.v.1 * r.2) ((H:ℤ)*e*t*p.f*j) (p.v.2*r.1) *
    crossCuspExp ((H:ℝ)*j / (((p.q*d:ℕ):ℝ)*r.1*((p.w*r.2:ℕ):ℝ)*p.n))

def r5First (H d e : ℕ) (t : ℤ) (G : 𝓢(ℝ, ℂ)) (M : ℝ)
    (p : R3Outer) (r : ℕ × ℕ) (j : ℤ) : ℂ :=
  let L := r5Length d M p r
  (↑L⁻¹ : ℂ) * 𝓕 (G : ℝ → ℂ) ((j:ℝ)/L) * r5Phase H d e t p r j

theorem r5_sharp_joint {d e : ℕ} {t : ℤ} {A Q I W : Finset ℕ} {p : R3Outer}
    (h : R3Admissible d e t A Q I W p) (hd : 0 < d) (he : 0 < e) (hq : 0 < p.q)
    (H : ℕ) (r : ℕ × ℕ) (hr : 0 < r.1 ∧ 0 < r.2 ∧ r.1.Coprime r.2)
    (hm : p.v.1.Coprime r.1 ∧ p.v.2.Coprime r.2)
    (G : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M) (T : Finset ℕ)
    (hg : ∀ m : ℤ, G ((m:ℝ)/M) ≠ 0 → ∃ b ∈ T, m = b) :
    r5Sharp H d e he T G M p r = ∑' j, r5First H d e t G M p r j := by
  let ℓ := p.q*d
  let R₂ := p.w*r.2
  let q : ℤ := (ℓ:ℤ)*r.1*R₂
  have hℓ : 0 < ℓ := Nat.mul_pos hq hd
  have h₂ : 0 < R₂ := Nat.mul_pos h.posw hr.2.1
  have h₁ := hr.1
  have hq' : q ≠ 0 := by unfold q; positivity
  obtain ⟨μ,hμ,hg'⟩ := r3_joint_poisson h hd hq H r hr hm G hM
  have hlat := r5_lattice hq' μ T (fun m => G ((m:ℝ)/M)) hg
  simp only [Int.cast_natCast] at hlat
  have hsharp : r5Sharp H d e he T G M p r =
      ∑ m ∈ T.filter (fun m : ℕ => q ∣ (m:ℤ) - μ), G ((m:ℝ)/M) := by
    rw [r5Sharp, sum_filter]
    apply sum_congr rfl
    intro m _
    have hmod : q ∣ (m:ℤ) - μ ↔
        m*p.n % (p.q*d*r.1) = H % (p.q*d*r.1) ∧
        m*p.b % (p.q*d*(p.w*r.2)) = H % (p.q*d*(p.w*r.2)) := by
      refine (hμ m).symm.trans ?_
      change _ ↔ m*p.n ≡ H [MOD ℓ*r.1] ∧ m*p.b ≡ H [MOD ℓ*R₂]
      have hu (x a : ℕ) : x ≡ H [MOD a] ↔ (a:ℤ) ∣ (x:ℤ) - H := by
        exact (show x ≡ H [MOD a] ↔ H ≡ x [MOD a] from eq_comm).trans Nat.modEq_iff_dvd
      rw [hu, hu]
      simp only [ℓ, R₂, Nat.cast_mul]
    simp only [hbDispSharp, hmod]
    split_ifs <;> simp_all only [and_self, and_false, false_and, star_one, star_zero, mul_zero,
      mul_one]
  rw [hsharp, hlat]
  refine Eq.trans ?_ hg'
  apply tsum_congr
  intro n
  simp only [q, ℓ, R₂, Int.cast_add, Int.cast_mul, Int.cast_natCast, mul_assoc]

theorem r5_phase_norm (H d e : ℕ) (t : ℤ) (p : R3Outer) (r : ℕ × ℕ) (j : ℤ) :
    ‖r5Phase H d e t p r j‖ = 1 := by
  rw [r5Phase, norm_mul, r3_norm_phase, one_mul]
  have hn (x : ℝ) : ‖crossCuspExp x‖ = 1 := by
    rw [crossCuspExp, show 2 * ↑Real.pi * Complex.I * (x:ℂ) =
        (↑(2*Real.pi*x) : ℂ)*Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  exact hn _

def r5Zero (d : ℕ) (G : 𝓢(ℝ, ℂ)) (M : ℝ) (p : R3Outer) (r : ℕ × ℕ) :=
  ((M / (((p.q*d:ℕ):ℝ)*r.1*((p.w*r.2:ℕ):ℝ)) : ℝ) : ℂ) * 𝓕 (G : ℝ → ℂ) 0

theorem r5_first_zero (H d e : ℕ) (t : ℤ) (G : 𝓢(ℝ, ℂ)) (M : ℝ)
    (p : R3Outer) (r : ℕ × ℕ) :
    r5First H d e t G M p r 0 = r5Zero d G M p r := by
  have h0 (q x : ℕ) : dispersionInversePhase q 0 x = 1 := by
    by_cases h : q = 0
    · simp [h,dispersionInversePhase]
    · let : NeZero q := ⟨h⟩
      rw [dispersionInversePhase_of_neZero, Int.cast_zero, zero_mul, AddChar.map_zero_eq_one]
  simp only [r5First, r5Zero, r5Phase, r5Length, Int.cast_zero, mul_zero, zero_div, h0,
    crossCuspExp, Complex.ofReal_zero, Complex.exp_zero, mul_one, inv_div]

 
 
theorem r5_first_trunc {d e : ℕ} {t : ℤ} {A Q I W : Finset ℕ} {p : R3Outer}
    (h : R3Admissible d e t A Q I W p) (hd : 0 < d) (he : 0 < e) (hq : 0 < p.q)
    (H : ℕ) (r : ℕ × ℕ) (hr : 0 < r.1 ∧ 0 < r.2 ∧ r.1.Coprime r.2)
    (hm : p.v.1.Coprime r.1 ∧ p.v.2.Coprime r.2)
    (G : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M) (T : Finset ℕ)
    (hg : ∀ m : ℤ, G ((m:ℝ)/M) ≠ 0 → ∃ b ∈ T, m = b)
    (B k : ℕ) {Z : ℝ} (hz : 0 < Z) (hb : Z * r5Length d M p r ≤ B) :
    ‖r5Sharp H d e he T G M p r - (r5Zero d G M p r +
      ∑ j ∈ r3SignedFrequencies B, r5First H d e t G M p r j)‖ ≤
      r3TailCost G k 1 (r5Length d M p r) Z := by
  have h₁ := hr.1
  have h₂ := hr.2.1
  have hw := h.posw
  have hL : 0 < r5Length d M p r := by unfold r5Length; positivity
  have hh := norm_r3Completion_truncation_le G k hL hz zero_le_one hb
    (r5Phase H d e t p r) (fun j => (r5_phase_norm _ _ _ _ _ _ j).le)
  have hzero : (0:ℤ) ∈ Icc (-(B:ℤ)) B := by simp
  rw [r5_sharp_joint h hd he hq H r hr hm G hM T hg, ← r5_first_zero H d e t,
    r3SignedFrequencies, add_sum_erase _ _ hzero]
  simpa only [Int.floor_natCast, r5First, r3TailCost] using hh

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispPairs

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_sharp_compatible {H m ℓ n b r r' : ℕ} (hH : H.Coprime ℓ)
    (h₁ : m*n ≡ H [MOD ℓ*r]) (h₂ : m*b ≡ H [MOD ℓ*r']) :
    n ≡ b [MOD ℓ] := by
  have h := h₁.of_dvd (dvd_mul_right ℓ r)
  have hc : (m*n).Coprime ℓ := h.gcd_eq.trans hH.gcd_eq_one
  have hv := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_mul_iff_left.mp hc).1.symm.gcd_eq_one
    (h.trans (h₂.of_dvd (dvd_mul_right ℓ r')).symm)
  exact hv

structure R5Pair where
  q : ℕ
  n : ℕ
  b : ℕ
  w : ℕ
  deriving DecidableEq

def R5Pair.frequency (d e : ℕ) (u : R5Pair) : ℤ :=
  ((u.n:ℤ)-u.b) / ((u.q*d*e:ℕ):ℤ)

def R5Pair.outer (d e : ℕ) (u : R5Pair) : R3Outer :=
  ⟨(u.frequency d e).natAbs, u.q, u.n, u.b, u.w⟩

def R5Pair.sign (d e : ℕ) (u : R5Pair) : ℤ :=
  if u.frequency d e < 0 then -1 else 1

structure R5Original (d e N : ℕ) (Q I W : Finset ℕ) (u : R5Pair) : Prop where
  hq : u.q ∈ Q
  hn : u.n ∈ I
  hw : u.w ∈ W
  posq : 0 < u.q
  posn : 1 < u.n
  posw : 0 < u.w
  capn : u.n ≤ N
  capb : u.b ≤ N
  cop : u.n.Coprime u.b
  copw : u.w.Coprime u.b
  aux : (u.q*d).Coprime e
  same : u.n ≡ u.b [MOD e]

variable {d e N : ℕ} {Q I W : Finset ℕ} {u : R5Pair}

theorem r5_of_compatible (h : R5Original d e N Q I W u)
    (hm : u.n ≡ u.b [MOD u.q*d]) :
    (u.n:ℤ)-u.b = ((u.q*d*e:ℕ):ℤ) * u.frequency d e ∧
    u.frequency d e ≠ 0 ∧ (u.q*d*e) * (u.frequency d e).natAbs ≤ N := by
  have hdv := Nat.modEq_iff_dvd.mp ((Nat.modEq_and_modEq_iff_modEq_mul h.aux).mp
    ⟨hm.symm,h.same.symm⟩)
  have heq : (u.n:ℤ)-u.b = ((u.q*d*e:ℕ):ℤ) * u.frequency d e :=
    (Int.mul_ediv_cancel' hdv).symm
  refine ⟨heq,?_,?_⟩
  · intro hz
    rw [hz, mul_zero] at heq
    have hnb : u.n = u.b := by omega
    have hcop := h.cop.gcd_eq_one
    rw [← hnb, Nat.gcd_self] at hcop
    exact (ne_of_gt h.posn) hcop
  · have hx := congrArg Int.natAbs heq
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hx
    rw [← hx]
    have := h.capn
    have := h.capb
    omega

theorem r5_admissible {F : ℕ} (h : R5Original d e N Q I W u) (hd : 0 < d) (he : 0 < e)
    (hm : u.n ≡ u.b [MOD u.q*d]) (hf : N ≤ u.q*d*e*F) :
    R3Admissible d e (u.sign d e) (Icc 1 F) Q I W (u.outer d e) := by
  obtain ⟨heq,hne,hcap⟩ := r5_of_compatible h hm
  have hp : 0 < (u.frequency d e).natAbs := Int.natAbs_pos.mpr hne
  have hq : 0 < u.q*d*e := Nat.mul_pos (Nat.mul_pos h.posq hd) he
  have hle : (u.frequency d e).natAbs ≤ F := Nat.le_of_mul_le_mul_left (hcap.trans hf) hq
  have hs : u.sign d e * ((u.frequency d e).natAbs : ℤ) = u.frequency d e := by
    unfold R5Pair.sign
    split <;> simp only [one_mul,neg_one_mul] <;> omega
  refine ⟨mem_Icc.mpr ⟨hp,hle⟩,h.hq,h.hn,h.hw,hp,zero_lt_one.trans h.posn,h.posw,h.cop,h.copw,?_⟩
  simp only [R5Pair.outer, hs, heq, Nat.cast_mul, mul_assoc]

theorem r5_outer_inj (d e : ℕ) : Function.Injective (R5Pair.outer d e) := by
  intro u v h
  exact congrArg (fun p : R3Outer => R5Pair.mk p.q p.n p.b p.w) h

def r5Good (d : ℕ) (S : Finset R5Pair) := S.filter fun u => u.n ≡ u.b [MOD u.q*d]

def r5Branch (d e : ℕ) (S : Finset R5Pair) (s : ℤ) :=
  ((r5Good d S).filter (fun u => u.sign d e = s)).image (R5Pair.outer d e)

theorem r5_branch_admissible {S : Finset R5Pair} {F : ℕ} (hd : 0 < d) (he : 0 < e)
    (h : ∀ u ∈ S, R5Original d e N Q I W u) (hf : ∀ u ∈ S, N ≤ u.q*d*e*F)
    (s : ℤ) : ∀ p ∈ r5Branch d e S s, R3Admissible d e s (Icc 1 F) Q I W p := by
  intro p hp
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
  obtain ⟨hug, rfl⟩ := mem_filter.mp hu
  obtain ⟨huS, hm⟩ := mem_filter.mp (show u ∈ S.filter (fun u => u.n ≡ u.b [MOD u.q*d]) from hug)
  exact r5_admissible (h _ huS) hd he hm (hf _ huS)

theorem r5_branch_split (d e : ℕ) (S : Finset R5Pair) (f : ℤ → R3Outer → ℂ) :
    (∑ u ∈ r5Good d S, f (u.sign d e) (u.outer d e)) =
      (∑ p ∈ r5Branch d e S 1, f 1 p) + ∑ p ∈ r5Branch d e S (-1), f (-1) p := by
  rw [r5Branch, r5Branch, sum_image (r5_outer_inj d e).injOn, sum_image (r5_outer_inj d e).injOn,
    sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : u.frequency d e < 0 <;> simp [R5Pair.sign,h]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispCS

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

theorem r3_card_rows {R D : ℕ} {J : Finset (ℕ × ℕ × ℕ)}
    (h : ∀ p ∈ r3Rows J, p.1 ∈ Icc 1 (4*R^2) ∧ p.2 ∈ Icc 1 (4*D^2)) :
    (r3Rows J).card ≤ (4*R*D)^2 := by
  have hs : r3Rows J ⊆ Icc 1 (4*R^2) ×ˢ Icc 1 (4*D^2) :=
    fun p hp => mem_product.mpr (h p hp)
  exact (card_le_card hs).trans_eq (by rw [card_product, Nat.card_Icc, Nat.card_Icc,
    Nat.add_sub_cancel, Nat.add_sub_cancel]; ring)

theorem r3_row_CS (J : Finset (ℕ × ℕ × ℕ)) (β : ℕ × ℕ × ℕ → ℂ)
    {M : ℕ} {Y : ℝ} (hm : (r3Rows J).card ≤ M^2)
    (hy : (∑ j ∈ J, ‖β j‖^2) ≤ Y) :
    (∑ p ∈ r3Rows J, Real.sqrt (coeffSq (r3Heights J p) (r3DispRight β p))) ≤
      M * Real.sqrt Y := by
  let f (p : ℕ × ℕ) := Real.sqrt (coeffSq (r3Heights J p) (r3DispRight β p))
  have hs : (∑ p ∈ r3Rows J, f p)^2 ≤ ((r3Rows J).card : ℝ) *
      ∑ p ∈ r3Rows J, f p ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (r3Rows J) (fun _ => (1:ℝ)) f
  have he : (∑ p ∈ r3Rows J, f p ^ 2) ≤ Y := by
    simp only [f, Real.sq_sqrt (coeffSq_nonneg _ _), r3_row_energy]
    exact hy
  have hm' : ((r3Rows J).card : ℝ) ≤ (M:ℝ)^2 := by exact_mod_cast hm
  have h := Real.sqrt_le_sqrt (hs.trans (mul_le_mul hm' he
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)))
  rw [Real.sqrt_sq (sum_nonneg fun _ _ => Real.sqrt_nonneg _),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)] at h
  exact h

theorem r3_norm_le {N : ℝ} (hn : 0 ≤ N) {ρ R : ℕ} (hρ : ρ ≤ 4*R^2) (e : ℕ) :
    ‖r3Norm e ρ N‖ ≤ N*(2*R)/e := by
  have hρ' : (ρ:ℝ) ≤ (2*(R:ℝ))^2 := by
    have h : (ρ:ℝ) ≤ 4*(R:ℝ)^2 := by exact_mod_cast hρ
    exact h.trans_eq (by ring)
  rw [r3Norm, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_natCast, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.mpr ⟨by positivity, hρ'⟩) hn) (Nat.cast_nonneg _)

 
 
theorem r3_rows_le {F R D K e : ℕ} [NeZero e] (hR : 0 < R) (hD : 0 < D)
    (hK : R ≤ K * D) {s t : ℤ} (hs : s ≠ 0) (ht : t = 1 ∨ t = -1)
    (H : ℕ) (U S : Finset ℕ) (hu : ∀ c ∈ U, 0 < c)
    (a : ℕ → ℝ) (G : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 ≤ N)
    (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ))
    (hF : A ⊆ Icc 1 F) (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D))
    (hX : ∀ r ∈ P, ∀ r' ∈ P, (r.1 * r'.1).Coprime (r.2 * r'.2))
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1)
    (J : Finset (ℕ × ℕ × ℕ)) (hJ : J ⊆ r3J B A P s)
    {L : ℝ} (hL : 0 ≤ L)
    (hgeo : ∀ p ∈ r3Rows J,
      ‖r3GeoBox p.1 p.2 s t H U S (r3Heights J p) (r3GeoWeight e p.2 a G N t)
        (r3DispLeft e p.2 t) (r3DispRight (r3β B A P s ξ) p)‖ ≤
        L * Real.sqrt (coeffSq S (r3DispLeft e p.2 t)) *
          Real.sqrt (coeffSq (r3Heights J p) (r3DispRight (r3β B A P s ξ) p))) :
    ‖∑ j ∈ J, r3β B A P s ξ j * r3Mode e H s U a G N j (r3Band t S)‖ ≤
      (N*(2*R)/e) * (L * Real.sqrt S.card) * (4*R*D) *
        Real.sqrt (r3Energy B F R D K) := by
  have hmod (p : ℕ × ℕ) (hp : p ∈ r3Rows J) :
      p.1 ∈ Icc 1 (4*R^2) ∧ p.2 ∈ Icc 1 (4*D^2) := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    obtain ⟨_, _, hρ, hσ, _⟩ := r3_support hR hD hK B A P s hF hP hX j (hJ hj)
    exact ⟨mem_Icc.mpr ⟨(pow_pos hR 2).trans_le (mem_Icc.mp hρ).1, (mem_Icc.mp hρ).2⟩,
      mem_Icc.mpr ⟨hD.trans_le (mem_Icc.mp hσ).1, (mem_Icc.mp hσ).2⟩⟩
  have hp (p : ℕ × ℕ) (h : p ∈ r3Rows J) : 0 < p.1 ∧ 0 < p.2 :=
    ⟨(mem_Icc.mp (hmod p h).1).1, (mem_Icc.mp (hmod p h).2).1⟩
  let β := r3β B A P s ξ
  have hE : (∑ j ∈ J, ‖β j‖^2) ≤ r3Energy B F R D K :=
    (sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => sq_nonneg _)).trans
      (r3_energy hR hD hK B A P hs hF hP hX ξ hξ)
  have hcs := r3_row_CS J β (r3_card_rows hmod) hE
  rw [r3_rows s ht H U S hu a G N J β hp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ r3Rows J, (N*(2*R)/e) * (L * Real.sqrt S.card) *
        Real.sqrt (coeffSq (r3Heights J p) (r3DispRight β p)) := by
      apply sum_le_sum
      intro p h
      have hrow := hgeo p h
      rw [r3_left_sq] at hrow
      rw [norm_mul, mul_assoc (N*(2*R)/e)]
      exact mul_le_mul (r3_norm_le hN (mem_Icc.mp (hmod p h).1).2 e) hrow
        (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc _ (4*R*D:ℝ)]
      push_cast at hcs
      exact mul_le_mul_of_nonneg_left hcs (by positivity)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispTrunc

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r3_tail_mono (G : 𝓢(ℝ, ℂ)) (k : ℕ) {A X X' L L' : ℝ}
    (ha : 0 < A) (hx : 0 ≤ X) (hl : 0 ≤ L) (hxx : X ≤ X') (hll : L ≤ L') :
    r3TailCost G k X L A ≤ r3TailCost G k X' L' A := by
  have hC := apply_nonneg (SchwartzMap.seminorm ℝ (k + 2) 0) (𝓕 G)
  have hpos : 0 ≤ ∑' m : ℤ, (|(m : ℝ)| ^ (2 : ℕ))⁻¹ :=
    tsum_nonneg fun _ => by positivity
  have hx' := hx.trans hxx
  unfold r3TailCost
  gcongr

def r3CutBand (Y : ℕ → ℝ) (σ : ℕ) (f : ℤ → ℂ) :=
  r3Band 1 (Icc 1 ⌊Y σ⌋₊) f + r3Band (-1) (Icc 1 ⌊Y σ⌋₊) f

theorem r3_mode_tail {e C σ ρ n Q : ℕ} [NeZero e] (hσ : 0 < σ) (hC : 0 < C)
    (hQ : σ * (2*C) ≤ Q)
    (H s : ℤ) (U : Finset ℕ) (hu : U ⊆ Icc C (2*C)) (a : ℕ → ℝ)
    {W : ℝ} (hw : 0 ≤ W) (ha : ∀ c ∈ U, |a c| ≤ W)
    (G : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 < N) (k : ℕ)
    {Z : ℝ} (hz : 0 < Z) (Y : ℕ → ℝ)
    (hy : Z * (((e * (σ*(2*C)) : ℕ) : ℝ) / N) ≤ Y σ) :
    ‖r3Mode e H s U a G N (n,ρ,σ) r3Nonzero -
      r3Mode e H s U a G N (n,ρ,σ) (r3CutBand Y σ)‖ ≤
      (U.card : ℝ) * (W * r3TailCost G k Q (((e*Q:ℕ):ℝ)/N) Z) := by
  let V := U.filter fun c => ρ.Coprime (σ*c)
  let M := r3TailCost G k Q (((e*Q:ℕ):ℝ)/N) Z
  have hM : 0 ≤ M := by
    have hC := apply_nonneg (SchwartzMap.seminorm ℝ (k + 2) 0) (𝓕 G)
    unfold M r3TailCost
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  rw [r3Mode, r3Mode, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _c ∈ V, W * M := by
      apply sum_le_sum
      intro c hc
      obtain ⟨hc', _⟩ := mem_filter.mp hc
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hu hc')
      have hp := Nat.mul_pos hσ (hC.trans_le h₁)
      have hs := Nat.mul_le_mul_left σ h₂
      have hs' := hs.trans hQ
      have hy' : Z * (((e * (σ*c) : ℕ) : ℝ) / N) ≤ Y σ := by
        refine LE.le.trans ?_ hy
        gcongr
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (ha c hc') ?_ (norm_nonneg _) hw
      exact (r3_tail (ρ := ρ) hp H (s*n) G hN k hz hy').trans
        (r3_tail_mono G k hz (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast hs')
          (by gcongr))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

def r3Truncated (e : ℕ) [NeZero e] (H s : ℤ) (U : Finset ℕ) (a : ℕ → ℝ)
    (G : 𝓢(ℝ, ℂ)) (N : ℝ) (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ))
    (ξ : ℤ → ℕ × ℕ → ℂ) (Y : ℕ → ℝ) : ℂ :=
  ∑ j ∈ r3J B A P s, r3β B A P s ξ j * r3Mode e H s U a G N j (r3CutBand Y j.2.2)

 
 
theorem r3_total_tail {F R D K C e : ℕ} [NeZero e] (hR : 0 < R) (hD : 0 < D)
    (hK : R ≤ K * D) (hC : 0 < C) (H : ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (U : Finset ℕ) (hU : U ⊆ Icc C (2*C))
    (a : ℕ → ℝ) {W : ℝ} (hW : 0 ≤ W) (ha : ∀ c ∈ U, |a c| ≤ W)
    (G : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 < N)
    (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ))
    (hF : A ⊆ Icc 1 F) (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D))
    (hX : ∀ r ∈ P, ∀ r' ∈ P, (r.1 * r'.1).Coprime (r.2 * r'.2))
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1)
    (k : ℕ) {Z : ℝ} (hz : 0 < Z) (Y : ℕ → ℝ)
    (hy : ∀ σ ∈ Icc D (4*D^2), Z * (((e * (σ*(2*C)) : ℕ) : ℝ) / N) ≤ Y σ) :
    let Q : ℕ := 4*D^2 * (2*C)
    ‖r3Combined e H s U a G N B A P ξ r3Nonzero -
      r3Truncated e H s U a G N B A P ξ Y‖ ≤
      64 * (F:ℝ) * B^2 * R^2 * D^2 *
        (U.card * (W * r3TailCost G k Q (((e*Q:ℕ):ℝ)/N) Z)) := by
  intro Q
  let M := U.card * (W * r3TailCost G k Q (((e*Q:ℕ):ℝ)/N) Z)
  have hM : 0 ≤ M := by
    have hC := apply_nonneg (SchwartzMap.seminorm ℝ (k + 2) 0) (𝓕 G)
    unfold M r3TailCost
    exact mul_nonneg (by positivity) (mul_nonneg hW (mul_nonneg (by positivity)
      (tsum_nonneg fun _ => by positivity)))
  rw [r3Combined, r3Truncated, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ r3J B A P s, ‖r3β B A P s ξ j‖ * M := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨_, _, _, hσ, _⟩ := r3_support hR hD hK B A P s hF hP hX j hj
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (r3_mode_tail (hD.trans_le (mem_Icc.mp hσ).1) hC
        (Nat.mul_le_mul_right _ (mem_Icc.mp hσ).2) H s U hU a hW ha G hN k hz Y (hy _ hσ))
        (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (r3_mass_dyadic hR hD B A P hs hF hP ξ hξ) hM

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispSum

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def R3Outer.original (p : R3Outer) : R5Pair := ⟨p.q,p.n,p.b,p.w⟩

def r5Mask (p : R3Outer) (P : Finset (ℕ × ℕ)) :=
  P.filter fun r => p.v.1.Coprime r.1 ∧ p.v.2.Coprime r.2

def r5Paired (S : Finset R3Outer) (P : Finset (ℕ × ℕ))
    (a : R5Pair → ℂ) (c : ℕ × ℕ → ℂ) (g : R3Outer → ℕ × ℕ → ℂ) :=
  ∑ p ∈ S, a p.original * ∑ r ∈ r5Mask p P, c r * g p r

 

 
def r5Raw (H d e : ℕ) (he : 0 < e) (S : Finset R5Pair) (P : Finset (ℕ × ℕ))
    (T : Finset ℕ) (a : R5Pair → ℂ) (c : ℕ × ℕ → ℂ) (G : 𝓢(ℝ, ℂ)) (M : ℝ) :=
  ∑ u ∈ S, a u * ∑ r ∈ P.filter (fun r => u.w.Coprime r.1), c r *
    ∑ m ∈ T, G ((m:ℝ)/M) *
      (hbDispSharp H ⟨e,u.q,d,m,he⟩ u.n r.1 *
        star (hbDispSharp H ⟨e,u.q,d,m,he⟩ u.b (u.w*r.2)))

variable {H d e : ℕ} {P : Finset (ℕ × ℕ)}

theorem r5_sharp_guard (he : 0 < e) (T : Finset ℕ) (G : 𝓢(ℝ, ℂ)) (M : ℝ)
    (u : R5Pair) (r : ℕ × ℕ)
    (hH : H.Coprime (u.q*d)) (h₁ : H.Coprime r.1) (h₂ : H.Coprime r.2)
    (h : r5Sharp H d e he T G M (u.outer d e) r ≠ 0) :
    u.n ≡ u.b [MOD u.q*d] ∧ u.n.Coprime r.1 ∧ u.b.Coprime r.2 := by
  by_contra hn
  apply h
  refine sum_eq_zero fun m _ => ?_
  by_cases ha : m*u.n % (u.q*d*r.1) = H % (u.q*d*r.1)
  · by_cases hb : m*u.b % (u.q*d*(u.w*r.2)) = H % (u.q*d*(u.w*r.2))
    · exfalso
      have hm : m*u.n ≡ H [MOD u.q*d*r.1] := ha
      have hm' : m*u.b ≡ H [MOD u.q*d*(u.w*r.2)] := hb
      have hc : (m*u.n).Coprime r.1 :=
        (hm.of_dvd (dvd_mul_left _ _)).gcd_eq.trans h₁.gcd_eq_one
      have hc' : (m*u.b).Coprime r.2 :=
        (hm'.of_dvd (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)).gcd_eq.trans h₂.gcd_eq_one
      exact hn ⟨r5_sharp_compatible hH hm hm', (Nat.coprime_mul_iff_left.mp hc).2,
        (Nat.coprime_mul_iff_left.mp hc').2⟩
    · simp [R5Pair.outer, hbDispSharp, hb]
  · simp [R5Pair.outer, hbDispSharp, ha]

theorem r5_raw_split (he : 0 < e) (S : Finset R5Pair)
    (hH : ∀ u ∈ S, H.Coprime (u.q*d))
    (hr : ∀ r ∈ P, H.Coprime r.1 ∧ H.Coprime r.2)
    (T : Finset ℕ) (a : R5Pair → ℂ) (c : ℕ × ℕ → ℂ) (G : 𝓢(ℝ, ℂ)) (M : ℝ) :
    r5Raw H d e he S P T a c G M =
      r5Paired (r5Branch d e S 1) P a c (r5Sharp H d e he T G M) +
      r5Paired (r5Branch d e S (-1)) P a c (r5Sharp H d e he T G M) := by
  let f (_ : ℤ) (p : R3Outer) := a p.original *
    ∑ r ∈ r5Mask p P, c r * r5Sharp H d e he T G M p r
  refine Eq.trans ?_ (r5_branch_split d e S f)
  rw [r5Raw, r5Good, sum_filter]
  refine sum_congr rfl fun u hu => ?_
  dsimp only [f]
  rw [sum_filter, r5Mask, sum_filter, ← mul_ite_zero]
  apply congrArg (a u * ·)
  split
  · refine sum_congr rfl fun r hrp => ?_
    change (if u.w.Coprime r.1 then c r * r5Sharp H d e he T G M (u.outer d e) r else 0) = _
    by_cases hz : r5Sharp H d e he T G M (u.outer d e) r = 0
    · simp [hz]
    obtain ⟨_,h₁,h₂⟩ := r5_sharp_guard he T G M u r (hH u hu) (hr r hrp).1 (hr r hrp).2 hz
    simp only [R5Pair.outer, R3Outer.v, Nat.coprime_mul_iff_left]
    split_ifs <;> first | rfl | tauto
  · next hn =>
    refine sum_eq_zero fun r hrp => ?_
    have hz : r5Sharp H d e he T G M (u.outer d e) r = 0 := by
      by_contra h
      exact hn (r5_sharp_guard he T G M u r (hH u hu) (hr r hrp).1 (hr r hrp).2 h).1
    change (if u.w.Coprime r.1 then c r * r5Sharp H d e he T G M (u.outer d e) r else 0) = 0
    simp [hz]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispTrunc

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5Nonzero (H d e : ℕ) (t : ℤ) (S : Finset R3Outer) (P : Finset (ℕ × ℕ))
    (a : R5Pair → ℂ) (c : ℕ × ℕ → ℂ) (G : 𝓢(ℝ, ℂ)) (M : ℝ) (B : ℕ) :=
  r5Paired S P a c (fun p r => ∑ j ∈ r3SignedFrequencies B, r5First H d e t G M p r j)

variable {H d e : ℕ} {P : Finset (ℕ × ℕ)} {S : Finset R3Outer} {t : ℤ}
  {A Q I W : Finset ℕ} {a : R5Pair → ℂ} {c : ℕ × ℕ → ℂ}

theorem r5_paired_norm {U V D : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V) (hD : 0 ≤ D)
    (ha : ∀ p ∈ S, ‖a p.original‖ ≤ U) (hc : ∀ r ∈ P, ‖c r‖ ≤ V)
    {g : R3Outer → ℕ × ℕ → ℂ} (hg : ∀ p ∈ S, ∀ r ∈ r5Mask p P, ‖g p r‖ ≤ D) :
    ‖r5Paired S P a c g‖ ≤ (S.card:ℝ) * (U * ((P.card : ℝ) * (V * D))) := by
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  rw [norm_mul]
  refine mul_le_mul (ha _ hp) ((norm_sum_le _ _).trans ?_) (norm_nonneg _) hu
  calc
    _ ≤ ∑ _r ∈ r5Mask p P, V * D := by
      refine sum_le_sum fun r hr => ?_
      rw [norm_mul]
      exact mul_le_mul (hc _ (mem_filter.mp hr).1) (hg _ hp _ hr) (norm_nonneg _) hv
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

theorem r5_paired_trunc (h : ∀ p ∈ S, R3Admissible d e t A Q I W p)
    (hd : 0 < d) (he : 0 < e) (hq : ∀ p ∈ S, 0 < p.q)
    (hr : ∀ r ∈ P, 0 < r.1 ∧ 0 < r.2 ∧ r.1.Coprime r.2)
    (G : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M) (T : Finset ℕ)
    (hg : ∀ m : ℤ, G ((m:ℝ)/M) ≠ 0 → ∃ b ∈ T, m = b)
    (B k : ℕ) {Z L U V : ℝ} (hz : 0 < Z) (hl : 0 ≤ L) (hb : Z * L ≤ B)
    (hL : ∀ p ∈ S, ∀ r ∈ P, r5Length d M p r ≤ L)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (ha : ∀ p ∈ S, ‖a p.original‖ ≤ U) (hc : ∀ r ∈ P, ‖c r‖ ≤ V) :
    ‖r5Paired S P a c (r5Sharp H d e he T G M) -
      (r5Paired S P a c (r5Zero d G M) + r5Nonzero H d e t S P a c G M B)‖ ≤
      ((A.card:ℝ)*Q.card*I.card*W.card) *
        (U * ((P.card:ℝ) * (V * r3TailCost G k 1 L Z))) := by
  let g (p : R3Outer) (r : ℕ × ℕ) := r5Sharp H d e he T G M p r -
    (r5Zero d G M p r + ∑ j ∈ r3SignedFrequencies B, r5First H d e t G M p r j)
  have hD : 0 ≤ r3TailCost G k 1 L Z := by
    have := apply_nonneg (SchwartzMap.seminorm ℝ (k + 2) 0) (𝓕 G)
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  have hgg (p : R3Outer) (hp : p ∈ S) (r : ℕ × ℕ) (hm : r ∈ r5Mask p P) :
      ‖g p r‖ ≤ r3TailCost G k 1 L Z := by
    obtain ⟨hr',hmask⟩ := mem_filter.mp hm
    have hle := hL p hp r hr'
    exact (r5_first_trunc (h _ hp) hd he (hq _ hp) H r (hr r hr') hmask G hM T hg B k hz
      ((mul_le_mul_of_nonneg_left hle hz.le).trans hb)).trans
        (r3_tail_mono G k hz zero_le_one (by unfold r5Length; positivity) le_rfl hle)
  have hn := (r5_paired_norm hu hv hD ha hc hgg).trans
    (mul_le_mul_of_nonneg_right
      (show (S.card:ℝ) ≤ (A.card:ℝ)*Q.card*I.card*W.card from by exact_mod_cast r3_outer_count h)
      (by positivity))
  simpa only [r5Nonzero, r5Paired, g, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] using hn

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispIntegral

-/
section
open Finset MeasureTheory
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5Window (Q Y : ℝ) := Set.Icc (-((5+2*Y)/Q)) ((5+2*Y)/Q)

def r5Amp (H : ℕ) (G : 𝓢(ℝ, ℂ)) (M : ℝ) (x : ℝ) (p : R3Outer) : ℂ :=
  G ((p.q:ℝ)*p.w*x + (H:ℝ)/(M*p.n))

def r5Xi (d : ℕ) (M R : ℝ) (c : ℕ × ℕ → ℂ) (x : ℝ) (j : ℤ) (r : ℕ × ℕ) : ℂ :=
  c r * ((R / ((r.1:ℝ)*r.2) : ℝ) : ℂ) *
    crossCuspExp (-((j:ℝ)*M/((d:ℝ)*r.1*r.2))*x)

theorem r5_xi_norm (d : ℕ) (M : ℝ) {R : ℝ} (hR : 0 < R)
    {c : ℕ × ℕ → ℂ} (x : ℝ) (j : ℤ) (r : ℕ × ℕ)
    (hr : R ≤ (r.1:ℝ)*r.2) (hc : ‖c r‖ ≤ 1) : ‖r5Xi d M R c x j r‖ ≤ 1 := by
  have hn (t : ℝ) : ‖crossCuspExp t‖ = 1 := by
    rw [crossCuspExp, show 2 * ↑Real.pi * Complex.I * (t:ℂ) =
        (↑(2*Real.pi*t) : ℂ)*Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [r5Xi, norm_mul, hn, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (by positivity) hc).trans
    ((div_le_one (hR.trans_le hr)).mpr hr)

set_option maxHeartbeats 600000 in
theorem r5_first_integral {d : ℕ} (hd : 0 < d) (H e : ℕ) (t : ℤ)
    (G : 𝓢(ℝ, ℂ)) (hg : ∀ x ∉ Set.Icc (1/2:ℝ) (5/2), G x = 0)
    {M R Q Y : ℝ} (hM : 0 < M) (hR : 0 < R) (hQ : 0 < Q)
    (p : R3Outer) (hn : 0 < p.n) (hq : Q/2 ≤ (p.q:ℝ)*p.w)
    (hY : |(H:ℝ)/(M*p.n)| ≤ Y) (r : ℕ × ℕ) (hr : 0 < r.1 ∧ 0 < r.2)
    (c : ℕ × ℕ → ℂ) (j : ℤ) :
    c r * r5First H d e t G M p r j = ((M/((d:ℝ)*R):ℝ):ℂ) *
      ∫ x in r5Window Q Y, r5Amp H G M x p *
        (r5Xi d M R c x j r *
          dispersionInversePhase (p.v.1*r.2) ((H:ℤ)*e*t*p.f*j) (p.v.2*r.1)) := by
  have h₁ := hr.1
  have h₂ := hr.2
  have hqw := (half_pos hQ).trans_le hq
  have hq' : 0 < (p.q:ℝ) := pos_of_mul_pos_left hqw (by positivity)
  have hw : 0 < (p.w:ℝ) := pos_of_mul_pos_right hqw (by positivity)
  have hmain := abl_moving_reciprocity_integral (G : ℝ → ℂ) hg
    (q := (p.q:ℝ)*p.w) (M := M) (n := (p.n:ℝ)) (d := (d:ℝ))
    (r₁ := (r.1:ℝ)) (r₂ := (r.2:ℝ)) (a := (H:ℝ)) (h := (j:ℝ)) hQ hq hM
    (by positivity) (by positivity) (by positivity) (by positivity) hY
  have hx : (j:ℝ) / r5Length d M p r = (j:ℝ)*M/((p.q:ℝ)*p.w*d*r.1*r.2) := by
    simp only [r5Length, Nat.cast_mul]; rw [div_div_eq_mul_div]; ring
  have hy : ((p.q*d:ℕ):ℝ)*r.1*((p.w*r.2:ℕ):ℝ)*p.n =
      (p.q:ℝ)*p.w*d*r.1*r.2*p.n := by push_cast; ring
  have hz : (r5Length d M p r)⁻¹ =
      M/((d:ℝ)*R) * (R/((r.1:ℝ)*r.2)) * ((p.q:ℝ)*p.w)⁻¹ := by
    simp only [r5Length, Nat.cast_mul]
    field_simp
  let D := dispersionInversePhase (p.v.1*r.2) ((H:ℤ)*e*t*p.f*j) (p.v.2*r.1)
  have hint : (∫ x in r5Window Q Y, r5Amp H G M x p * (r5Xi d M R c x j r * D)) =
      (c r * ((R/((r.1:ℝ)*r.2):ℝ):ℂ) * D) *
      ∫ x in r5Window Q Y, r5Amp H G M x p * crossCuspExp (-((j:ℝ)*M/((d:ℝ)*r.1*r.2))*x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    unfold r5Xi
    ring
  rw [hint]
  unfold r5Window r5Amp
  rw [← hmain, r5First, r5Phase]
  rw [hx,hy,hz]
  simp only [D, Complex.ofReal_mul]
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5DispSeparate

-/
section
open Finset MeasureTheory
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {d : ℕ} {S : Finset R3Outer} {P : Finset (ℕ × ℕ)}
  {M R Q Y : ℝ} {G : 𝓢(ℝ, ℂ)}

set_option maxHeartbeats 800000 in
theorem r5_nonzero_integral (hd : 0 < d) (H e : ℕ) (t : ℤ)
    (hg : ∀ x ∉ Set.Icc (1/2:ℝ) (5/2), G x = 0)
    (hM : 0 < M) (hR : 0 < R) (hQ : 0 < Q)
    (hn : ∀ p ∈ S, 0 < p.n) (hq : ∀ p ∈ S, Q/2 ≤ (p.q:ℝ)*p.w)
    (hY : ∀ p ∈ S, |(H:ℝ)/(M*p.n)| ≤ Y) (hr : ∀ r ∈ P, 0 < r.1 ∧ 0 < r.2)
    (a : R5Pair → ℂ) (c : ℕ × ℕ → ℂ) (B : ℕ) :
    r5Nonzero H d e t S P a c G M B = ((M/((d:ℝ)*R):ℝ):ℂ) *
      ∫ x in r5Window Q Y, ∑ p ∈ S, (a p.original * r5Amp H G M x p) *
        r3Inner B ((H:ℤ)*e*t) P (r5Xi d M R c x) p.out := by
  let D (p : R3Outer) (r : ℕ × ℕ) (j : ℤ) :=
    dispersionInversePhase (p.v.1*r.2) ((H:ℤ)*e*t*p.f*j) (p.v.2*r.1)
  let f (p : R3Outer) (r : ℕ × ℕ) (j : ℤ) (x : ℝ) :=
    (a p.original * r5Amp H G M x p) * (r5Xi d M R c x j r * D p r j)
  have hint (p : R3Outer) (r : ℕ × ℕ) (j : ℤ) :
      IntegrableOn (f p r j) (r5Window Q Y) := by
    apply Continuous.integrableOn_Icc
    have hG := G.continuous
    unfold f r5Amp r5Xi crossCuspExp
    fun_prop
  let J := r3SignedFrequencies B
  have hint' (p : R3Outer) (r : ℕ × ℕ) : IntegrableOn (fun x => ∑ j ∈ J, f p r j x)
      (r5Window Q Y) := integrable_finsetSum J fun j _ => hint p r j
  have hint'' (p : R3Outer) : IntegrableOn (fun x => ∑ r ∈ r5Mask p P, ∑ j ∈ J, f p r j x)
      (r5Window Q Y) := integrable_finsetSum (r5Mask p P) fun r _ => hint' p r
  have hh (p : R3Outer) (x : ℝ) : (a p.original * r5Amp H G M x p) *
      r3Inner B ((H:ℤ)*e*t) P (r5Xi d M R c x) p.out =
      ∑ r ∈ r5Mask p P, ∑ j ∈ J, f p r j x := by
    simp only [r3Inner, mul_sum]
    rfl
  simp_rw [hh]
  rw [r5Nonzero,r5Paired,integral_finsetSum S (fun p _ => hint'' p), mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [integral_finsetSum _ (fun r _ => hint' p r), mul_sum, mul_sum]
  refine sum_congr rfl fun r hr' => ?_
  rw [integral_finsetSum _ (fun j _ => hint p r j), mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [r5_first_integral hd H e t G hg hM hR hQ p (hn _ hp) (hq _ hp) (hY _ hp)
    r (hr _ (mem_filter.mp hr').1) c j]
  simp only [f, D, mul_assoc, integral_const_mul]
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

