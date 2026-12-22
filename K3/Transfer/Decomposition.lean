import K3.Transfer.Bilinear
import Mathlib.NumberTheory.Chebyshev

/-! # Stopped divisor expansion and separation of variables -/

/-! Least-prime-factor bookkeeping for the stopped inclusion and
exclusion in §6. The value at 1 is handled by quantifying over divisors. -/
noncomputable section
open Finset
open scoped Classical
namespace K3

def above (y : ℝ) (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → y ≤ p
def below (y : ℝ) (s : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ s → (p:ℝ) < y
def threshold (y : ℝ) (s : ℕ) := if s=1 then y else (s.minFac:ℝ)
def clean (y : ℝ) (s n : ℕ) := above (threshold y s) (n/s)

def initialSmall (y D : ℝ) (s : ℕ) : Prop := below y s ∧ Squarefree s ∧ (s:ℝ)<D
def stopping (y D : ℝ) (s : ℕ) : Prop :=
  below y s ∧ Squarefree s ∧ D ≤ s ∧ ((s/s.minFac:ℕ):ℝ) < D

def rejected (y D : ℝ) (n s : ℕ) := initialSmall y D s ∧ ¬clean y s n
def accepted (y D : ℝ) (n u : ℕ) :=
  below y u ∧ Squarefree u ∧ u ≠ 1 ∧ ((u/u.minFac:ℕ):ℝ) < D ∧ clean y u n

def extend (n s : ℕ) := s * (n/s).minFac
def shorten (u : ℕ) := u/u.minFac

theorem above_one (y : ℝ) : above y 1 :=
  fun _ hp hd => (hp.not_dvd_one hd).elim

theorem below_one (y : ℝ) : below y 1 :=
  fun _ hp hd => (hp.not_dvd_one hd).elim

theorem below.dvd {y : ℝ} {m s : ℕ} (h : below y m) (hs : s ∣ m) : below y s :=
  fun _ hp hd => h _ hp (hd.trans hs)

theorem above.dvd {y : ℝ} {m s : ℕ} (h : above y m) (hs : s ∣ m) : above y s :=
  fun _ hp hd => h _ hp (hd.trans hs)

theorem above.coprime {y : ℝ} {d s : ℕ} (hd : above y d) (hs : below y s) :
    d.Coprime s := Nat.coprime_of_dvd fun p hp h1 h2 => (hs p hp h2).not_ge (hd p hp h1)

theorem below.mul {y : ℝ} {s m : ℕ} (hs : below y s) (hm : below y m) :
    below y (s*m) := by
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h|h
  · exact hs p hp h
  · exact hm p hp h

theorem min_of_product {p m : ℕ} (hp : p.Prime)
    (h : ∀ r : ℕ, r.Prime → r ∣ m → p ≤ r) : (m*p).minFac = p := by
  have hl : m*p ≠ 1 := fun he => hp.not_dvd_one (he ▸ (dvd_mul_left p m))
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_left _ _)) ?_
  have hv : m*p=1 ∨ p ≤ (m*p).minFac := Nat.le_minFac.mpr (by
    intro r hr hd
    rcases hr.dvd_mul.mp hd with h1|h1
    · exact h r hr h1
    · exact ((Nat.dvd_prime hp).mp h1).elim (fun h => (hr.ne_one h).elim) fun h => h.ge)
  exact hv.resolve_left hl

theorem not_above {y : ℝ} {m : ℕ} (h : ¬above y m) :
    m.minFac.Prime ∧ (m.minFac:ℝ) < y := by
  have hn : m ≠ 1 := fun hm => h (hm.symm ▸ above_one y)
  refine ⟨Nat.minFac_prime hn,lt_of_not_ge (fun he => h ?_)⟩
  exact fun p hp hd => he.trans (by exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hd)

theorem thresh_le {y : ℝ} {s : ℕ} (h : below y s) : threshold y s ≤ y := by
  by_cases h1 : s=1
  · simp [threshold,h1]
  rw [threshold,ite_eq_right h1]
  exact (h _ (Nat.minFac_prime h1) (Nat.minFac_dvd _)).le

theorem threshold_lt {y : ℝ} {s p : ℕ} (hp : p.Prime)
    (h : (p:ℝ) < threshold y s) :
    p.Coprime s ∧ (∀ r : ℕ, r.Prime → r ∣ s → p < r) := by
  have h1 (r : ℕ) (hr : r.Prime) (hd : r ∣ s) : p < r := by
    have hn : s ≠ 1 := fun he => hr.not_dvd_one (he ▸ hd)
    rw [threshold,ite_eq_right hn] at h
    exact lt_of_lt_of_le (by exact_mod_cast h : p < s.minFac)
      (Nat.minFac_le_of_dvd hr.two_le hd)
  exact ⟨hp.coprime_iff_not_dvd.mpr (fun hd => lt_irrefl p (h1 p hp hd)),h1⟩

theorem extend_info {n s : ℕ} {y D : ℝ} (hd : s ∣ n) (hs : rejected y D n s) :
    extend n s ∣ n ∧ accepted y D n (extend n s) ∧ shorten (extend n s) = s ∧
    mu (extend n s) = -mu s := by
  let p := (n/s).minFac
  obtain ⟨hp,ht⟩ := not_above hs.2
  have hc := threshold_lt hp ht
  have hm : (s*p).minFac = p := min_of_product hp fun r hr h => (hc.2 r hr h).le
  have hu : s*p ∣ n := Nat.mul_dvd_of_dvd_div hd (Nat.minFac_dvd _)
  have hy : (p:ℝ) < y := ht.trans_le (thresh_le hs.1.1)
  have hne : s*p ≠ 1 := fun h => hp.not_dvd_one (h ▸ (dvd_mul_left p s))
  have hlow : below y p := by
    intro r hr h
    have h1 := ((Nat.dvd_prime hp).mp h).resolve_left hr.ne_one
    exact h1.symm ▸ hy
  have hsf : Squarefree (s*p) :=
    (Nat.squarefree_mul hc.1.symm).mpr ⟨hs.1.2.1,hp.prime.squarefree⟩
  have hl : s*p/(s*p).minFac = s := by rw [hm,Nat.mul_div_cancel _ hp.pos]
  have hcl : clean y (s*p) n := by
    rw [clean,threshold,ite_eq_right hne,hm,← Nat.div_div_eq_div_mul]
    intro r hr h
    have hd' : n/s/p ∣ n/s := Nat.div_dvd_of_dvd (Nat.minFac_dvd _)
    exact_mod_cast Nat.minFac_le_of_dvd hr.two_le (h.trans hd')
  refine ⟨hu,⟨hs.1.1.mul hlow,hsf,hne,?_,hcl⟩,hl,?_⟩
  · change ((s*p/(s*p).minFac:ℕ):ℝ) < D
    rw [hl]
    exact hs.1.2.2
  · change mu (s*p) = -mu s
    rw [mu,mu,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc.1.symm,
      ArithmeticFunction.moebius_apply_prime hp]
    simp

end K3
end

/-! The exact stopped inclusion–exclusion identity (6.7).
Removing the least prime factor reverses the pairing even if n is
divisible by higher powers of primes below y. -/
noncomputable section
open Finset
open scoped Classical
namespace K3

theorem shorten_info {n u : ℕ} {y D : ℝ} (hd : u ∣ n) (hu : accepted y D n u) :
    shorten u ∣ n ∧ rejected y D n (shorten u) ∧ extend n (shorten u) = u := by
  obtain ⟨hl,hsf,hne,hD,hc⟩ := hu
  let p := u.minFac
  let s := shorten u
  have hp : p.Prime := Nat.minFac_prime hne
  have hsp : s*p = u := Nat.div_mul_cancel (Nat.minFac_dvd u)
  have hs : s ∣ u := Nat.div_dvd_of_dvd (Nat.minFac_dvd u)
  have ht : Squarefree (s*p) := hsp.symm ▸ hsf
  obtain ⟨hcop,hsq,_⟩ := Nat.squarefree_mul_iff.mp ht
  have hpn : ¬p ∣ s := hp.coprime_iff_not_dvd.mp hcop.symm
  have hsmall : (p:ℝ) < threshold y s := by
    by_cases h1 : s = 1
    · rw [threshold,ite_eq_left h1]
      exact hl p hp (Nat.minFac_dvd _)
    have h2 := Nat.minFac_prime h1
    have hle : p ≤ s.minFac :=
      Nat.minFac_le_of_dvd h2.two_le ((Nat.minFac_dvd s).trans hs)
    have h3 : p ≠ s.minFac := fun h => hpn (h.symm ▸ Nat.minFac_dvd s)
    rw [threshold,ite_eq_right h1]
    exact_mod_cast lt_of_le_of_ne hle h3
  have hspos : 0 < s := Nat.pos_of_ne_zero (by
    intro h
    have he : u = 0 := by rw [← hsp,h,zero_mul]
    exact hsf.ne_zero he)
  have heq : n/s = (n/u)*p := by
    have h : n = ((n/u)*p)*s := by rw [mul_assoc,mul_comm p,hsp,Nat.div_mul_cancel hd]
    conv_lhs => rw [h]
    exact Nat.mul_div_cancel _ hspos
  have hnot : ¬clean y s n := fun h => hsmall.not_ge (h p hp (heq.symm ▸ dvd_mul_left _ _))
  have hnext : (n/s).minFac = p := by
    rw [heq]
    apply min_of_product hp
    intro r hr h
    have hv := hc r hr h
    rw [threshold,ite_eq_right hne] at hv
    exact_mod_cast hv
  refine ⟨hs.trans hd,⟨⟨hl.dvd hs,hsq,hD⟩,hnot⟩,?_⟩
  change s*(n/s).minFac = u
  rw [hnext,hsp]

theorem stopped_cancel (n : ℕ) (y D : ℝ) :
    (∑ s ∈ n.divisors, if rejected y D n s then mu s else 0) +
      (∑ u ∈ n.divisors, if accepted y D n u then mu u else 0) = 0 := by
  rw [← sum_filter,← sum_filter,← eq_neg_iff_add_eq_zero,← sum_neg_distrib]
  refine sum_bij' (fun s _ => extend n s) (fun u _ => shorten u) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hd,h⟩ := mem_filter.mp hs
    obtain ⟨hd',ha,_⟩ := extend_info (Nat.dvd_of_mem_divisors hd) h
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd',(Nat.mem_divisors.mp hd).2⟩,ha⟩
  · intro u hu
    obtain ⟨hd,h⟩ := mem_filter.mp hu
    obtain ⟨hd',ha,_⟩ := shorten_info (Nat.dvd_of_mem_divisors hd) h
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd',(Nat.mem_divisors.mp hd).2⟩,ha⟩
  · intro s hs
    obtain ⟨hd,h⟩ := mem_filter.mp hs
    exact (extend_info (Nat.dvd_of_mem_divisors hd) h).2.2.1
  · intro u hu
    obtain ⟨hd,h⟩ := mem_filter.mp hu
    exact (shorten_info (Nat.dvd_of_mem_divisors hd) h).2.2
  · intro s hs
    obtain ⟨hd,h⟩ := mem_filter.mp hs
    exact (neg_neg (mu s)).symm.trans
      (congrArg Neg.neg (extend_info (Nat.dvd_of_mem_divisors hd) h).2.2.2.symm)

theorem stopped_term (n s : ℕ) (y D : ℝ) (hD : 1 < D) :
    (if initialSmall y D s then mu s else 0) +
      (if stopping y D s ∧ clean y s n then mu s else 0) =
    ((if rejected y D n s then mu s else 0) +
      (if accepted y D n s then mu s else 0)) +
        (if s=1 then (if above y n then (1:ℝ) else 0) else 0) := by
  by_cases hn : s=1
  · subst s
    have hm : mu 1 = 1 := by simp [mu]
    by_cases h : above y n <;>
      simp [initialSmall,stopping,clean,threshold,accepted,rejected,
        below_one,hm,h,hD,not_le.mpr hD]
  have h1 : (s:ℝ) < D → ((s/s.minFac:ℕ):ℝ) < D :=
    fun h => lt_of_le_of_lt (by exact_mod_cast Nat.div_le_self s s.minFac) h
  unfold initialSmall stopping accepted rejected
  simp only [initialSmall, hn, ite_false,add_zero]
  by_cases hl : (s:ℝ)<D
  · by_cases hc : clean y s n <;> simp [hl,hc,h1 hl,not_le.mpr hl,hn]
  · simp [hl,le_of_not_gt hl,hn,and_assoc]

theorem stopped_identity (n : ℕ) (hn : n ≠ 0) (y D : ℝ) (hD : 1 < D) :
    (∑ s ∈ n.divisors, if initialSmall y D s then mu s else 0) +
      (∑ s ∈ n.divisors, if stopping y D s ∧ clean y s n then mu s else 0) =
    if above y n then (1:ℝ) else 0 := by
  rw [← sum_add_distrib]
  simp_rw [stopped_term n _ y D hD]
  rw [sum_add_distrib,sum_add_distrib,stopped_cancel,zero_add,
      sum_ite_eq' _ _ _,ite_eq_left (Nat.mem_divisors.mpr ⟨one_dvd _,hn⟩)]

theorem stop_size {s : ℕ} {y D : ℝ} (hd : 1 < D) (hs : stopping y D s) :
    D ≤ s ∧ (s:ℝ) < D*y := by
  have hne : s ≠ 1 := by
    intro he
    have h := hs.2.2.1
    rw [he,Nat.cast_one] at h
    exact hd.not_ge h
  have hp := Nat.minFac_prime hne
  have h1 := hs.1 _ hp (Nat.minFac_dvd _)
  have he : (s:ℝ) = ((s/s.minFac:ℕ):ℝ)*s.minFac := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.minFac_dvd s)).symm
  refine ⟨hs.2.2.1,?_⟩
  rw [he]
  exact mul_lt_mul hs.2.2.2 h1.le (by exact_mod_cast hp.pos) (by linarith)

end K3
end

section
/-! Reindexing positive divisors. No information about the weights
is used in these equalities. -/
open Finset
namespace K3

theorem divisor_inside {m n : ℕ} (hm : m ∈ n.divisors) :
    m.divisors = n.divisors.filter fun s => s ∣ m := by
  ext s
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hm
  rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
  exact ⟨fun h => ⟨⟨h.1.trans hd,hn⟩,h.1⟩,
    fun h => ⟨h.2,Nat.pos_of_mem_divisors hm |>.ne'⟩⟩

theorem divisor_outer {s n : ℕ} (hs : s ∈ n.divisors) :
    (n.divisors.filter (fun l => s ∣ l)) = (n/s).divisors.image (fun d => d*s) := by
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hs
  have hp := Nat.pos_of_mem_divisors hs
  have ht : 0 < n/s := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hp
  ext l
  rw [mem_filter,Nat.mem_divisors,mem_image]
  constructor
  · rintro ⟨⟨hl,_⟩,hs'⟩
    exact ⟨l/s,Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hd).mpr
      (by rw [Nat.mul_div_cancel' hs'];exact hl),ht.ne'⟩,Nat.div_mul_cancel hs'⟩
  · rintro ⟨d,h,rfl⟩
    exact ⟨⟨by rw [mul_comm];exact Nat.mul_dvd_of_dvd_div hd (Nat.dvd_of_mem_divisors h),hn⟩,
      dvd_mul_left _ _⟩

theorem nested_divisors {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → ℕ → R) :
    (∑ l ∈ n.divisors, ∑ s ∈ l.divisors, f s (l/s)) =
      ∑ s ∈ n.divisors, ∑ d ∈ (n/s).divisors, f s d := by
  have he (l) (hl : l ∈ n.divisors) :
      (∑ s ∈ l.divisors, f s (l/s)) =
        ∑ s ∈ n.divisors, if s ∣ l then f s (l/s) else 0 := by
    rw [divisor_inside hl,sum_filter]
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have hp := Nat.pos_of_mem_divisors hs
  have hi : Function.Injective (fun d : ℕ => d*s) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right hp h
  rw [← sum_filter, divisor_outer hs, sum_image hi.injOn]
  exact sum_congr rfl fun d _ => by rw [Nat.mul_div_cancel _ hp]

theorem grid_divisors {N n : ℕ} (h : n ∈ Icc 1 N) :
    n.divisors = (Icc 1 N).filter fun d => d ∣ n := by
  ext d
  have hn : 0 < n := (mem_Icc.mp h).1
  rw [mem_filter,Nat.mem_divisors]
  refine ⟨fun hd => ⟨?_,hd.1⟩,fun hd => ⟨hd.2,hn.ne'⟩⟩
  exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd.1 hn,
    (Nat.le_of_dvd hn hd.1).trans (mem_Icc.mp h).2⟩

theorem grid_multiples {N s : ℕ} (h : s ∈ Icc 1 N) :
    ((Icc 1 N).filter fun n => s ∣ n) =
      (Icc 1 (N/s)).image (fun d => d*s) := by
  have hs : 0 < s := (mem_Icc.mp h).1
  ext n
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hn,hd⟩
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    exact ⟨n/s,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hd) hs,Nat.div_le_div_right h2⟩,
      Nat.div_mul_cancel hd⟩
  · rintro ⟨d,h1,rfl⟩
    obtain ⟨hl,hr⟩ := mem_Icc.mp h1
    exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hl hs,(Nat.le_div_iff_mul_le hs).mp hr⟩,
      dvd_mul_left _ _⟩

theorem divisor_grid {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → ℕ → R) :
    (∑ n ∈ Icc 1 N, ∑ s ∈ n.divisors, f s (n/s)) =
    ∑ s ∈ Icc 1 N, ∑ d ∈ Icc 1 (N/s), f s d := by
  have he (n) (hn : n ∈ Icc 1 N) :
      (∑ s ∈ n.divisors, f s (n/s)) =
        ∑ s ∈ Icc 1 N, if s ∣ n then f s (n/s) else 0 := by
    rw [grid_divisors hn,sum_filter]
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have hp : 0 < s := (mem_Icc.mp hs).1
  have hi : Function.Injective (fun d : ℕ => d*s) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right hp h
  rw [← sum_filter,grid_multiples hs,sum_image hi.injOn]
  exact sum_congr rfl fun d _ => by rw [Nat.mul_div_cancel _ hp]

theorem divisor_grid_full {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → ℕ → ℕ → R)
    (hf : ∀ n s d, N < n → f n s d = 0) :
    (∑ n ∈ Icc 1 N, ∑ s ∈ n.divisors, f n s (n/s)) =
    ∑ s ∈ Icc 1 N, ∑ d ∈ Icc 1 N, f (d*s) s d := by
  have he (n) (_ : n ∈ Icc 1 N) :
      ∑ s ∈ n.divisors, f n s (n/s) = ∑ s ∈ n.divisors, f (n/s*s) s (n/s) :=
    sum_congr rfl fun s hs => by rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hs)]
  rw [sum_congr rfl he,divisor_grid N (fun s d => f (d*s) s d)]
  refine sum_congr rfl fun s hs => ?_
  have hp : 0 < s := (mem_Icc.mp hs).1
  refine sum_subset (Icc_subset_Icc le_rfl (Nat.div_le_self _ _)) (fun d hd h => ?_)
  exact hf _ _ _ (lt_of_not_ge (fun hu => h (mem_Icc.mpr
    ⟨(mem_Icc.mp hd).1,(Nat.le_div_iff_mul_le hp).mpr hu⟩)))

end K3
end

/-! Exact decomposition of (6.1) into a sum over progressions and
a sum over products. The second coefficient depends on k alone.
All divisor sums at n=0 are empty. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace K3

def smallMu (N i s : ℕ) : ℝ :=
  if initialSmall (power N (meshT i)) (power N gamma) s then mu s else 0

def stopMu (N i s : ℕ) : ℝ :=
  if stopping (power N (meshT i)) (power N gamma) s then mu s else 0

def roughDiv (N i d : ℕ) : ℝ :=
  if above (power N (meshT i)) d then mu d * cStar i (Real.log d/logn N) else 0

def factorSum (N i m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, roughDiv N i d

def firstCoeff (N i l : ℕ) : ℝ :=
  ∑ s ∈ l.divisors, smallMu N i s * roughDiv N i (l/s)

def secondCoeff (N i s k : ℕ) : ℝ :=
  if above (threshold (power N (meshT i)) s) k then stopMu N i s * factorSum N i k else 0

def logWindow (N n : ℕ) : ℝ := if inWindow N n then logn N else 0

theorem factorSum_prime {N i n : ℕ} (h : above (power N (meshT i)) n) :
    factorSum N i n = divisorSum N i n := by
  exact sum_congr rfl fun _ hd =>
    ite_eq_left (h.dvd (Nat.dvd_of_mem_divisors hd))

theorem remove_below {N i n s : ℕ} (hd : s ∈ n.divisors)
    (hb : below (power N (meshT i)) s) :
    factorSum N i (n/s) = factorSum N i n := by
  have hs := Nat.dvd_of_mem_divisors hd
  have hp : 0 < n/s := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) hs)
    (Nat.pos_of_mem_divisors hd)
  refine sum_subset ?_ ?_
  · intro d h
    exact Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_divisors h).trans (Nat.div_dvd_of_dvd hs),(Nat.mem_divisors.mp hd).2⟩
  · intro d hn he
    rw [roughDiv,ite_eq_right]
    intro ha
    have h : d ∣ n/s*s := by
      rw [Nat.div_mul_cancel hs]
      exact Nat.dvd_of_mem_divisors hn
    exact he (Nat.mem_divisors.mpr ⟨(above.coprime ha hb).dvd_of_dvd_mul_right h,hp.ne'⟩)

theorem first_sum (N i n : ℕ) :
    (∑ l ∈ n.divisors, firstCoeff N i l) =
    (∑ s ∈ n.divisors, smallMu N i s) * factorSum N i n := by
  unfold firstCoeff
  rw [nested_divisors n (fun s d => smallMu N i s * roughDiv N i d),sum_mul]
  refine sum_congr rfl fun s hs => ?_
  rw [← mul_sum]
  change smallMu N i s * factorSum N i (n/s) = _
  unfold smallMu
  split
  · rename_i h
    rw [remove_below hs h.1]
  · rw [zero_mul,zero_mul]

theorem second_sum (N i n : ℕ) :
    (∑ s ∈ n.divisors, secondCoeff N i s (n/s)) =
      (∑ s ∈ n.divisors, if stopping (power N (meshT i)) (power N gamma) s ∧
        clean (power N (meshT i)) s n then mu s else 0) * factorSum N i n := by
  rw [sum_mul]
  refine sum_congr rfl fun s hs => ?_
  by_cases h : stopping (power N (meshT i)) (power N gamma) s
  · rw [secondCoeff,stopMu,ite_eq_left h,remove_below hs h.1,clean]
    simp only [h,true_and,ite_mul,zero_mul]
  · simp [secondCoeff,stopMu,h]

theorem W_point (N i n : ℕ) (hn : 0 < n) (hD : 1 < power N gamma) :
    W N i n =
    (∑ l ∈ n.divisors, logWindow N n * firstCoeff N i l) +
    (∑ s ∈ n.divisors, logWindow N n * secondCoeff N i s (n/s)) := by
  rw [← mul_sum,← mul_sum,← mul_add,first_sum,second_sum,← add_mul]
  unfold smallMu
  rw [stopped_identity n hn.ne' _ _ hD]
  have he : rough N (meshT i) n ↔
      inWindow N n ∧ above (power N (meshT i)) n := Iff.rfl
  by_cases ha : above (power N (meshT i)) n
  · rw [factorSum_prime ha]
    by_cases hw : inWindow N n <;> simp [W,flag,logWindow,he,hw,ha]
  · simp [W,flag,logWindow,he,ha]

def earlyPart (N i : ℕ) (x : Torus) : ℂ :=
  ∑ l ∈ Icc 1 N, ∑ k ∈ Icc 1 N,
    ((logWindow N (k*l) * firstCoeff N i l:ℝ):ℂ) * wave ((k*l:ℕ):ℤ) x

def latePart (N i : ℕ) (x : Torus) : ℂ :=
  ∑ s ∈ Icc 1 N, ∑ k ∈ Icc 1 N,
    ((logWindow N (k*s) * secondCoeff N i s k:ℝ):ℂ) * wave ((k*s:ℕ):ℤ) x

theorem W_zero (N i : ℕ) : W N i 0 = 0 := by
  simp [W,divisorSum]

theorem W_split (N i : ℕ) (hD : 1 < power N gamma) :
    poly N (W N i) = earlyPart N i + latePart N i := by
  let a := fun (n l _k : ℕ) x =>
    ((logWindow N n * firstCoeff N i l:ℝ):ℂ) * wave n x
  let b := fun (n s k : ℕ) x =>
    ((logWindow N n * secondCoeff N i s k:ℝ):ℂ) * wave n x
  funext x
  have ha (n l k : ℕ) (hn : N < n) : a n l k x = 0 := by
    simp [a,logWindow,inWindow,not_le.mpr hn]
  have hb (n s k : ℕ) (hn : N < n) : b n s k x = 0 := by
    simp [b,logWindow,inWindow,not_le.mpr hn]
  rw [Pi.add_apply]
  have h1 : earlyPart N i x = ∑ n ∈ Icc 1 N, ∑ l ∈ n.divisors, a n l (n/l) x :=
    (divisor_grid_full N (fun n l k => a n l k x) ha).symm
  have h2 : latePart N i x = ∑ n ∈ Icc 1 N, ∑ s ∈ n.divisors, b n s (n/s) x :=
    (divisor_grid_full N (fun n s k => b n s k x) hb).symm
  rw [h1,h2,← sum_add_distrib,poly,show range (N+1) = Icc 0 N by ext;simp,
    ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N),W_zero,Complex.ofReal_zero,zero_mul,zero_add,
    show Ioc 0 N = Icc 1 N by ext k;simp;omega]
  refine sum_congr rfl fun n hn => ?_
  rw [W_point _ _ n (mem_Icc.mp hn).1 hD]
  simp only [a,b,Complex.ofReal_add,Complex.ofReal_sum,add_mul,sum_mul]

theorem early_cont (N i : ℕ) : Continuous (earlyPart N i) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_wave _)

theorem late_cont (N i : ℕ) : Continuous (latePart N i) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_wave _)

end K3
end

/-! Bounds and support of the coefficients in the two pieces of W. -/
noncomputable section
open Finset Filter
namespace K3

theorem smallMu_le (N i s : ℕ) : |smallMu N i s| ≤ 1 := by
  unfold smallMu
  split
  · exact mu_le _
  · norm_num

theorem stopMu_le (N i s : ℕ) : |stopMu N i s| ≤ 1 := by
  unfold stopMu
  split
  · exact mu_le _
  · norm_num

theorem roughDiv_le (N i d : ℕ) : |roughDiv N i d| ≤ 1 := by
  unfold roughDiv
  split
  · have hc := cStar_bound i (Real.log d/logn N)
    rw [abs_mul,abs_of_nonneg hc.1]
    exact (mul_le_of_le_one_left hc.1 (mu_le d)).trans hc.2.le
  · norm_num

theorem factorSum_le (N i m : ℕ) : |factorSum N i m| ≤ m.divisors.card := by
  unfold factorSum
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum (fun d _ => roughDiv_le N i d)).trans_eq (by simp)

theorem firstCoeff_le (N i l : ℕ) : |firstCoeff N i l| ≤ l.divisors.card := by
  unfold firstCoeff
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b:=∑ _s ∈ l.divisors,(1:ℝ)) (sum_le_sum fun s _ => ?_) (by simp)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (smallMu_le _ _ _)).trans (roughDiv_le _ _ _)

theorem roughDiv_support {N i d : ℕ} (hn : 0 < N) (hl : 0 < logn N)
    (h : roughDiv N i d ≠ 0) : (d:ℝ) < power N (meshH i) := by
  by_contra! he
  have hp := power_pos hn (meshH i)
  have hh := Real.log_le_log hp he
  rw [power,Real.log_rpow (by positivity)] at hh
  have hc : meshH i ≤ Real.log d / logn N := (le_div_iff₀ hl).mpr hh
  exact h (by simp [roughDiv,cStar_out hc])

theorem smallMu_support {N i s : ℕ} (h : smallMu N i s ≠ 0) :
    (s:ℝ) < power N gamma := by
  unfold smallMu at h
  split at h
  · rename_i hh
    exact hh.2.2
  · exact (h rfl).elim

theorem first_support {N i l : ℕ} (hn : 0 < N) (hl : 0 < logn N)
    (h : firstCoeff N i l ≠ 0) :
    (l:ℝ) ≤ power N (meshH i + gamma) := by
  obtain ⟨s,hs,he⟩ := exists_ne_zero_of_sum_ne_zero h
  have h1 := smallMu_support (left_ne_zero_of_mul he)
  have h2 := roughDiv_support hn hl (right_ne_zero_of_mul he)
  have hv := mul_le_mul h2.le h1.le (Nat.cast_nonneg _) (power_nonneg _ _)
  rw [← Nat.cast_mul,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hs),
    power_mul hn] at hv
  exact hv

def firstLimit (N i : ℕ) := min N ⌊power N (meshH i + gamma)⌋₊

theorem firstLimit_le (N i : ℕ) : firstLimit N i ≤ N := min_le_left _ _

theorem firstLimit_bound (N i : ℕ) :
    (firstLimit N i:ℝ) ≤ power N (meshH i + gamma) :=
  (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (power_nonneg _ _))

theorem above_limit {N i l : ℕ} (hn : 0 < N) (hl : 0 < logn N) (h : l ≤ N)
    (hm : firstLimit N i < l) : firstCoeff N i l = 0 := by
  by_contra hc
  exact hm.not_ge (le_min h (Nat.le_floor (first_support hn hl hc)))

theorem stopMu_support {N i s : ℕ} (hn : 0 < N) (hD : 1 < power N gamma)
    (h : stopMu N i s ≠ 0) :
    power N gamma ≤ (s:ℝ) ∧ (s:ℝ) < power N (meshT i + gamma) := by
  unfold stopMu at h
  split at h
  · rename_i hh
    have he := stop_size hD hh
    rw [power_mul hn,add_comm gamma] at he
    exact he
  · exact (h rfl).elim

end K3
end

/-! The type I sum of (6.7) is a difference of two progression sums
with the same outer coefficient. The lower cut is rounded down. -/
noncomputable section
open Filter Finset
namespace K3

def lowerEnd (N : ℕ) := min N ⌊(N:ℝ)/(logn N)^10⌋₊

theorem lowerEnd_le (N : ℕ) : lowerEnd N ≤ N := min_le_left _ _

theorem window_iff (N n : ℕ) :
    inWindow N n ↔ n ≤ N ∧ lowerEnd N < n := by
  unfold inWindow lowerEnd
  rw [min_lt_iff,Nat.floor_lt (by positivity)]
  unfold logn
  exact ⟨fun h => ⟨h.1,Or.inr h.2⟩, fun h => ⟨h.1,h.2.resolve_left (not_lt.mpr h.1)⟩⟩

theorem window_sub (N n : ℕ) :
    logWindow N n =
      (if n ≤ N then logn N else 0) - (if n ≤ lowerEnd N then logn N else 0) := by
  rw [logWindow,window_iff]
  by_cases h : n ≤ lowerEnd N
  · simp [h,h.trans (lowerEnd_le _),not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

theorem sample_wave {d A N : ℕ} (hd : 0 < d) (ha : A ≤ N) (c : ℝ) (x : Torus) :
    (∑ k ∈ Icc 1 N, (((if k*d ≤ A then c else 0):ℝ):ℂ)*wave ((k*d:ℕ):ℤ) x) =
       (c:ℂ)*block d (A/d) x := by
  have he : (Icc 1 N).filter (fun k => k*d ≤ A) = Icc 1 (A/d) := by
    ext k
    rw [mem_filter,mem_Icc,mem_Icc, ← Nat.le_div_iff_mul_le hd]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,h.2.trans ((Nat.div_le_self _ _).trans ha)⟩,h.2⟩⟩
  simp only [apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul,← sum_filter,
    he,Nat.cast_mul,block,mul_sum]

theorem sample_window {N d : ℕ} (hd : 0 < d) (c : ℝ) (x : Torus) :
    (∑ k ∈ Icc 1 N, ((logWindow N (k*d) * c : ℝ):ℂ)*wave ((k*d:ℕ):ℤ) x) =
      ((logn N*c:ℝ):ℂ)*(block d (N/d) x - block d (lowerEnd N/d) x) := by
  simp only [window_sub,sub_mul,ite_mul,zero_mul,Complex.ofReal_sub,sum_sub_distrib]
  rw [sample_wave hd le_rfl, sample_wave hd (lowerEnd_le N),mul_sub]

theorem early_eq {N i : ℕ} (hn : 0 < N) (hl : 0 < logn N) (x : Torus) :
    earlyPart N i x =
    ∑ d ∈ Icc 1 (firstLimit N i), ((logn N * firstCoeff N i d : ℝ):ℂ) *
      (block d (N/d) x - block d (lowerEnd N/d) x) := by
  have he := fun d (hd : d ∈ Icc 1 N) =>
    sample_window (N:=N) (d:=d) (mem_Icc.mp hd).1 (firstCoeff N i d) x
  unfold earlyPart
  rw [sum_congr rfl he]
  symm
  refine sum_subset (Icc_subset_Icc le_rfl (firstLimit_le N i)) ?_
  intro d hd h
  have hh := mem_Icc.mp hd
  have hk : firstLimit N i < d := lt_of_not_ge fun hu => h (mem_Icc.mpr ⟨hh.1,hu⟩)
  rw [above_limit hn hl hh.2 hk,mul_zero,Complex.ofReal_zero,zero_mul]

theorem progression_cut {N K A : ℕ} (hn : 0 < N) (hl : 1 ≤ logn N) (ha : A ≤ N) (x : Torus) :
    (∑ j ∈ Icc 1 K, ‖block j (A/j) x‖) ≤
    61*logn N * ((K:ℝ) + (N:ℝ)/arcB N x) :=
  block_sum_le hn hl x _ fun _ _ => (Nat.mul_div_le _ _).trans ha

theorem early_bound {N i : ℕ} (hn : 0 < N) (hl : 1 ≤ logn N) (x : Torus)
    {U : ℝ} (hu : 0 ≤ U)
    (ht : ∀ d : ℕ, 0 < d → d ≤ N → (d.divisors.card:ℝ) ≤ U) :
    ‖earlyPart N i x‖ ≤ 122*(logn N)^2*U *
      ((firstLimit N i:ℝ) + (N:ℝ)/arcB N x) := by
  have hp := zero_lt_one.trans_le hl
  rw [early_eq hn hp]
  apply (norm_sum_le _ _).trans
  have hv (d : ℕ) (hd : d ∈ Icc 1 (firstLimit N i)) :
      ‖((logn N * firstCoeff N i d : ℝ):ℂ)*(block d (N/d) x - block d (lowerEnd N/d) x)‖ ≤
      (logn N*U)*(‖block d (N/d) x‖ + ‖block d (lowerEnd N/d) x‖) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hp]
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      ((firstCoeff_le _ _ _).trans (ht d h1 (h2.trans (firstLimit_le _ _)))) hp.le)
      (norm_sub_le _ _) (norm_nonneg _) (mul_nonneg hp.le hu)
  refine (sum_le_sum hv).trans ?_
  rw [← mul_sum,sum_add_distrib]
  have h1 := progression_cut (K:=firstLimit N i) hn hl le_rfl x
  have h2 := progression_cut (K:=firstLimit N i) hn hl (lowerEnd_le N) x
  exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg hp.le hu)).trans_eq (by ring)

theorem early_estimate (i : ℕ) : TypeIPoint i (fun N => earlyPart N i) := by
  refine ⟨fun _ => early_cont _ _,?_⟩
  intro e he
  let a := min e gamma
  have ha : 0 < a := lt_min he gamma_pos
  have hb := half_pos ha
  filter_upwards [absorb_log 2 122 hb,tau_uniform hb 1 le_rfl,logn_top.eventually
    (eventually_ge_atTop 1),eventually_gt_atTop 0] with N h1 ht hl hn
  intro x
  have hu : 122*(logn N)^2 * power N (a/2) ≤ power N a :=
    (mul_le_mul_of_nonneg_right h1 (power_nonneg _ _)).trans_eq (by rw [power_mul hn,add_halves])
  have hv (d : ℕ) (hd : 0 < d) (h : d ≤ N) : (d.divisors.card:ℝ) ≤ power N (a/2) := by
    simpa only [pow_one] using ht d hd h
  have hx := B_pos N x
  refine (early_bound hn hl x (power_nonneg _ _) hv).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · apply (mul_le_mul hu (firstLimit_bound _ _) (Nat.cast_nonneg _) (power_nonneg _ _)).trans
    rw [power_mul hn]
    exact power_mono hn (by linarith only [show a ≤ gamma from min_le_right _ _])
  · rw [← mul_div_assoc,envelope]
    apply div_le_div_of_nonneg_right _ hx.le
    rw [mul_comm]
    have h := mul_le_mul_of_nonneg_left (hu.trans (power_mono hn (min_le_left e gamma)))
      (Nat.cast_nonneg (α:=ℝ) N)
    exact h.trans_eq (by rw [Real.rpow_add (by positivity),Real.rpow_one])

end K3
end

/-! Dyadic partitions of the rectangles in §6. The lower endpoint in s
is the ceiling of the stopping level. Degenerate and empty boxes cost zero. -/
noncomputable section
open Finset
namespace K3

def depth (N : ℕ) := Nat.log 2 (N+1) + 1

def lowerStop (N : ℕ) := ⌈power N gamma⌉₊

theorem depth_lt (N : ℕ) : N+1 < 2^depth N :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N+1)

theorem lowerStop_pos {N : ℕ} (hn : 0 < N) : 0 < lowerStop N :=
  Nat.ceil_pos.mpr (power_pos hn _)

theorem dyadic_sum {R : Type*} [AddCommMonoid R] (a d : ℕ) (f : ℕ → R) :
    ∑ n ∈ Ico a (2^d*a), f n =
      ∑ j ∈ range d, ∑ n ∈ interval (2^j*a), f n := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ha : a ≤ 2^d*a := Nat.le_mul_of_pos_left _ (by positivity)
    rw [sum_range_succ,← ih,interval,pow_succ',mul_assoc,
      sum_Ico_consecutive _ ha (by omega)]

theorem sum_boxes {R : Type*} [AddCommMonoid R] (N a : ℕ) (ha : 0 < a) (f : ℕ → R)
    (hl : ∀ n, 1 ≤ n → n < a → f n = 0) (hh : ∀ n, N < n → f n = 0) :
    ∑ n ∈ Icc 1 N, f n = ∑ j ∈ range (depth N), ∑ n ∈ interval (2^j*a), f n := by
  have hm : N+1 ≤ 2^depth N*a := (depth_lt N).le.trans (Nat.le_mul_of_pos_right _ ha)
  rw [← dyadic_sum]
  calc
    _ = ∑ n ∈ Ico 1 (2^depth N*a), f n := by
      apply sum_subset
      · intro n h
        obtain ⟨h1,h2⟩ := mem_Icc.mp h
        exact mem_Ico.mpr ⟨h1,by omega⟩
      · intro n hn he
        rw [mem_Ico] at hn
        rw [mem_Icc] at he
        exact hh n (by omega)
    _ = _ := by
      symm
      apply sum_subset
      · intro n h
        obtain ⟨h1,h2⟩ := mem_Ico.mp h
        exact mem_Ico.mpr ⟨le_trans ha h1,h2⟩
      · intro n hn he
        rw [mem_Ico] at hn he
        exact hl n hn.1 (by omega)

def lateWeight (N i k s : ℕ) (x : Torus) :=
  ((logWindow N (k*s) * secondCoeff N i s k:ℝ):ℂ) * wave ((k*s:ℕ):ℤ) x

theorem late_out {N i k s : ℕ} (h : N < k*s) (x : Torus) : lateWeight N i k s x = 0 := by
  simp [lateWeight,logWindow,inWindow,h.not_ge]

theorem late_zero {N i k s : ℕ} (h : stopMu N i s = 0) (x : Torus) :
    lateWeight N i k s x = 0 := by simp [lateWeight,secondCoeff,h]

theorem late_below {N i k s : ℕ} (h : s < lowerStop N) (x : Torus) :
    lateWeight N i k s x = 0 := by
  apply late_zero
  have hu : ¬stopping (power N (meshT i)) (power N gamma) s :=
    fun ht => h.not_ge (Nat.ceil_le.mpr ht.2.2.1)
  rw [stopMu,ite_eq_right hu]

def boxSum (N i M Z : ℕ) (x : Torus) :=
  ∑ k ∈ interval M, ∑ s ∈ interval Z, lateWeight N i k s x

theorem boxes_eq {N : ℕ} (hn : 0 < N) (i : ℕ) (x : Torus) :
    latePart N i x = ∑ j ∈ range (depth N), ∑ l ∈ range (depth N),
      boxSum N i (2^j) (2^l * lowerStop N) x := by
  have hk : ∀ k ∈ Icc 1 N,
      (∑ s ∈ Icc 1 N, lateWeight N i k s x) =
        ∑ l ∈ range (depth N), ∑ s ∈ interval (2^l*lowerStop N), lateWeight N i k s x := by
    intro k hk
    apply sum_boxes N _ (lowerStop_pos hn)
    · exact fun _ _ h => late_below h x
    · exact fun s h => late_out (h.trans_le (Nat.le_mul_of_pos_left _ (mem_Icc.mp hk).1)) x
  let f := fun k => ∑ l ∈ range (depth N), ∑ s ∈ interval (2^l*lowerStop N), lateWeight N i k s x
  have hhi (k : ℕ) (h : N < k) : f k = 0 :=
    sum_eq_zero fun _ _ => sum_eq_zero fun s hs =>
      late_out (h.trans_le (Nat.le_mul_of_pos_right _ (interval_pos hs))) x
  have he := sum_boxes N 1 one_pos f (fun _ h h' => (h'.not_ge h).elim) hhi
  unfold latePart
  rw [sum_comm]
  change ∑ k ∈ Icc 1 N, ∑ s ∈ Icc 1 N, lateWeight N i k s x = _
  rw [sum_congr rfl hk,he]
  simp only [f,boxSum,mul_one]
  exact sum_congr rfl fun _ _ => sum_comm

end K3
end

/-! Exact separation of ks in I and of the two least prime factors
in the stopped term. The equality at the lower endpoint is excluded. -/
noncomputable section
open Finset
open scoped Classical
namespace K3

def gridSum (M Z : ℕ) (a b : ℕ → ℂ) (w : MatrixWeight) (x : Torus) :=
  ∑ k ∈ interval M, ∑ s ∈ interval Z, a k * b s * w k s * wave ((k*s:ℕ):ℤ) x

theorem grid_rectangles {N i M Z : ℕ} {a b : ℕ → ℂ} (hm : 0 < M) (hmz : M*Z ≤ N)
    (hz : BlockRange N i Z)
    (ha : ∀ k ∈ interval M, ‖a k‖ ≤ power N sigmaScale)
    (hb : ∀ s ∈ interval Z, ‖b s‖ ≤ power N sigmaScale)
    {w : MatrixWeight} {A : ℝ} (hw : SeparableWeight w A) :
    Rectangles N i (gridSum M Z a b w) A := by
  induction hw with
  | zero =>
    have he : gridSum M Z a b 0 = 0 := by funext x;simp [gridSum]
    rw [he]
    exact Rectangles.zero
  | rank u v hu hv =>
    let r : Rectangle := ⟨M,Z,fun k => a k*u k,fun s => b s*v s⟩
    have hr : r.Good N i := by
      refine ⟨hm,hmz,hz,fun k hk => ?_,fun s hs => ?_⟩
      · change ‖a k*u k‖ ≤ _
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hu k)).trans (ha k hk)
      · change ‖b s*v s‖ ≤ _
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hv s)).trans (hb s hs)
    have he : gridSum M Z a b (fun k s => u k*v s) = r.sum := by
      funext x
      simp only [gridSum,Rectangle.sum,bilinear,mode,r,mul_sum,wave_index,Nat.cast_mul]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [he]
    exact Rectangles.single _ hr
  | @add f g A B _ _ ih1 ih2 =>
    have he : gridSum M Z a b (f+g) = gridSum M Z a b f + gridSum M Z a b g := by
      funext x;simp only [gridSum,Pi.add_apply,mul_add,add_mul,sum_add_distrib]
    rw [he]
    exact ih1.add ih2
  | @scale c f A _ ih =>
    have he : gridSum M Z a b (fun k s => c * f k s) =
        fun x => c * gridSum M Z a b f x := by
      funext x
      simp only [gridSum,mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [he]
    exact ih.scale c

def orderRank (N k : ℕ) := if k=1 then N+1 else min (N+1) k.minFac

def cmpProduct (N A : ℕ) : MatrixWeight :=
  geWeight (fun k => A/k) (fun s => min s (N+1))

def cmpFactor (N : ℕ) : MatrixWeight :=
  geWeight (orderRank N) (orderRank N)

def comparison (N : ℕ) : MatrixWeight :=
  fun k s => (cmpProduct N N k s - cmpProduct N (lowerEnd N) k s) * cmpFactor N k s

def comparisonCost (N : ℕ) := ((depth N:ℝ)+1 + ((depth N:ℝ)+1)) * ((depth N:ℝ)+1)

theorem comparisonCost_nonneg (N : ℕ) : 0 ≤ comparisonCost N := by
  unfold comparisonCost;positivity

theorem sep_cmpProduct (N A : ℕ) (h : A ≤ N) :
    SeparableWeight (cmpProduct N A) ((depth N:ℝ)+1) := by
  refine sep_ge (depth N) ?_ ?_
  · exact fun k => ((Nat.div_le_self _ _).trans h).trans_lt
      (lt_trans (Nat.lt_succ_self _) (depth_lt N))
  · exact fun s => (min_le_right _ _).trans_lt (depth_lt N)

theorem sep_cmpFactor (N : ℕ) :
    SeparableWeight (cmpFactor N) ((depth N:ℝ)+1) := by
  have h (k : ℕ) : orderRank N k < 2^depth N := by
    refine lt_of_le_of_lt ?_ (depth_lt N)
    unfold orderRank
    split
    · exact le_rfl
    · exact min_le_left _ _
  exact sep_ge (depth N) h h

theorem separable_comparison (N : ℕ) : SeparableWeight (comparison N) (comparisonCost N) :=
  (separable_sub (sep_cmpProduct N N le_rfl) (sep_cmpProduct N (lowerEnd N) (lowerEnd_le N))).mul
    (sep_cmpFactor N)

theorem compare_product {N A k s : ℕ} (ha : A ≤ N) (hk : 0 < k) (_hs : s ≤ N) :
    cmpProduct N A k s = if k*s ≤ A then 1 else 0 := by
  have hv : min s (N+1) ≤ A/k ↔ k*s ≤ A := by
    rw [min_le_iff,Nat.le_div_iff_mul_le hk,mul_comm s k]
    have h0 : ¬N+1 ≤ A/k := not_le_of_gt
      (Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans ha))
    exact or_iff_left h0
  simp only [cmpProduct,geWeight,hv]

theorem orderRank_val {N n : ℕ} (hn : 0 < n) (hm : n ≤ N) (hne : n ≠ 1) :
    orderRank N n = n.minFac := by
  have h := Nat.minFac_le hn
  rw [orderRank,ite_eq_right hne,min_eq_right (by omega)]

theorem compare_factor {N k s i : ℕ} (hk : 0 < k) (hs : 0 < s)
    (hkN : k ≤ N) (hsN : s ≤ N) (hne : s ≠ 1) :
    cmpFactor N k s =
      if above (threshold (power N (meshT i)) s) k then (1:ℂ) else 0 := by
  classical
  have h : above (threshold (power N (meshT i)) s) k ↔ orderRank N s ≤ orderRank N k := by
    rw [threshold,ite_eq_right hne,orderRank_val hs hsN hne]
    by_cases he : k=1
    · subst k
      have hu := (Nat.minFac_le hs).trans hsN
      exact iff_of_true (above_one _) (by simp [orderRank];omega)
    · rw [orderRank_val hk hkN he]
      constructor
      · intro ha
        exact_mod_cast ha _ (Nat.minFac_prime he) (Nat.minFac_dvd _)
      · intro hu p hp hd
        exact_mod_cast hu.trans (Nat.minFac_le_of_dvd hp.two_le hd)
  simp only [cmpFactor,geWeight,h]

end K3
end

/-! Applying the two comparisons to the exact coefficients of W. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace K3

def leftFactor (N i k : ℕ) : ℂ :=
  if k ≤ N then ((logn N * factorSum N i k:ℝ):ℂ) else 0
def rightFactor (N i s : ℕ) : ℂ :=
  if s ≤ N then (stopMu N i s:ℂ) else 0

theorem left_bound :
    ∀ᶠ N : ℕ in atTop, ∀ i k : ℕ, 0 < k → ‖leftFactor N i k‖ ≤ power N sigmaScale := by
  have hp := half_pos sigma_pos
  filter_upwards [absorb_log 1 1 hp,tau_uniform hp 1 le_rfl,eventually_gt_atTop 0]
    with N hl ht hn
  intro i k hk
  rw [leftFactor]
  split
  · rename_i h
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.log_natCast_nonneg _)]
    have h1 := ht k hk h
    simp only [pow_one,one_mul] at hl h1
    exact (mul_le_mul hl ((factorSum_le _ _ _).trans h1) (abs_nonneg _) (power_nonneg _ _)).trans_eq
      (by rw [power_mul hn,add_halves])
  · rw [norm_zero]; exact power_nonneg _ _

theorem right_bound {N : ℕ} (hn : 0 < N) (i s : ℕ) :
    ‖rightFactor N i s‖ ≤ power N sigmaScale := by
  have h : 1 ≤ power N sigmaScale :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N from hn)) sigma_pos.le
  rw [rightFactor]
  split
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact (stopMu_le _ _ _).trans h
  · rw [norm_zero];exact power_nonneg _ _

theorem logWindow_complex {N k s : ℕ} (hk : 0 < k) (hs : s ≤ N) :
    (logWindow N (k*s):ℂ) = (logn N : ℂ) *
       (cmpProduct N N k s - cmpProduct N (lowerEnd N) k s) := by
  rw [window_sub,compare_product le_rfl hk hs,compare_product (lowerEnd_le _) hk hs]
  split_ifs <;> simp

theorem stop_not_one {N i s : ℕ} (hD : 1 < power N gamma) (hd : stopMu N i s ≠ 0) :
    s ≠ 1 := by
  intro h
  have hx : ¬ stopping (power N (meshT i)) (power N gamma) s := by
    intro hs
    have hg := hs.2.2.1
    rw [h,Nat.cast_one] at hg
    exact hD.not_ge hg
  exact hd (ite_eq_right hx)

theorem late_entry {N i k s : ℕ} (hk : 0 < k) (hs : 0 < s)
    (hD : 1 < power N gamma) (x : Torus) :
    lateWeight N i k s x = leftFactor N i k * rightFactor N i s *
      comparison N k s * wave ((k*s:ℕ):ℤ) x := by
  by_cases hkN : k ≤ N
  case neg =>
    rw [late_out ((lt_of_not_ge hkN).trans_le (Nat.le_mul_of_pos_right _ hs))]
    simp [leftFactor,hkN]
  by_cases hsN : s ≤ N
  case neg =>
    rw [late_out ((lt_of_not_ge hsN).trans_le (Nat.le_mul_of_pos_left _ hk))]
    simp [rightFactor,hsN]
  by_cases hd : stopMu N i s = 0
  · rw [late_zero hd]; simp [rightFactor,hd]
  have h1 := stop_not_one hD hd
  rw [lateWeight,Complex.ofReal_mul,logWindow_complex hk hsN,comparison,
    compare_factor (i:=i) hk hs hkN hsN h1,secondCoeff,leftFactor,rightFactor,
    ite_eq_left hkN,ite_eq_left hsN]
  split <;> push_cast <;> ring

theorem box_eq {N i M Z : ℕ} (hD : 1 < power N gamma) :
    boxSum N i M Z = gridSum M Z (leftFactor N i) (rightFactor N i) (comparison N) := by
  funext x
  exact sum_congr rfl fun k hk => sum_congr rfl fun s hs =>
    late_entry (interval_pos hk) (interval_pos hs) hD x

theorem box_case {N i M Z : ℕ} (hD : 1 < power N gamma) (hn : 0 < N)
    (hl : power N gamma ≤ (Z:ℝ)) :
    boxSum N i M Z = 0 ∨ M*Z ≤ N ∧ BlockRange N i Z := by
  by_cases hm : M*Z ≤ N
  case neg =>
    left
    funext x
    exact sum_eq_zero fun k hk => sum_eq_zero fun s hs =>
      late_out ((lt_of_not_ge hm).trans_le
        (Nat.mul_le_mul (mem_Ico.mp hk).1 (mem_Ico.mp hs).1)) x
  by_cases hu : (Z:ℝ) ≤ power N (meshT i + kSmall)
  · exact Or.inr ⟨hm,hl,hu⟩
  left
  funext x
  apply sum_eq_zero
  intro k _
  apply sum_eq_zero
  intro s hs
  apply late_zero
  by_contra he
  have hp := (stopMu_support hn hD he).2
  have hg : gamma ≤ kSmall := by norm_num [gamma,kSmall]
  exact hu ((Nat.cast_le.mpr (mem_Ico.mp hs).1).trans
    (hp.le.trans (power_mono hn (by linarith only [hg]))))

theorem box_cost {N : ℕ} (hn : 0 < N) (hD : 1 < power N gamma)
    (ha : ∀ i k : ℕ, 0 < k → ‖leftFactor N i k‖ ≤ power N sigmaScale)
    (i j l : ℕ) :
    Rectangles N i (boxSum N i (2^j) (2^l * lowerStop N)) (comparisonCost N) := by
  have hl : power N gamma ≤ ((2^l * lowerStop N:ℕ):ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by positivity)))
  rcases box_case (i:=i) (M:=2^j) hD hn hl with he|⟨hm,hz⟩
  · rw [he]
    exact Rectangles.zero.weaken (comparisonCost_nonneg _)
  · rw [box_eq hD]
    exact grid_rectangles (by positivity) hm hz
      (fun k hk => ha i k (interval_pos hk)) (fun s _ => right_bound hn i s)
      (separable_comparison _)

end K3
end

/-! Summing the estimates for the two comparisons completes the
decomposition of the actual divisor sum W into types I and II. -/
noncomputable section
open Filter Finset
namespace K3

theorem depth_bound {N : ℕ} (hn : 0 < N) (hl : 1 ≤ logn N) :
    (depth N:ℝ) ≤ 6 * logn N := by
  have hp : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hn)
  have hr : logn N ≤ logn (N+1) := Real.log_le_log (by positivity)
    (Nat.cast_le.mpr (Nat.le_succ _))
  have hg := natlog_bound le_rfl (Nat.succ_pos N) (hl.trans hr)
  have ht : ((N+1:ℕ):ℝ) ≤ 2*N := by push_cast;linarith
  have hu := Real.log_le_log (by positivity) ht
  rw [Real.log_mul (by norm_num) (by positivity)] at hu
  rw [depth,Nat.cast_add,Nat.cast_one]
  unfold logn at *
  linarith only [hg,hu,hl,Real.log_two_lt_d9]

theorem total_box_cost :
    ∀ᶠ N : ℕ in atTop, (depth N:ℝ)*((depth N:ℝ)*comparisonCost N) ≤ power N sigmaScale := by
  filter_upwards [absorb_log 4 3528 sigma_pos,logn_top.eventually
    (eventually_ge_atTop 1),eventually_gt_atTop 0] with N he hl hn
  have hu := depth_bound hn hl
  have hv : (depth N:ℝ)+1 ≤ 7*logn N := by linarith only [hu,hl]
  have hw : 0 < logn N := zero_lt_one.trans_le hl
  unfold comparisonCost
  calc
    _ ≤ 6*logn N*(6*logn N*((7*logn N+7*logn N)*(7*logn N))) := by gcongr
    _ = 3528*logn N^4 := by ring
    _ ≤ _ := he

theorem late_rectangles (i : ℕ) :
    ∀ᶠ N : ℕ in atTop, Rectangles N i (latePart N i) (power N sigmaScale) := by
  filter_upwards [total_box_cost,left_bound, (power_top gamma_pos).eventually
    (eventually_gt_atTop 1),eventually_gt_atTop 0] with N he ha hD hn
  have hx : latePart N i = fun x =>
      ∑ j ∈ range (depth N), ∑ l ∈ range (depth N),
        boxSum N i (2^j) (2^l * lowerStop N) x := funext (boxes_eq hn i)
  have hr := rect_sum (range (depth N))
    (f:=fun j x => ∑ l ∈ range (depth N), boxSum N i (2^j) (2^l*lowerStop N) x)
    (a:=fun _ => ∑ _l ∈ range (depth N), comparisonCost N) (fun j _ =>
      rect_sum (range (depth N)) (f:=fun l => boxSum N i (2^j) (2^l*lowerStop N))
      (a:=fun _ => comparisonCost N) (fun l _ => box_cost hn hD ha i j l))
  simp only [sum_const,card_range,nsmul_eq_mul] at hr
  rw [hx]
  exact hr.weaken he

theorem decomposition (i : ℕ) : Decomposition i := by
  refine ⟨fun N => earlyPart N i, early_estimate i,?_⟩
  filter_upwards [late_rectangles i,(power_top gamma_pos).eventually
    (eventually_gt_atTop 1)] with N hr hD
  rw [W_split N i hD,add_sub_cancel_left]
  exact hr

end K3
end

/-! Proof of the replacement of the prime weight by Λ in L².
Chebyshev's elementary estimates suffice. -/
noncomputable section
open Filter Finset Chebyshev ArithmeticFunction
open scoped Topology
namespace K3

def lowPoint (N : ℕ) := (N:ℝ)/(logn N)^10
def logCost (N : ℕ) := 200 * (Real.log (logn N) ^ 2 / logn N)

theorem logCost_nonneg (N : ℕ) : 0 ≤ logCost N :=
  mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _))

theorem low_nonneg (N : ℕ) : 0 ≤ lowPoint N := by unfold lowPoint;positivity

theorem logCost_limit : Tendsto logCost atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp logn_top
  unfold logCost
  simpa only [Function.comp_def,one_mul,add_zero,mul_zero] using
    h.const_mul (200:ℝ)

theorem low_log {N n : ℕ} (hn : 0 < logn N)
    (hs : Real.sqrt N ≤ lowPoint N) (hm : lowPoint N < n) :
    logn N / 2 ≤ logn n ∧ logn N - logn n ≤ 10*Real.log (logn N) := by
  have ht : (0:ℝ) < N := by
    have h0 : N ≠ 0 := by intro h; simp [logn,h] at hn
    positivity
  have hl := Real.log_le_log (Real.sqrt_pos.2 ht) (hs.trans hm.le)
  rw [Real.log_sqrt ht.le] at hl
  have hr := Real.log_le_log (show 0 < lowPoint N from div_pos ht (by positivity)) hm.le
  rw [lowPoint,Real.log_div ht.ne' (by positivity),Real.log_pow] at hr
  norm_num at hr
  exact ⟨hl,by unfold logn at *;linarith only [hr]⟩

theorem prime_square_entry {N n : ℕ} (hn : 0 < logn N)
    (hs : Real.sqrt N ≤ lowPoint N) (hp : n.Prime) (h : n ≤ N)
    (hm : lowPoint N < n) :
    (P N n - vonMangoldt n)^2 ≤ logCost N * vonMangoldt n := by
  have hu := low_log hn hs hm
  have hc : admissible N n := ⟨hp,h,hm⟩
  have hi : logn n ≤ logn N := Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast h)
  have h1 := pow_le_pow_left₀ (sub_nonneg.mpr hi) hu.2 2
  have h2 := mul_le_mul_of_nonneg_left hu.1 (logCost_nonneg N)
  rw [P,primeCount,ite_eq_left hc,Nat.cast_one,one_mul,vonMangoldt_apply_prime hp]
  exact h1.trans (le_trans (le_of_eq (by unfold logCost;field_simp;ring :
    (10 * Real.log (logn N))^2 = logCost N * (logn N / 2))) h2)

theorem prime_square_all {N n : ℕ} (hn : 0 < logn N) (hs : Real.sqrt N ≤ lowPoint N)
    (hp : 0 < n) (h : n ≤ N) :
    (P N n - vonMangoldt n)^2 ≤ logCost N * vonMangoldt n +
      logn N * (if (n:ℝ) ≤ lowPoint N then vonMangoldt n else 0) +
      logn N * (if ¬n.Prime then vonMangoldt n else 0) := by
  have h0 := vonMangoldt_nonneg (n:=n)
  have h1 := mul_nonneg (logCost_nonneg N) h0
  have h2 : vonMangoldt n ^2 ≤ logn N * vonMangoldt n := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      (vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast h))) h0
  by_cases hl : (n:ℝ) ≤ lowPoint N
  · have hw : ¬ admissible N n := fun ha => (not_lt.mpr hl) ha.2.2
    rw [P,primeCount,ite_eq_right hw,Nat.cast_zero,zero_mul,zero_sub,neg_sq,ite_eq_left hl]
    exact h2.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left h1)
      (mul_nonneg hn.le (ite_nonneg h0 le_rfl)))
  · rw [ite_eq_right hl,mul_zero,add_zero]
    by_cases hprime : n.Prime
    · rw [ite_eq_right (not_not.mpr hprime),mul_zero,add_zero]
      exact prime_square_entry hn hs hprime h (lt_of_not_ge hl)
    have hw : ¬ admissible N n := fun ha => hprime ha.1
    rw [P,primeCount,ite_eq_right hw,Nat.cast_zero,zero_mul,zero_sub,neg_sq,ite_eq_left hprime]
    exact h2.trans (le_add_of_nonneg_left h1)

theorem S_as_poly (N : ℕ) : S N = poly N vonMangoldt := by
  funext x
  have h : range (N+1) = Icc 0 N := by ext;simp
  rw [poly,h,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
  have ht : Ioc 0 N = Icc 1 N := by ext k; simp;omega
  simp only [ht,S,show vonMangoldt 0 = 0 by simp,Complex.ofReal_zero,zero_mul,zero_add]

theorem prime_square (N : ℕ) (hn : 0 < logn N) (hs : Real.sqrt N ≤ lowPoint N) :
    whole (poly N (P N) - S N) ≤
      logCost N * psi N + logn N * psi (lowPoint N) + logn N * (psi N - theta N) := by
  have hf : poly N (P N) - S N = poly N (fun n => P N n - vonMangoldt n) := by
    rw [S_as_poly]
    exact funext fun x => (poly_sub N _ _ x).symm
  rw [whole,hf,parseval,show range (N+1) = Icc 0 N by ext n;simp,
    ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
  have hp : P N 0 = 0 := by simp [P,primeCount,admissible]
  rw [hp,show vonMangoldt 0 = 0 by simp,sub_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  apply (sum_le_sum (fun n h => prime_square_all hn hs (mem_Ioc.mp h).1 (mem_Ioc.mp h).2)).trans
  have hlu : (∑ n ∈ Ioc 0 N, if (n:ℝ) ≤ lowPoint N then vonMangoldt n else 0) ≤ psi (lowPoint N) := by
    rw [← sum_filter,psi]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
    intro n h
    have he := mem_filter.mp h
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp he.1).1,Nat.le_floor he.2⟩
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  have hr : (∑ n ∈ Ioc 0 N, if ¬n.Prime then vonMangoldt n else 0) = psi N - theta N := by
    rw [psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_filter]
  have hg : ∑ n ∈ Ioc 0 N, vonMangoldt n = psi N := by rw [psi,Nat.floor_natCast]
  rw [hr,hg]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlu hn.le)) le_rfl

end K3


namespace K3

theorem primeCost_small :
    Sublinear fun N => logCost N * psi N := by
  let C := Real.log 4 + 4
  have ha : Tendsto (fun N => logCost N * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using logCost_limit.mul_const C
  intro ε hε
  unfold EventuallyEven
  filter_upwards [ha.eventually (gt_mem_nhds hε)] with N hN _
  have h1 : logCost N * C ≤ ε := le_of_lt hN
  calc
    _ ≤ logCost N * (C * N) := mul_le_mul_of_nonneg_left
      (psi_le_const_mul_self (Nat.cast_nonneg _)) (logCost_nonneg _)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)

theorem lowCost_small :
    Sublinear fun N => logn N * psi (lowPoint N) := by
  let C := Real.log 4 + 4
  have ha : Tendsto (fun N => C / (logn N)^9) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (9:ℕ) ≠ 0)).comp logn_top)
  intro ε hε
  unfold EventuallyEven
  filter_upwards [ha.eventually (gt_mem_nhds hε),logn_pos] with N hN hp _
  have h1 : C / logn N ^9 ≤ ε := le_of_lt hN
  calc
    _ ≤ logn N * (C * lowPoint N) := mul_le_mul_of_nonneg_left
      (psi_le_const_mul_self (low_nonneg _)) hp.le
    _ = (C / logn N ^9) * N := by unfold lowPoint;field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)

theorem powersCost_small :
    Sublinear fun N => logn N * (psi N - theta N) := by
  intro ε hε
  have he : 0 < ε^2 / 4 := by positivity
  unfold EventuallyEven
  filter_upwards [(logn_pow 4).eventually (gt_mem_nhds he),logn_pos,eventually_ge_atTop 1]
    with N hN hp hn _
  have hv : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h1 := (div_le_iff₀ (by linarith : (0:ℝ)<N)).mp
    (show logn N ^4 / (N:ℝ) ≤ ε^2/4 from le_of_lt hN)
  have hr := mul_le_mul_of_nonneg_left (psi_sub_theta_le hv) hp.le
  apply hr.trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  unfold logn at *
  linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) N)]

theorem prime_close : PrimeClose := by
  apply ((primeCost_small.add lowCost_small).add powersCost_small).mono
  unfold EventuallyEven
  filter_upwards [logn_pos,sqrt_cut] with N hn hs _
  exact prime_square N hn hs

end K3
end

/-! Completion of the transfer argument from the estimates on the
unweighted exponential sums and the large-value majorants. No hypothesis
about W, a bilinear sum or a test function remains. -/
noncomputable section
open Finset
namespace K3

def HasTube (q i : ℕ) [NeZero q] : Prop := ∃ e : ℝ, 0 < e ∧ Tube q i e

theorem tests_from_arcs {q i : ℕ} [NeZero q] (hstep : StepBound)
    (hf : FullBound q) (hl : LowApprox q) (hh : HighApprox q i)
    (hu : HasTube q i) (hm : LayerMeasure i) (hc : SpectralCover i) :
    HasTests q i := by
  obtain ⟨e,he,ht⟩ := hu
  have hb := trim_linear hf (approximation prime_close hl hh ht)
  have hw := test_W_of_decomposition he hstep hm hc ht hb (decomposition i)
  exact has_tests hf prime_close hl hh ht hw

theorem ordinary_from_classes {b : ℕ} (hb : 2 ≤ b) (ht : OrderBound b)
    (hc : MixedClasses (primorialOdd b)) (hd : DiagonalClasses (primorialOdd b))
    (hp : PairClasses (primorialOdd b)) :
    MeanArithmetic (primorialOdd b) (fun N => mainD N (primorialOdd b)) :=
  ordinary_from_differences (mixed_diff_classes hc) (difference_law hb ht)
    (pairs_classes hp) (diagonal_combined (primorialOdd_odd _) (diagonal_classes hd))

end K3
end
