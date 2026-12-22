import K3.Sifted.Products
import K3.Sieve.Rosser

/-! # The upper sieve for a translated class -/

/-! A finite form of the upper linear sieve. The only remainder is
the sum of absolute distribution errors over *distinct squarefree*
moduli prime to the exceptional primes. -/
noncomputable section
open Finset
open scoped Classical
namespace K3.Rosser

def moduli (D : ℝ) (L : ℕ) :=
  (Icc 1 ⌊D⌋₊).filter (fun d => Squarefree d ∧ d.Coprime L)

theorem selected_moduli {D : ℝ} (hd : 1 < D) {s : Finset ℕ} {L : ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ ¬p ∣ L) :
    (selected true D s).image modulus ⊆ moduli D L := by
  intro m hm
  obtain ⟨d,h,rfl⟩ := mem_image.mp hm
  have ht : ∀ p ∈ d, p.Prime ∧ ¬p ∣ L :=
    fun p h' => hs _ (mem_powerset.mp (mem_filter.mp h).1 h')
  have hpr : ∀ p ∈ d, p.Prime := fun p hp => (ht p hp).1
  have hm : Squarefree (modulus d) := Orders.squarefree_prime_prod hpr
  have hb := (upper_level hd (fun p hp => (hs p hp).1) h).1
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm.ne_zero,
    Nat.le_floor hb.le⟩,hm,Nat.coprime_of_dvd ?_⟩
  intro p hp hp'
  have hu : p ∈ (modulus d).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hp',hm.ne_zero⟩
  rw [modulus_factors (fun p hp => (hs p hp).1) h] at hu
  exact (ht p hu).2

variable {ι : Type*}

def inProgression (t : Finset ι) (a : ι → ℝ) (m : ι → ℕ) (d : ℕ) :=
  ∑ i ∈ t, a i * hits (m i) d

def discrepancy (t : Finset ι) (a : ι → ℝ) (m : ι → ℕ) (X : ℝ) (d : ℕ) :=
  |inProgression t a m d-X/(d.totient:ℝ)|

def remainderSum (t : Finset ι) (a : ι → ℝ) (m : ι → ℕ) (X D : ℝ) (L : ℕ) :=
  ∑ d ∈ moduli D L, discrepancy t a m X d

theorem signed_progressions (t : Finset ι) (a : ι → ℝ) (m : ι → ℕ) (X D : ℝ)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (up : Bool) :
    (∑ i ∈ t, a i * total up D s (hits (m i))) - X*total up D s primeRate =
      ∑ d ∈ selected up D s,
        sign d * (inProgression t a m (modulus d)-X/(modulus d).totient) := by
  simp only [total_hits hs,total_rate hs,mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  rw [mul_sub,inProgression,mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · ring

theorem signed_bound (t : Finset ι) (a : ι → ℝ) (m : ι → ℕ) (X D : ℝ)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (up : Bool) :
    |(∑ i ∈ t, a i * total up D s (hits (m i))) - X*total up D s primeRate| ≤
      ∑ d ∈ selected up D s, discrepancy t a m X (modulus d) := by
  rw [signed_progressions _ _ _ _ _ hs]
  apply (abs_sum_le_sum_abs _ _).trans_eq
  exact sum_congr rfl fun _ _ => by rw [abs_mul,sign_norm,one_mul];rfl

theorem sift_upper {t : Finset ι} {a : ι → ℝ} (ha : ∀ i ∈ t, 0 ≤ a i)
    (m : ι → ℕ) (X : ℝ) {D : ℝ} (hd : 1 < D)
    {s : Finset ℕ} {L : ℕ} (hs : ∀ p ∈ s, p.Prime ∧ ¬ p ∣ L) :
    ∑ i ∈ t, a i * sift s (m i) ≤ X*total true D s primeRate + remainderSum t a m X D L := by
  have hp : ∀ p ∈ s, p.Prime := fun p h => (hs p h).1
  have h1 := (abs_le.mp (signed_bound t a m X D hp true)).2
  have h2 : (∑ d ∈ selected true D s, discrepancy t a m X (modulus d)) ≤
      remainderSum t a m X D L := by
    have he := sum_image (f:=discrepancy t a m X) (modulus_injective hp D true)
    rw [← he]
    exact sum_le_sum_of_subset_of_nonneg (selected_moduli hd hs) fun _ _ _ => abs_nonneg _
  have hf := sum_le_sum (s:=t) (fun i h =>
    mul_le_mul_of_nonneg_left (sift_bracket hp D (m i)).2 (ha i h))
  exact hf.trans (sub_le_iff_le_add'.mp (h1.trans h2))

end K3.Rosser
end

/-! Separating the primes dividing Qh. We write the finite sift
products with integral endpoints Y. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace K3.Rosser

def primes (L Y : ℕ) := (Ioc 2 Y).filter (fun p => p.Prime ∧ ¬p ∣ L)
def V (L Y : ℕ) := densityProduct (primes L Y) primeRate

def siftFactor (L p : ℕ) : ℝ :=
  if p.Prime ∧ ¬p ∣ L then 1-primeRate p else 1

theorem primes_mem {p L Y : ℕ} :
    p ∈ primes L Y ↔ (2 < p ∧ p ≤ Y) ∧ p.Prime ∧ ¬p ∣ L := by
  rw [primes,mem_filter,mem_Ioc]

theorem full_mem {p Y : ℕ} :
    p ∈ primes 1 Y ↔ (2 < p ∧ p ≤ Y) ∧ p.Prime := by
  rw [primes_mem]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h =>
    ⟨h.1,h.2,fun hd => h.2.ne_one (Nat.eq_one_of_dvd_one hd)⟩⟩

theorem primes_subset (L Y : ℕ) : primes L Y ⊆ primes 1 Y :=
  fun _ hp => full_mem.mpr ⟨(primes_mem.mp hp).1,(primes_mem.mp hp).2.1⟩

theorem V_pos (L Y : ℕ) : 0 < V L Y :=
  density_pos fun _ hp => (primeRate_bounds (primes_mem.mp hp).1.1).2

theorem V_eq (L Y : ℕ) : V L Y = ∏ p ∈ Ioc 2 Y, siftFactor L p := by
  rw [V,densityProduct,primes,prod_filter]
  rfl

theorem V_next {Y : ℕ} (hy : 2 ≤ Y) (L : ℕ) :
    V L (Y+1) = V L Y * siftFactor L (Y+1) := by
  rw [V_eq,V_eq,prod_Ioc_succ_top hy]

theorem V_initial {b : ℕ} (hb : 2 ≤ b) (h : ℕ) : V (2*primorialOdd b*h) b = 1 := by
  rw [V_eq]
  refine prod_eq_one fun p hp => ?_
  have hm : ¬(p.Prime ∧ ¬p ∣ 2*primorialOdd b*h) := by
    rintro ⟨hv,hn⟩
    have hd : ¬p ∣ 2*primorialOdd b := fun ht => hn (ht.trans (dvd_mul_right _ _))
    exact (mem_Ioc.mp hp).2.not_gt ((threshold_prime hb hv).mp hd)
  exact ite_eq_right hm

theorem V_small {b : ℕ} (hb : 2 ≤ b) :
    kappa (primorialOdd b) * V 1 b = basePart 2 b := by
  induction b, hb using Nat.le_induction with
  | base =>
    simp [V_eq,basePart,primorialOdd,kappa]
  | succ n hn ih =>
    have hgt : 2 < n+1 := by omega
    rw [primorial_next n hn,V_next hn,basePart,prod_Ioc_succ_top hn]
    by_cases hp : (n+1).Prime
    · have hd : ¬(n+1) ∣ 1 := fun h => hp.ne_one (Nat.eq_one_of_dvd_one h)
      have he : kappa (n+1)*siftFactor 1 (n+1) = baseline 2 (n+1) := by
        rw [kappa_prime hp,siftFactor,ite_eq_left ⟨hp,hd⟩,baseline,localLoss,
          ite_eq_left ⟨hp,hgt⟩,primeRate]
        have ht : 0 < (n:ℝ) := by positivity
        rw [Nat.cast_succ,add_sub_cancel_right]
        field_simp;ring
      rw [ite_eq_left hp,kappa_mul (new_coprime _ hp),mul_mul_mul_comm,ih,he]
      rfl
    · simp only [mul_one,siftFactor,hp,false_and,ite_false,baseline,localLoss,sub_zero]
      exact ih

theorem V_change {b p : ℕ} (hb : 2 ≤ b) (h : ℕ) (hp : b < p) :
    siftFactor 1 p * eulerFactor (2*primorialOdd b) h p =
      siftFactor (2*primorialOdd b*h) p * baseline 2 p := by
  by_cases hv : p.Prime
  · have hx : ¬p ∣ 2*primorialOdd b := (threshold_prime hb hv).mpr hp
    have hu : ¬p ∣ 1 := fun hd => hv.ne_one (Nat.eq_one_of_dvd_one hd)
    have hm := hb.trans_lt hp
    have ht : (2:ℝ) < p := by exact_mod_cast hm
    have hp' : 0 < (p:ℝ)-2 := by linarith
    have hp'' : 0 < (p:ℝ)-1 := by linarith
    by_cases hd : p ∣ h <;>
      simp [siftFactor,eulerFactor,primeRate,baseline,localLoss,hv,hx,hu,hv.dvd_mul,hd,hm]
    field_simp
    ring
  · simp [siftFactor,eulerFactor,baseline,localLoss,hv]

end K3.Rosser
end

/-! The ratio of the two sieve products is bounded by the exact
ratio of singular series. At a prime dividing h the unused factor
is at least one, so there is no asymptotic error. -/
noncomputable section
open Finset Filter
namespace K3.Rosser

def twinBase : ℝ := 2*∏' p, baseline 2 p

theorem V_identity {b Y : ℕ} (hb : 2 ≤ b) (h : ℕ) (hY : b ≤ Y) :
    2*basePart 2 Y*V (2*primorialOdd b*h) Y =
      kappa (2*primorialOdd b)*prodQ b Y h*V 1 Y := by
  induction Y, hY using Nat.le_induction with
  | base =>
    rw [V_initial hb,← V_small hb,fixed_ratio_twice (primorialOdd_odd b)]
    simp only [prodQ,Ioc_self,prod_empty,mul_one,mul_assoc]
  | succ n hn ih =>
    have hv := hb.trans hn
    have h1 : basePart 2 (n+1) = basePart 2 n * baseline 2 (n+1) :=
      prod_Ioc_succ_top hv _
    have h2 : prodQ b (n+1) h = prodQ b n h * eulerFactor (2*primorialOdd b) h (n+1) :=
      prod_Ioc_succ_top hn _
    rw [h1,h2,V_next hv,V_next hv]
    have hx := V_change hb h (show b<n+1 by omega)
    calc
      _ = 2*basePart 2 n*V (2*primorialOdd b*h) n *
            (siftFactor (2*primorialOdd b*h) (n+1)*baseline 2 (n+1)) := by ring
      _ = _ := by rw [ih,← hx];ring

theorem euler_dominates {p b : ℕ} (hb : 2 ≤ b) (hp : b < p) (h : ℕ) :
    0 ≤ baseline 2 p ∧ baseline 2 p ≤ eulerFactor (2*primorialOdd b) h p := by
  have he : baseline 2 p = baseline b p := by
    simp [baseline,localLoss,hp,hb.trans_lt hp]
  rw [euler_split hb]
  have ht : (2:ℝ) < p := by exact_mod_cast hb.trans_lt hp
  have h0 : 0 ≤ baseline 2 p := by
    rw [baseline,localLoss]
    split
    · exact sub_nonneg.mpr ((div_le_one (show 0 < ((p:ℝ)-1)^2 by nlinarith)).mpr
        (by nlinarith))
    · simp
  have h1 : 1 ≤ gain b h p := by
    rw [gain]
    split
    · exact le_add_of_nonneg_right (div_nonneg zero_le_one (by linarith))
    · exact le_rfl
  rw [← he]
  exact ⟨h0,le_mul_of_one_le_right h0 h1⟩

theorem V_le {b Y T : ℕ} (hb : 2 ≤ b) (h : ℕ) (hY : b ≤ Y) (ht : Y ≤ T) :
    2*basePart 2 T*V (2*primorialOdd b*h) Y ≤
      kappa (2*primorialOdd b)*prodQ b T h*V 1 Y := by
  induction T, ht using Nat.le_induction with
  | base => exact (V_identity hb h hY).le
  | succ n hn ih =>
    have hv := hY.trans hn
    have h1 : basePart 2 (n+1) = basePart 2 n * baseline 2 (n+1) :=
      prod_Ioc_succ_top (hb.trans hv) _
    have h2 : prodQ b (n+1) h = prodQ b n h * eulerFactor (2*primorialOdd b) h (n+1) :=
      prod_Ioc_succ_top hv _
    obtain ⟨h3,h4⟩ := euler_dominates hb (lt_of_le_of_lt hv (Nat.lt_succ_self _)) h
    have hq := Nat.mul_pos (by decide : 0 < 2) (primorialOdd_pos b)
    have h5 : 0 < kappa (2*primorialOdd b) := by
      let _ : NeZero (2*primorialOdd b) := ⟨hq.ne'⟩
      exact kappa_pos _
    have hu := mul_le_mul ih h4 h3
      (mul_nonneg (mul_nonneg h5.le (prodQ_nonnegative hb n h)) (V_pos 1 Y).le)
    rw [h1,h2]
    linarith only [hu]

theorem density_ratio {b Y h : ℕ} (hb : 2 ≤ b) (hh : h ≠ 0) (hY : b ≤ Y) :
    twinBase * V (2*primorialOdd b*h) Y ≤
      kappa (2*primorialOdd b)*series (2*primorialOdd b) h*V 1 Y := by
  refine le_of_tendsto_of_tendsto
    (((base_limit (show 2 ≤ 2 from le_rfl)).const_mul 2).mul_const _)
    (((partial_series hb hh).const_mul _).mul_const _) ?_
  filter_upwards [eventually_ge_atTop Y] with n hn
  exact V_le hb h hY hn

theorem total_ratio {Y L : ℕ} (D : ℝ) :
    total true D (primes L Y) primeRate * V 1 Y ≤
      total true D (primes 1 Y) primeRate * V L Y := by
  have h := relative_mono (primes_subset L Y) (g:=primeRate)
    (fun p hp => ⟨(full_mem.mp hp).2.pos,primeRate_bounds (full_mem.mp hp).1.1⟩) true D
  simp only [relative,error,ite_true] at h
  have ht := (div_le_div_iff₀ (V_pos L Y) (V_pos 1 Y)).mp h
  unfold V at *
  linarith only [ht]

end K3.Rosser
end

/-! One universal sieve constant per cutoff. The analytic input in
this reduction concerns all odd primes, with no exceptional prime
divisors and no residue classes. -/
noncomputable section
open Finset Filter
namespace K3.Rosser

def sieveLimit (N l : ℕ) := ⌈power N (meshT l)⌉₊ - 1

theorem lt_limit {N l p : ℕ} (hp : 0 < p) :
    p ≤ sieveLimit N l ↔ (p:ℝ) < power N (meshT l) := by
  rw [sieveLimit,← Nat.lt_ceil]
  omega

theorem sieveLimit_large {l : ℕ} (hl : l < 104) (b : ℕ) :
    ∀ᶠ N : ℕ in atTop, b ≤ sieveLimit N l := by
  have ht := (show (0:ℝ) < 0.075 by norm_num).trans_le (t_range hl).1
  filter_upwards [(power_top ht).eventually (eventually_gt_atTop (↑(b+1:ℕ):ℝ))] with N hn
  exact (Nat.le_succ _).trans ((lt_limit (Nat.succ_pos b)).mpr hn)

theorem sift_nonnegative (s : Finset ℕ) (n : ℕ) : 0 ≤ sift s n := by
  rw [sift];split <;> norm_num

theorem sift_majorizes (N l L m : ℕ) (hn : 0 ≤ logn N) :
    sifted N l m ≤ logn N*sift (primes L (sieveLimit N l)) m := by
  apply mul_le_mul_of_nonneg_left _ hn
  unfold flag
  split
  · next hr =>
    have ht : ∀ p ∈ primes L (sieveLimit N l), ¬p ∣ m := by
      intro p hp hd
      obtain ⟨⟨_,h1⟩,h2,_⟩ := primes_mem.mp hp
      exact ((lt_limit h2.pos).mp h1).not_ge (hr.2 p h2 hd)
    exact le_of_eq (ite_eq_left ht).symm
  · exact sift_nonnegative _ _

def levelSift (N : ℕ) (η : ℝ) := power N (1/2-η)

def OrdinarySieve (l : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η < 1/2 ∧
    ∀ᶠ N : ℕ in atTop, logn N * total true (levelSift N η) (primes 1 (sieveLimit N l)) primeRate
      ≤ (sieveUpper l+ε)*twinBase

theorem upper_filtered {X U D : ℝ} {b h Y : ℕ} (hb : 2 ≤ b) (hh : h ≠ 0)
    (hY : b ≤ Y) (hx : 0 ≤ X) (hu : 0 ≤ U)
    (hc : X*total true D (primes 1 Y) primeRate ≤ U*twinBase) :
    X*total true D (primes (2*primorialOdd b*h) Y) primeRate ≤
      U*(kappa (2*primorialOdd b)*series (2*primorialOdd b) h) := by
  let Q := 2*primorialOdd b
  have h1 := mul_le_mul_of_nonneg_left (total_ratio (Y:=Y) (L:=Q*h) D) hx
  have h2 := mul_le_mul_of_nonneg_right hc (V_pos (Q*h) Y).le
  have h3 := mul_le_mul_of_nonneg_left (density_ratio hb hh hY) hu
  apply (mul_le_mul_iff_left₀ (V_pos 1 Y)).mp
  simp only [Q,mul_assoc] at h1 h2 h3 ⊢
  exact h1.trans (h2.trans h3)

theorem filtered_estimate {l b : ℕ} (hl : l < 104) (hb : 2 ≤ b)
    (ho : OrdinarySieve l) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1/2 ∧ ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h →
      logn N*total true (levelSift N η)
        (primes (2*primorialOdd b*h) (sieveLimit N l)) primeRate ≤
          (sieveUpper l+ε)*(kappa (2*primorialOdd b)*series (2*primorialOdd b) h) := by
  obtain ⟨η,hη,hη',h⟩ := ho ε he
  refine ⟨η,hη,hη',?_⟩
  filter_upwards [h,sieveLimit_large hl b,logn_pos] with N hc hy hn
  exact fun _ hh => upper_filtered hb hh.ne' hy hn.le
    (add_nonneg (sieveUpper_nonneg _) he.le) hc

end K3.Rosser
end

/-! Distribution in progressions, stated before any sifting. The
main term uses the actual total mass. This distinction is essential
when the moduli are subsequently summed. -/
noncomputable section
open Filter Finset
namespace K3

def totalWeight (N : ℕ) (F : ℕ → ℝ) := ∑ n ∈ Ioc 0 N, F n

def MassCeiling (F : ℕ → ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, totalWeight N (F N) ≤ (c+ε)*N

def apAllowance (N m : ℕ) (δ : ℝ) :=
  power N (1/2+δ) + power N 0.95 / m.totient

def APBound (F : ℕ → ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ N →
    ∀ a : ℕ, a.Coprime m →
      |classSum 0 N m a (F N) - totalWeight N (F N)/m.totient| ≤ apAllowance N m δ

namespace Rosser

def population (l N Q a : ℕ) := (Ioc l N).filter (fun n => n ≡ a [MOD Q])

theorem shifted_crt {N Q a h l d : ℕ} {f : ℕ → ℕ} (ha : a.Coprime Q)
    (hd : 0 < d) (hc : d.Coprime (Q*h)) (hf : Aligned l N h f)
    (G : ℕ → ℝ) (hg : ∀ n ≤ l, G n = 0) :
    ∃ r : ℕ, r.Coprime (Q*d) ∧ inProgression (population l N Q a) G f d =
        classSum 0 N (Q*d) r G := by
  obtain ⟨hq,hh⟩ := Nat.coprime_mul_iff_right.mp hc
  obtain ⟨s,hs,hu⟩ := hf d hd
  obtain ⟨r,hr,h1,h2⟩ := modEq_pair hq.symm a s
  have hh' : r.Coprime (Q*d) := by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,
      h1.gcd_eq,h2.gcd_eq,hs]
    exact ⟨ha,hh.symm⟩
  refine ⟨r,hh',?_⟩
  have he : inProgression (population l N Q a) G f d = classSum l N (Q*d) r G := by
    simp only [population,inProgression,hits,classSum,mul_ite,mul_zero,mul_one,← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    rw [filter_filter]
    exact filter_congr fun n hn => by rw [hu n hn,hr]
  rw [he]
  unfold classSum
  refine sum_subset (filter_subset_filter _ (Ioc_subset_Ioc (Nat.zero_le _) le_rfl))
    (fun n hn hn' => ?_)
  obtain ⟨hv,hw⟩ := mem_filter.mp hn
  apply hg n
  exact le_of_not_gt fun ht => hn' (mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨ht,(mem_Ioc.mp hv).2⟩,hw⟩)

theorem ap_level {Q : ℕ} (hQ : 0 < Q) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ d ∈ Icc 1 ⌊levelSift N η⌋₊, Q*d ≤ N ∧ d ≤ N := by
  filter_upwards [const_power Q (show (0:ℝ) < 1/2+η by linarith),eventually_gt_atTop 0]
    with N hc hn
  intro d hd
  have hx : (d:ℝ) ≤ power N (1/2-η) :=
    (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans (Nat.floor_le (power_nonneg _ _))
  have ht := mul_le_mul hc hx (Nat.cast_nonneg _) (power_nonneg _ _)
  rw [power_mul hn,show (1/2:ℝ)+η+(1/2-η)=1 by ring,power_one] at ht
  have hu : Q*d ≤ N := by exact_mod_cast ht
  exact ⟨hu,(Nat.le_mul_of_pos_left _ hQ).trans hu⟩

theorem sum_inv_phi {N M : ℕ} (hm : M ≤ N) (hl : 1 ≤ logn N) :
    ∑ d ∈ Icc 1 M, (d.totient:ℝ)⁻¹ ≤ 6*logn N^2 := by
  have h0 := zero_lt_one.trans_le hl
  have hu (d) (hd : d ∈ Icc 1 M) : (d.totient:ℝ)⁻¹ ≤ 3*logn N*(d:ℝ)⁻¹ := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    have ht := mul_le_mul_of_nonneg_right (totient_log h1 (h2.trans hm) hl)
      (by positivity : 0 ≤ (d:ℝ)⁻¹)
    rw [div_eq_mul_inv,mul_right_comm (d:ℝ),mul_inv_cancel₀ (by positivity),one_mul] at ht
    exact ht
  apply (sum_le_sum hu).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (harmonic_le_log hm hl) (by positivity)).trans_eq (by ring)

end Rosser
end K3
end

/-! Absolute summation of the progression errors. The principal
character correction has its own reciprocal totient, so it can
be summed after the square-root errors. -/
noncomputable section
open Filter Finset
namespace K3

theorem log_power_small (k : ℕ) (C : ℝ) {a ε : ℝ} (ha : a < 1) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, C*logn N^k*power N a ≤ ε*N := by
  filter_upwards [absorb_log k (C/ε) (sub_pos.mpr ha),eventually_gt_atTop 0] with N h hn
  have ht := mul_le_mul_of_nonneg_left h he.le
  rw [← mul_assoc,mul_div_cancel₀ _ he.ne'] at ht
  have hv := mul_le_mul_of_nonneg_right ht (power_nonneg N a)
  rwa [mul_assoc ε,power_mul hn,sub_add_cancel,power_one] at hv

theorem apAllowance_mono {m Q : ℕ} (hQ : 0 < Q) (hm : Q.Coprime m) (N : ℕ) (δ : ℝ) :
    apAllowance N (Q*m) δ ≤ apAllowance N m δ := by
  have ht := Nat.totient_pos.mpr hQ
  have he := Nat.le_mul_of_pos_left m.totient ht
  rw [apAllowance,apAllowance,Nat.totient_mul hm]
  apply add_le_add_right
  by_cases h : m=0
  · subst m;simp
  · have hp := Nat.totient_pos.mpr (Nat.pos_of_ne_zero h)
    exact div_le_div_of_nonneg_left (power_nonneg _ _) (by positivity) (Nat.cast_le.mpr he)

namespace Rosser

theorem allowance_sum {N : ℕ} {η : ℝ} (hn : 0 < N) (hl : 1 ≤ logn N) (hη : 0 < η) :
    logn N*(∑ d ∈ Icc 1 ⌊levelSift N η⌋₊, apAllowance N d (η/2)) ≤
      1*logn N^1*power N (1-η/2) + 6*logn N^3*power N 0.95 := by
  let M := ⌊levelSift N η⌋₊
  have hm : (M:ℝ) ≤ power N (1/2-η) := Nat.floor_le (power_nonneg _ _)
  have hM : M ≤ N := Nat.cast_le.mp
    (hm.trans ((power_mono hn (show 1/2-η ≤ 1 by linarith)).trans_eq (power_one _)))
  have ht := mul_le_mul_of_nonneg_right hm (power_nonneg N (1/2+η/2))
  rw [power_mul hn,show (1/2:ℝ)-η+(1/2+η/2) = 1-η/2 by ring] at ht
  have hv := mul_le_mul_of_nonneg_left (sum_inv_phi hM hl) (power_nonneg N 0.95)
  simp only [apAllowance,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,
    div_eq_mul_inv (power N 0.95),← mul_sum (a:=power N 0.95)]
  apply (mul_le_mul_of_nonneg_left (add_le_add ht hv) (zero_le_one.trans hl)).trans_eq
  ring

theorem allowance_small {η ε : ℝ} (hη : 0 < η) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
    logn N*(∑ d ∈ Icc 1 ⌊levelSift N η⌋₊, apAllowance N d (η/2)) ≤ ε*N := by
  filter_upwards [eventually_gt_atTop 0,logn_top.eventually (eventually_ge_atTop 1),
    log_power_small 1 1 (show 1-η/2 < 1 by linarith) (half_pos he),
    log_power_small 3 6 (show (0.95:ℝ) < 1 by norm_num) (half_pos he)] with N hn hl h1 h2
  exact (allowance_sum hn hl hη).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem absolute_remainder {Q : ℕ} (hQ : 0 < Q) {F : ℕ → ℕ → ℝ} (hF : APBound F)
    {η ε : ℝ} (hη : 0 < η) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (a h l : ℕ) (f : ℕ → ℕ),
      a.Coprime Q → Aligned l N h f → (∀ n ≤ l, F N n = 0) →
      logn N*remainderSum (population l N Q a) (F N) f
        (totalWeight N (F N)/Q.totient) (levelSift N η) (Q*h) ≤ ε*N := by
  filter_upwards [logn_pos,ap_level hQ hη,hF _ (half_pos hη),
    allowance_small hη he] with N hl hd hp hu
  intro a h l f ha hf hz
  apply le_trans _ hu
  apply mul_le_mul_of_nonneg_left _ hl.le
  unfold remainderSum
  refine le_trans (b:=∑ d ∈ moduli (levelSift N η) (Q*h), apAllowance N d (η/2))
    (sum_le_sum fun d h' => ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun d _ _ => add_nonneg (power_nonneg _ _)
        (div_nonneg (power_nonneg _ _) (Nat.cast_nonneg _))))
  obtain ⟨h₁,_,h₂⟩ := mem_filter.mp h'
  have hd' := (mem_Icc.mp h₁).1
  obtain ⟨r,hr,h₃⟩ := shifted_crt ha hd' h₂ hf (F N) hz
  have hm := (Nat.coprime_mul_iff_right.mp h₂).1.symm
  have hv := (hp _ (Nat.mul_pos hQ hd') (hd d h₁).1 r hr).trans
    (apAllowance_mono hQ hm N (η/2))
  rw [Nat.totient_mul hm,Nat.cast_mul,div_mul_eq_div_div] at hv
  rw [discrepancy,h₃]
  exact hv

end Rosser
end K3
end

/-! The upper linear sieve on a translate. This is uniform over all
congruence classes and the two possible signs of the translate.
Only the unshifted mass enters the main term. -/
noncomputable section
open Filter Finset
namespace K3.Rosser

theorem positive_main (D : ℝ) (L Y : ℕ) :
    0 ≤ total true D (primes L Y) primeRate := by
  have ht := V_pos L Y
  exact ht.le.trans (both_bounds (fun p hp =>
    ⟨(primes_mem.mp hp).2.1.pos,(primeRate_bounds (primes_mem.mp hp).1.1).1,
      (primeRate_bounds (primes_mem.mp hp).1.1).2.le⟩) D).2

theorem sift_log {N l : ℕ} (hl : 0 < logn N) {s : Finset ℕ}
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (m : ℕ → ℕ) (X : ℝ) {D : ℝ} (hd : 1 < D)
    (L : ℕ) :
    ∑ n ∈ s, a n*sifted N l (m n) ≤
      X * (logn N * total true D (primes L (sieveLimit N l)) primeRate) +
        logn N * remainderSum s a m X D L := by
  have he := sift_upper (t:=s) (a:=a) (s:=primes L (sieveLimit N l))
    (fun n _ => ha n) m X hd (fun _ h => (primes_mem.mp h).2)
  have ht := mul_le_mul_of_nonneg_left he hl.le
  rw [mul_add,mul_left_comm (logn N) X,mul_sum] at ht
  refine le_trans (sum_le_sum fun n _ => ?_) ht
  rw [mul_left_comm (logn N)]
  exact mul_le_mul_of_nonneg_left (sift_majorizes _ _ _ _ hl.le) (ha _)

theorem main_identity {Q N h : ℕ} (hQ : 0 < Q) (c U : ℝ) :
    (c*N/Q.totient) * (U*(kappa Q*series Q h)) = c*U*pairScale N Q h := by
  have hn := Nat.totient_pos.mpr hQ
  unfold kappa pairScale
  field_simp

theorem choose_errors {c U ε : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ U) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (c+δ)*(U+δ) + ε/2 ≤ c*U+ε := by
  let δ := min 1 (ε/2/(c+U+1))
  have hp : 0 < δ := lt_min one_pos (by positivity)
  have h1 : δ ≤ 1 := min_le_left _ _
  have h2 : δ*(c+U+1) ≤ ε/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact ⟨δ,hp,by nlinarith only [h2,mul_le_mul_of_nonneg_left h1 hp.le]⟩

theorem translated_sieve {b l : ℕ} (hb : 2 ≤ b) (hl : l < 104)
    {F : ℕ → ℕ → ℝ} (hF : APBound F) (hp : ∀ᶠ N in atTop, ∀ n, 0 ≤ F N n)
    {c : ℝ} (hc : 0 ≤ c) (hm : MassCeiling F c) (ho : OrdinarySieve l)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (a h e : ℕ) (m : ℕ → ℕ),
      0 < h → a.Coprime (2*primorialOdd b) → Aligned e N h m → (∀ n ≤ e, F N n = 0) →
      (∑ n ∈ population e N (2*primorialOdd b) a, F N n*sifted N l (m n)) ≤
        (sieveUpper l*c+ε)*pairScale N (2*primorialOdd b) h := by
  let Q := 2*primorialOdd b
  have hQ : 0 < Q := Nat.mul_pos (by decide) (primorialOdd_pos _)
  obtain ⟨δ,hδ,hu⟩ := choose_errors hc (sieveUpper_nonneg l) he
  obtain ⟨η,hη,hη',h1⟩ := filtered_estimate hl hb ho hδ
  have h2 := absolute_remainder hQ hF hη (show 0<ε/(4*Q) by positivity)
  filter_upwards [h1,h2,hm _ hδ,hp,logn_pos,
    (power_top (sub_pos.mpr hη')).eventually (eventually_gt_atTop 1)]
    with N hs hr hmass hpos hn hD
  intro a r e m hr' ha hf hz
  have ht : 0 ≤ totalWeight N (F N)/Q.totient :=
    div_nonneg (sum_nonneg fun n _ => hpos n) (Nat.cast_nonneg _)
  have hv := sift_log (l:=l) (s:=population e N Q a) hn hpos m
    (totalWeight N (F N)/Q.totient) (D:=levelSift N η) hD (Q*r)
  have hx := mul_le_mul (div_le_div_of_nonneg_right hmass
    (Nat.cast_nonneg (α:=ℝ) Q.totient)) (hs r hr')
    (mul_nonneg hn.le (positive_main _ _ _))
    (ht.trans (div_le_div_of_nonneg_right hmass (by positivity)))
  rw [main_identity hQ] at hx
  have hlow := pairScale_lower hb hr' N
  have ha' : ε/(4*Q)*N ≤ ε/2 * pairScale N Q r := by
    exact le_trans (le_of_eq (by change ε/(4*Q)*N=ε/2*(N/(2*Q));ring))
      (mul_le_mul_of_nonneg_left hlow (half_pos he).le)
  have hh := (hr a r e m ha hf hz).trans ha'
  apply (hv.trans (add_le_add hx hh)).trans
  rw [← add_mul,mul_comm (sieveUpper l) c]
  exact mul_le_mul_of_nonneg_right hu ((by positivity : 0 ≤ (N:ℝ)/(2*Q)).trans hlow)

end K3.Rosser
end

/-! Reduction of Lemma 7 to ordinary product masses, a progression
estimate with its principal-character correction, and the upper
sieve for all odd primes. The result keeps the exact sifting limits. -/
noncomputable section
open Finset Filter
open K3.Rosser
open scoped Classical
namespace K3

theorem ap_mass_upper {Q : ℕ} (hQ : 0 < Q) {F : ℕ → ℕ → ℝ}
    {c : ℝ} (hf : APBound F) (hm : MassCeiling F c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, a.Coprime Q →
      (Q.totient:ℝ)*classSum 0 N Q a (F N) ≤ (c+ε)*N := by
  have hp : 0 < (Q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hu := hf 0.01 (by norm_num)
  have h1 := log_power_small 0 Q.totient (by norm_num : 1/2+(0.01:ℝ)<1)
    (show 0 < ε/4 by positivity)
  have h2 := log_power_small 0 1 (by norm_num : (0.95:ℝ)<1) (show 0 < ε/4 by positivity)
  filter_upwards [hu,h1,h2,hm _ (half_pos he),eventually_ge_atTop Q]
    with N hx ht hv hn hN
  intro a ha
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp (hx _ hQ hN a ha)).2 hp.le
  rw [apAllowance,mul_sub,mul_div_cancel₀ _ hp.ne',mul_add,mul_div_cancel₀ _ hp.ne'] at hh
  rw [pow_zero,mul_one] at ht
  rw [pow_zero,mul_one,one_mul] at hv
  linarith only [hh,ht,hv,hn]

theorem shiftProduct_swap (N Q a h : ℕ) (f g : ℕ → ℝ) :
    shiftProduct N Q a h g f =
      ∑ n ∈ population h N Q (a+h), f n*g (n-h) := by
  unfold shiftProduct classSum population
  refine sum_bij' (fun n _ => n+h) (fun m _ => m-h) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,ha⟩ := mem_filter.mp hn
    rw [mem_Ioc] at hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),ha.add_right h⟩
  · intro n hn
    obtain ⟨hn,ha⟩ := mem_filter.mp hn
    rw [mem_Ioc] at hn
    have he : n-h+h ≡ a+h [MOD Q] := by rw [Nat.sub_add_cancel hn.1.le];exact ha
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),Nat.ModEq.add_right_cancel' h he⟩
  · exact fun n _ => Nat.add_sub_cancel _ _
  · exact fun n h => Nat.sub_add_cancel (mem_Ioc.mp (mem_filter.mp h).1).1.le
  · intro n _
    rw [Nat.add_sub_cancel,mul_comm]

theorem shiftProduct_extend {N Q a h : ℕ} {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hg : ∀ n, 0 ≤ g n) :
    shiftProduct N Q a h f g ≤
      ∑ n ∈ population 0 N Q a, f n*g (n+h) := by
  unfold shiftProduct classSum population
  apply sum_le_sum_of_subset_of_nonneg
  · exact filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.sub_le _ _))
  · exact fun n _ _ => mul_nonneg (hf _) (hg _)

theorem tuple_low {N i n : ℕ} {divide : Bool} (hn : (n:ℝ) ≤ (N:ℝ)/(logn N)^10) :
    tupleSum N i divide n = 0 := by
  refine sum_eq_zero fun k _ => ?_
  have he : tupleAt N i k n = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨hs,hp'⟩ := mem_filter.mp hp
    have h := (mem_filter.mp hs).2
    rw [hp'] at h
    exact hn.not_gt h.2
  rw [he,sum_empty,zero_div]

theorem tuple_shift_low {N Q a h : ℕ} (hr : PairRange N Q a h) (hl : 1 ≤ logn N)
    (i : ℕ) (divide : Bool) : ∀ n ≤ h, tupleSum N i divide n=0 := by
  intro n hn
  apply tuple_low
  exact (Nat.cast_le.mpr hn).trans (hr.small.trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg N)
      (pow_pos (zero_lt_one.trans_le hl) _) (pow_le_pow_right₀ hl (by decide))))

def TupleWeights (i : ℕ) (divide : Bool) (N : ℕ) := tupleSum N i divide

def ProductMass (i : ℕ) := ∀ divide : Bool, MassCeiling (TupleWeights i divide)
    (if divide then scoreG i else scoreD i)

def ProductAP (i : ℕ) := ∀ divide : Bool, APBound (TupleWeights i divide)

theorem tuple_mass_from_AP (i : ℕ) {Q : ℕ} (hQ : 0 < Q) (ha : ProductAP i)
    (hm : ProductMass i) : TupleMass Q i := by
  intro ε he
  exact (ap_mass_upper hQ (ha false) (hm false) he).mono fun _ hh _ => hh

theorem tuple_sieve_one {b i l : ℕ} (hb : 2 ≤ b) (hi : i < 104) (hl : l < 104)
    (ha : ProductAP i) (hm : ProductMass i) (ho : OrdinarySieve l)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
    FixedPairUpper N (2*primorialOdd b) (tupleSum N i true) (sifted N l)
        (sieveUpper l * scoreG i + ε) ∧
    FixedPairUpper N (2*primorialOdd b) (sifted N l) (tupleSum N i true)
        (sieveUpper l * scoreG i + ε) := by
  have hp : ∀ᶠ N in atTop, ∀ n, 0 ≤ TupleWeights i true N n :=
    logn_pos.mono fun N hN => tupleSum_nonneg hi hN true
  have hs := translated_sieve hb hl (ha true) hp (scoreG_nonneg i) (hm true) ho he
  filter_upwards [hs,hp,logn_top.eventually (eventually_ge_atTop 1)]
    with N ht hu hn
  constructor
  · intro a h hr
    apply (shiftProduct_extend hu (sift_nonneg N l)).trans
    exact ht a h 0 _ hr.pos hr.first (aligned_add 0 N h) (fun n hn' =>
      tuple_low (by rw [Nat.eq_zero_of_le_zero hn',Nat.cast_zero];positivity))
  · intro a h hr
    rw [shiftProduct_swap]
    exact ht (a+h) h h _ hr.pos hr.second (aligned_sub le_rfl) (tuple_shift_low hr hn _ _)

theorem tuple_sieve_from_AP {b i : ℕ} (hb : 2 ≤ b) (hi : i < 104)
    (ha : ProductAP i) (hm : ProductMass i) (ho : ∀ l < 104, OrdinarySieve l) :
    TupleSieve (2*primorialOdd b) i := by
  intro ε he
  have h1 := tuple_sieve_one hb hi hi ha hm (ho i hi) he
  have h2 := tuple_sieve_one hb hi (by decide : 31<104) ha hm (ho _ (by decide)) he
  unfold EventuallyEven
  filter_upwards [h1,h2] with N hp hu _
  intro l hl
  rcases hl with rfl|rfl
  · exact hp
  · exact hu

end K3
end
