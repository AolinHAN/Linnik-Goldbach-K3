import K3.PrimePairs.Buchstab

/-! # The first three terms of the Buchstab identity -/

/-! The ordinary linear sieve needed in the two applications.
The two functions in the statement include exp(-γ). The modulus
and the shift do not occur. Mertens' normalization is a consequence
of the two inequalities, by taking the parameter large. -/
noncomputable section
open Filter Finset K3.Rosser
open scoped Topology
namespace K3.Pair

def Main (P : LinearProfile) : Prop :=
  ∀ y s t ε : ℝ, 0 < y → 1 < s → s ≤ t → 0 < ε →
    ∀ᶠ N : ℕ in atTop, ∀ D : ℝ, power N (s*y) ≤ D → D ≤ power N (t*y) →
      (2 ≤ s → (P.f s-ε)*twinBase ≤ y * logn N * total false D (factors N 1 y) primeRate) ∧
      y * logn N * total true D (factors N 1 y) primeRate ≤ (P.F s+ε)*twinBase

theorem twin_pos : 0 < twinBase := by
  have h : (∏' p, K3.baseline 2 p) = series (2*primorialOdd 2) 1 := by
    apply tendsto_nhds_unique (base_limit (by decide))
    have ht := partial_series (b:=2) (h:=1) (by decide) (by decide)
    apply ht.congr'
    filter_upwards with Y
    simp only [prodQ,euler_split (b:=2) (by decide),gain,basePart]
    exact prod_congr rfl fun p hp => by
      have hn : ¬p ∣ 1 := fun hd => by
        have := Nat.eq_one_of_dvd_one hd
        have := (mem_Ioc.mp hp).1
        omega
      simp [hn]
  rw [twinBase,h]
  exact mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (series_lower (by decide) (by decide)))

def normV (y : ℝ) (N : ℕ) :=
  y * logn N * Rosser.V 1 (cut N y) / twinBase

theorem euler_pos : 0 < eulerFactor := Real.exp_pos _

theorem Main.mertens {P : LinearProfile} (h : Main P) {y : ℝ} (hy : 0 < y) :
    Tendsto (normV y) atTop (𝓝 eulerFactor) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let s := 3 + 8/ε
  have hs : 3 ≤ s := le_add_of_nonneg_right (by positivity)
  have ht : 2/s^2 ≤ ε/4 := by
    have h0 : 0 < s := by linarith
    have h1 : 8/ε ≤ s^2 := by unfold s at *;nlinarith only [h0,hs,sq_nonneg (8/ε)]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ he] at h1
    linarith
  filter_upwards [h y s s (ε/4) hy (by linarith) le_rfl (by positivity),logn_pos]
    with N hu hn
  let D := power N (s*y)
  obtain ⟨h1,h2⟩ := hu D le_rfl le_rfl
  have hv : total false D (factors N 1 y) primeRate ≤ Rosser.V 1 (cut N y) ∧
      Rosser.V 1 (cut N y) ≤ total true D (factors N 1 y) primeRate :=
    both_bounds (fun p hp => ⟨(full_mem.mp hp).2.pos,(primeRate_bounds
      (full_mem.mp hp).1.1).1,(primeRate_bounds (full_mem.mp hp).1.1).2.le⟩) _
  have hl : P.f s-ε/4 ≤ normV y N := (le_div_iff₀ twin_pos).mpr
    ((h1 (by linarith)).trans (mul_le_mul_of_nonneg_left hv.1 (mul_pos hy hn).le))
  have hr : normV y N ≤ P.F s+ε/4 := (div_le_iff₀ twin_pos).mpr
    ((mul_le_mul_of_nonneg_left hv.2 (mul_pos hy hn).le).trans h2)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [he,hl,hr,ht,(P.gap_estimate hs).1,(P.gap_estimate hs).2]

end K3.Pair
end

/-! The reciprocal weights of the extracted primes. The upper
estimate follows from the ratio of two full products, even if primes
dividing a shift have been omitted from the sum. -/
noncomputable section
open Filter Finset K3.Rosser
open scoped Topology
namespace K3.Pair

def rates (N L : ℕ) (a : ℝ) := ∑ p ∈ band N L a, primeRate p

theorem rates_nonneg (N L : ℕ) (a : ℝ) : 0 ≤ rates N L a :=
  sum_nonneg fun _ hp => (primeRate_bounds (band_mem.mp hp).1).1

theorem factors_mono {N : ℕ} (hn : 0 < N) {a b : ℝ} (hab : a ≤ b) (L : ℕ) :
    factors N L a ⊆ factors N L b := by
  intro p hp
  obtain ⟨h0,h1,h2,h3⟩ := cut_mem.mp hp
  exact cut_mem.mpr ⟨h0,h1.trans_le (power_mono hn hab),h2,h3⟩

theorem band_full (N L : ℕ) (a : ℝ) : band N L a ⊆ band N 1 a := by
  intro p hp
  obtain ⟨h0,h1,h2,h3,_⟩ := band_mem.mp hp
  exact band_mem.mpr ⟨h0,h1,h2,h3,fun h => h3.ne_one (Nat.eq_one_of_dvd_one h)⟩

theorem rates_log {N : ℕ} {a : ℝ} (hn : 0 < N) (ha : a ≤ endPoint) (L : ℕ) :
    rates N L a ≤ Real.log (Rosser.V 1 (cut N a)/Rosser.V 1 (cut N endPoint)) := by
  let s := band N 1 a
  have hp (p : ℕ) (h : p ∈ s) : 0 < 1-primeRate p :=
    sub_pos.mpr (primeRate_bounds (band_mem.mp h).1).2
  have h1 : (∏ p ∈ s, (1-primeRate p)) * Rosser.V 1 (cut N a) = Rosser.V 1 (cut N endPoint) :=
    prod_sdiff (f:=fun p => 1-primeRate p) (factors_mono hn ha 1)
  have h2 := V_pos 1 (cut N a)
  have h3 := V_pos 1 (cut N endPoint)
  have h4 := congrArg Real.log h1
  rw [Real.log_mul (prod_pos hp).ne' h2.ne',Real.log_prod (fun p h => (hp p h).ne')] at h4
  rw [Real.log_div h2.ne' h3.ne']
  apply (sum_le_sum_of_subset_of_nonneg (f:=primeRate) (band_full N L a)
    (fun _ h _ => (primeRate_bounds (band_mem.mp h).1).1)).trans
  have ht := sum_le_sum (s:=s) (fun p h => Real.log_le_sub_one_of_pos (hp p h))
  simp only [sub_right_comm (1:ℝ) _ 1,sub_self,zero_sub,sum_neg_distrib] at ht
  change ∑ p ∈ s, primeRate p ≤ _
  linarith only [h4,ht]

theorem Main.band_limit {P : LinearProfile} (h : Main P) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N => Real.log (Rosser.V 1 (cut N a) / Rosser.V 1 (cut N endPoint)))
      atTop (𝓝 (Real.log (endPoint/a))) := by
  have hc : 0 < endPoint := by norm_num [endPoint]
  have he := euler_pos
  have ht := ((h.mertens ha).div (h.mertens hc) he.ne').mul_const (endPoint/a)
  rw [div_self he.ne',one_mul] at ht
  apply Tendsto.log _ (div_pos hc ha).ne'
  apply ht.congr'
  filter_upwards [logn_pos] with N hn
  have hs := twin_pos
  have hv := V_pos 1 (cut N endPoint)
  simp only [Pi.div_apply,normV]
  field_simp

theorem Main.rates_le {P : LinearProfile} (h : Main P) {a η : ℝ} (ha : 0 < a)
    (ha' : a ≤ endPoint) (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ L, rates N L a ≤ Real.log (endPoint/a)+η := by
  filter_upwards [eventually_gt_atTop 0,(h.band_limit ha).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ he))] with N hn hu
  exact fun L => (rates_log hn ha' L).trans hu.le

end K3.Pair
end

/-! Comparison of the signed main terms over the small sieving
primes, retaining the same normalization for all three terms. -/
noncomputable section
open Filter Finset K3.Rosser
namespace K3.Pair

theorem lower_ratio {Y L : ℕ} (D : ℝ) :
    total false D (primes 1 Y) primeRate * Rosser.V L Y ≤
      total false D (primes L Y) primeRate * Rosser.V 1 Y := by
  have h := relative_mono (primes_subset L Y) (g:=primeRate)
    (fun p hp => ⟨(full_mem.mp hp).2.pos,primeRate_bounds (full_mem.mp hp).1.1⟩) false D
  simp only [relative,error,Bool.false_eq_true,ite_false] at h
  have ht := (div_le_div_iff₀ (V_pos L Y) (V_pos 1 Y)).mp h
  unfold Rosser.V at ht ⊢
  linarith only [ht]

def bandFactor (N L : ℕ) (a : ℝ) :=
  twinBase * Rosser.V L (cut N a) / Rosser.V 1 (cut N a)

theorem bandFactor_pos (N L : ℕ) (a : ℝ) : 0 < bandFactor N L a :=
  div_pos (mul_pos twin_pos (V_pos _ _)) (V_pos _ _)

theorem bandFactor_le {b h N : ℕ} {a : ℝ} (hb : 2 ≤ b) (hh : 0 < h) (ha : b ≤ cut N a) :
    bandFactor N (2*primorialOdd b*h) a ≤
      kappa (2*primorialOdd b)*series (2*primorialOdd b) h :=
  (div_le_iff₀ (V_pos _ _)).mpr (density_ratio hb hh.ne' ha)

def err (a : ℝ) := 300*a^2

theorem Main.small_primes {P : LinearProfile} (h : Main P) {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ 0.03) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, ∀ D : ℝ, power N 0.09 ≤ D → D ≤ baseLevel N →
      (eulerFactor-err a)*bandFactor N L a ≤
        a*logn N*total false D (factors N L a) primeRate ∧
      a*logn N*total true D (factors N L a) primeRate ≤
        (eulerFactor+err a)*bandFactor N L a := by
  let s := 0.09/a
  let t := 0.49/a
  have hs : 3 ≤ s := (le_div_iff₀ ha).mpr (by linarith)
  have hst : s ≤ t := div_le_div_of_nonneg_right (by norm_num) ha.le
  have hv : 2/s^2 + a^2 ≤ err a := by
    unfold s err
    field_simp
    nlinarith
  have ht := h a s t (a^2) ha (by linarith) hst (by positivity)
  unfold s t at ht
  rw [div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ ha.ne'] at ht
  filter_upwards [ht,logn_pos] with N hh hl
  intro L D hd hd'
  obtain ⟨h1,h2⟩ := hh D hd hd'
  have h3 : eulerFactor-err a ≤ P.f s-a^2 := by linarith only [hv,(P.gap_estimate hs).2]
  have h4 : P.F s+a^2 ≤ eulerFactor+err a := by linarith only [hv,(P.gap_estimate hs).1]
  have hx := (mul_le_mul_of_nonneg_right h3 twin_pos.le).trans (h1 (by unfold s at hs;linarith only [hs]))
  have hy := h2.trans (mul_le_mul_of_nonneg_right h4 twin_pos.le)
  have hu := V_pos L (cut N a)
  have hw := V_pos 1 (cut N a)
  have hx' := mul_le_mul_of_nonneg_right hx hu.le
  have hy' := mul_le_mul_of_nonneg_right hy hu.le
  have hb := mul_le_mul_of_nonneg_left (lower_ratio (Y:=cut N a) (L:=L) D) (mul_pos ha hl).le
  have hc := mul_le_mul_of_nonneg_left (total_ratio (Y:=cut N a) (L:=L) D) (mul_pos ha hl).le
  unfold bandFactor factors
  unfold factors at hx' hy'
  constructor
  · rw [← mul_div_assoc,div_le_iff₀ hw]
    linarith only [hx',hb]
  · rw [← mul_div_assoc,le_div_iff₀ hw]
    linarith only [hy',hc]

theorem residual_range {N d : ℕ} (hn : 1 < N) (hd : 0 < d)
    (hs : (d:ℝ) ≤ power N (2*endPoint)) :
    power N 0.09 ≤ baseLevel N / d ∧ baseLevel N / (d:ℝ) ≤ baseLevel N := by
  have h0 := zero_lt_one.trans hn
  refine ⟨(le_div_iff₀ (by positivity)).mpr ?_,div_le_self (power_nonneg _ _)
    (by exact_mod_cast hd)⟩
  apply (mul_le_mul_of_nonneg_left hs (power_nonneg _ _)).trans
  rw [power_mul h0]
  exact power_mono h0 (by norm_num [endPoint])

end K3.Pair
end

/-! The two ordered levels of extracted primes carry the weights
g(p), g(p)g(q). The order condition costs a factor one half. -/
noncomputable section
open Finset K3.Rosser
namespace K3.Pair

theorem prime_eq {p : ℕ} (hp : p.Prime) : 1/(p.totient:ℝ) = primeRate p := by
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,primeRate]

theorem pair_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : q < p) :
    1/((p*q).totient:ℝ) = primeRate p * primeRate q := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr h.ne'),Nat.cast_mul,
    ← prime_eq hp,← prime_eq hq,one_div,one_div,one_div,mul_inv]

theorem ordered_sum_le (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ s, ∑ q ∈ Rosser.below s p, f p*f q) ≤ (∑ p ∈ s, f p)^2/2 := by
  let r := ∑ p ∈ s, ∑ q ∈ Rosser.below s p, f p*f q
  have he : r = ∑ p ∈ s, ∑ q ∈ s, if p<q then f p*f q else 0 := by
    unfold r Rosser.below
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_two,sq,sum_mul_sum]
  change r+r ≤ _
  conv_lhs => rhs;rw [he]
  unfold r Rosser.below
  simp only [sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro q _
  rcases lt_trichotomy q p with h|rfl|h
  · simp [h,h.asymm]
  · simpa using mul_self_nonneg (f q)
  · simp [h,h.asymm]

def mainScale (N Q h : ℕ) (a : ℝ) := volume N Q * bandFactor N (Q*h) a

def posCoeff (S E : ℝ) := (eulerFactor+E)*(1+S^2/2)-(eulerFactor-E)*S

theorem posCoeff_eq (S E : ℝ) :
    posCoeff S E = eulerFactor*(1-S+S^2/2) + E*(1+S+S^2/2) := by
  rw [posCoeff]
  ring

theorem posCoeff_nonneg (S : ℝ) {E : ℝ} (hE : 0 ≤ E) : 0 ≤ posCoeff S E := by
  rw [posCoeff_eq]
  exact add_nonneg (mul_nonneg euler_pos.le (by nlinarith only [sq_nonneg (S-1)]))
    (mul_nonneg hE (by nlinarith only [sq_nonneg (S+1)]))

theorem posCoeff_le {S B E : ℝ} (hs : 0 ≤ S) (hb : S ≤ B) (ht : 2 ≤ B)
    (he : 0 ≤ E) : posCoeff S E ≤ posCoeff B E := by
  have h1 : 1-S+S^2/2 ≤ 1-B+B^2/2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ B+S-2 by linarith)]
  have h2 : 1+S+S^2/2 ≤ 1+B+B^2/2 := by
    linarith only [hb,pow_le_pow_left₀ hs hb 2]
  rw [posCoeff_eq,posCoeff_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 euler_pos.le)
    (mul_le_mul_of_nonneg_left h2 he)

end K3.Pair
end

/-! A common upper bound after normalizing all three main terms
before summing on the extracted factors. -/
noncomputable section
open Finset Filter K3.Rosser
namespace K3.Pair

variable {N Q h d : ℕ} {a : ℝ}

theorem volume_nonneg (N Q : ℕ) : 0 ≤ volume N Q :=
  div_nonneg (sum_nonneg fun _ _ => ratio_nonneg _ _) (Nat.cast_nonneg _)

theorem mainScale_nonneg (N Q h : ℕ) (a : ℝ) : 0 ≤ mainScale N Q h a :=
  mul_nonneg (volume_nonneg _ _) (bandFactor_pos _ _ _).le

def Single (N Q h : ℕ) (a : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → (d:ℝ) ≤ power N (2*endPoint) →
    mainScale N Q h a*(eulerFactor-err a)*(1/d.totient) ≤
      a*logn N*sieving N Q h d a false ∧
    a*logn N*sieving N Q h d a true ≤
      mainScale N Q h a*(eulerFactor+err a)*(1/d.totient)

theorem Main.single {P : LinearProfile} (hP : Main P) (ha : 0 < a) (ha' : a ≤ 0.03) :
    ∀ᶠ N : ℕ in atTop, ∀ Q h, Single N Q h a := by
  filter_upwards [hP.small_primes ha ha',eventually_gt_atTop 1] with N hp hn
  intro Q h d hd hs
  obtain ⟨h1,h2⟩ := residual_range hn hd hs
  obtain ⟨hl,hu⟩ := hp (Q*h) _ h1 h2
  have hm := div_nonneg (volume_nonneg N Q) (Nat.cast_nonneg (α:=ℝ) d.totient)
  unfold mainScale sieving
  constructor
  · convert mul_le_mul_of_nonneg_left hl hm using 1 <;> ring
  · convert mul_le_mul_of_nonneg_left hu hm using 1 <;> ring

theorem Single.zero (hn : 1 < N) (ht : Single N Q h a) :
    a*logn N*sieving N Q h 1 a true ≤ mainScale N Q h a*(eulerFactor+err a) := by
  have hs : ((1:ℕ):ℝ) ≤ power N (2*endPoint) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast hn.le) (by norm_num [endPoint])
  simpa only [Nat.totient_one,Nat.cast_one,div_one,mul_one] using (ht 1 one_pos hs).2

theorem Single.first (hn : 1 < N) (ht : Single N Q h a) :
    mainScale N Q h a*(eulerFactor-err a)*rates N (Q*h) a ≤
    ∑ p ∈ band N (Q*h) a, a*logn N*sieving N Q h p a false := by
  rw [rates,mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨_,_,hx,hp',_⟩ := band_mem.mp hp
  have hs := hx.le.trans (power_mono (zero_lt_one.trans hn)
    (show endPoint ≤ 2*endPoint by norm_num [endPoint]))
  rw [← prime_eq hp']
  exact (ht p hp'.pos hs).1

theorem Single.second (hn : 1 < N) (ht : Single N Q h a) :
    (∑ p ∈ band N (Q*h) a, ∑ q ∈ Rosser.below (band N (Q*h) a) p,
      a*logn N*sieving N Q h (p*q) a true) ≤
      mainScale N Q h a*(eulerFactor+err a)*(rates N (Q*h) a ^2/2) := by
  have hp : 0 ≤ eulerFactor+err a := add_nonneg euler_pos.le (by unfold err;positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (ordered_sum_le _ primeRate)
    (mul_nonneg (mainScale_nonneg _ _ _ _) hp))
  rw [mul_sum]
  apply sum_le_sum
  intro p h1
  rw [mul_sum]
  apply sum_le_sum
  intro q h2
  obtain ⟨hq,hq'⟩ := mem_filter.mp h2
  obtain ⟨_,_,hx,hp',_⟩ := band_mem.mp h1
  obtain ⟨_,_,hy,hq'',_⟩ := band_mem.mp hq
  have hs : (↑(p*q):ℝ) ≤ power N (2*endPoint) := by
    rw [Nat.cast_mul,two_mul,← power_mul (zero_lt_one.trans hn)]
    exact mul_le_mul hx.le hy.le (Nat.cast_nonneg _) (power_nonneg _ _)
  rw [← pair_eq hp' hq'' hq']
  exact (ht _ (Nat.mul_pos hp'.pos hq''.pos) hs).2

theorem Single.bound (hn : 1 < N) (ht : Single N Q h a) :
    a*mainTerms N Q h a ≤ mainScale N Q h a*posCoeff (rates N (Q*h) a) (err a) := by
  rw [mainTerms,← mul_assoc,alternating,mul_add,mul_sub]
  simp only [mul_sum]
  unfold posCoeff
  linarith only [ht.zero hn,ht.first hn,ht.second hn]

end K3.Pair
end

/-! Two successive limits in §A.4. First N tends to
infinity with a fixed, and only then does a decrease to zero. -/
noncomputable section
open Filter K3.Rosser
open scoped Topology
namespace K3.Pair

def logBand (a : ℝ) := Real.log (endPoint/a)

def upperCoeff (a : ℝ) := posCoeff (logBand a) (err a) / a

theorem band_top :
    Tendsto (fun a : ℝ => endPoint/a) (𝓝[>] 0) atTop := by
  simpa only [div_eq_mul_inv] using
    tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num [endPoint] : 0 < endPoint)

theorem logBand_top : Tendsto logBand (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp band_top

theorem logBand_small (k : ℕ) :
    Tendsto (fun a : ℝ => a*logBand a^k) (𝓝[>] 0) (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop k (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero.comp
    band_top).const_mul endPoint
  simp only [mul_zero,Function.comp_def,Real.rpow_one,Real.rpow_natCast] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have h0 : 0 < a := ha
  have hc : 0 < endPoint := by norm_num [endPoint]
  unfold logBand
  field_simp

theorem upper_limit :
    Tendsto (fun a => upperCoeff a - roughHead a) (𝓝[>] 0) (𝓝 0) := by
  have h := (((logBand_small 0).add (logBand_small 1)).add
    ((logBand_small 2).div_const 2)).const_mul 300
  simp only [add_zero,zero_div,mul_zero,pow_zero,pow_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have h0 : 0 < a := ha
  rw [upperCoeff,posCoeff_eq,roughHead,err,logBand]
  field_simp
  ring

theorem upper_small {ε : ℝ} (he : 0 < ε) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      a ≤ 0.03 ∧ 2 ≤ logBand a ∧ upperCoeff a < roughHead a + ε := by
  have hu : ∀ᶠ a : ℝ in 𝓝[>] 0,
      a ≤ 0.03 ∧ 2 ≤ logBand a ∧ upperCoeff a < roughHead a+ε := by
    filter_upwards [upper_limit.eventually (gt_mem_nhds he),
      logBand_top.eventually (eventually_ge_atTop 2),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<0.03))]
      with a h1 h2 h3
    exact ⟨le_of_lt h3,h2,by linarith only [show upperCoeff a-roughHead a<ε from h1]⟩
  obtain ⟨a,h1,h2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hu
  exact ⟨a,h1,fun x hx h => h2 ⟨hx,h⟩⟩

theorem cut_large {a : ℝ} (ha : 0 < a) (b : ℕ) :
    ∀ᶠ N : ℕ in atTop, b ≤ cut N a := by
  filter_upwards [(power_top ha).eventually (eventually_gt_atTop (b:ℝ))] with N hn
  have h := Nat.lt_ceil.mpr hn
  unfold cut
  omega

theorem volume_bound {η : ℝ} (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ, volume N Q ≤ (1+η)*N/Q.totient := by
  filter_upwards [lengths_normal,drift_limit.eventually (gt_mem_nhds he)] with N h ht
  intro Q
  have hv := (abs_le.mp (h 0 N ⟨Nat.zero_le _,le_rfl,by simp⟩).2.2.2).2
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [hv,mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α:=ℝ) N)]

theorem mainScale_bound {b : ℕ} (hb : 2 ≤ b) {η a : ℝ} (he : 0 < η) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h →
      mainScale N (2*primorialOdd b) h a ≤ (1+η)*pairScale N (2*primorialOdd b) h := by
  let Q := 2*primorialOdd b
  have hq : 0 < Q := Nat.mul_pos (by decide) (primorialOdd_pos _)
  filter_upwards [cut_large ha b,volume_bound he] with N ht hv
  intro h hh
  apply (mul_le_mul (hv Q) (bandFactor_le hb hh ht) (bandFactor_pos _ _ _).le
    (by positivity)).trans
  simpa only [one_mul,mul_one] using
    (main_identity (N:=N) (h:=h) hq (1+η) 1).le

end K3.Pair
end

/-! Upper bound for the three ordinary terms in the Buchstab identity. -/
noncomputable section
open Filter
open scoped Topology
namespace K3.Pair

theorem Main.head {P : LinearProfile} (hs : Main P) {b : ℕ} (hb : 2 ≤ b) :
    HeadBound (2*primorialOdd b) roughHead := by
  intro ε he
  obtain ⟨u,hu,hu'⟩ := upper_small he
  refine ⟨u,hu,?_⟩
  intro a ha hau
  obtain ⟨ha',hbig,hm⟩ := hu' a ha hau
  let F := fun x : ℝ => (1+x)*posCoeff (logBand a+x) (err a)/a
  have hf : Continuous F := by unfold F posCoeff; fun_prop
  have hl : F 0 < roughHead a+ε := by simpa [F,upperCoeff] using hm
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨η,hη,ht⟩ := (hp.and
    ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hl)).exists
  have small := ha'.trans (show (0.03:ℝ) ≤ endPoint by norm_num [endPoint])
  filter_upwards [hs.single ha ha',hs.rates_le ha small hη,mainScale_bound hb hη ha,
    eventually_gt_atTop 1] with N h1 h2 h3 hn
  intro r h hr
  let Q := 2*primorialOdd b
  have hscale : 0 ≤ pairScale N Q h := by
    exact (div_nonneg (Nat.cast_nonneg N) (by positivity)).trans (pairScale_lower hb hr.pos N)
  have hc : 0 ≤ err a := by unfold err; positivity
  have hx := posCoeff_le (rates_nonneg N (Q*h) a) (h2 (Q*h)) (hbig.trans
    (le_add_of_nonneg_right hη.le)) hc
  have h0 := mul_le_mul (h3 h hr.pos) hx (posCoeff_nonneg _ hc)
    (mul_nonneg (by positivity) hscale)
  apply le_trans _ (mul_le_mul_of_nonneg_right ht.le hscale)
  have hh := (Single.bound hn (h1 Q h)).trans h0
  unfold F logBand
  apply (mul_le_mul_iff_right₀ ha).mp
  convert hh using 1
  field_simp
  ring

end K3.Pair
end
