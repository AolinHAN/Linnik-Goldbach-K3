import K3.PrimePairs.Gain
import K3.Sifted.TranslatedSieve

/-! # Prime pairs in a fixed class -/

/-! The finite upper sieve in Appendix A. The three extracted
primes always lie in the difference of the two sifting sets. -/
noncomputable section
open Filter Finset K3.Rosser
open scoped Classical
namespace K3.Pair

def primeSet (N Q a : ℕ) :=
  (population 0 N Q a).filter (admissible N)

def cut (N : ℕ) (u : ℝ) := ⌈power N u⌉₊ - 1
def factors (N L : ℕ) (u : ℝ) := primes L (cut N u)
def band (N L : ℕ) (u : ℝ) := factors N L endPoint \ factors N L u

theorem cut_mem {N L p : ℕ} {u : ℝ} :
    p ∈ factors N L u ↔ 2 < p ∧ (p:ℝ) < power N u ∧ p.Prime ∧ ¬p ∣ L := by
  rw [factors,primes_mem,cut,← Nat.lt_ceil]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩
    exact ⟨h1,by omega,h3,h4⟩
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨⟨h1,by omega⟩,h3,h4⟩

theorem band_mem {N L p : ℕ} {u : ℝ} :
    p ∈ band N L u ↔ 2 < p ∧ power N u ≤ (p:ℝ) ∧
      (p:ℝ) < power N endPoint ∧ p.Prime ∧ ¬p ∣ L := by
  rw [band,Finset.mem_sdiff,cut_mem,cut_mem]
  constructor
  · rintro ⟨⟨h1,h2,h3,h4⟩,hh⟩
    exact ⟨h1,le_of_not_gt fun hx => hh ⟨h1,hx,h3,h4⟩,h2,h3,h4⟩
  · rintro ⟨h1,h2,h3,h4,h5⟩
    exact ⟨⟨h1,h3,h4,h5⟩,fun hh => h2.not_gt hh.2.1⟩

theorem band_union {N : ℕ} (hn : 0 < N) (L : ℕ) {u : ℝ} (hu : u ≤ endPoint) :
    factors N L u ∪ band N L u = factors N L endPoint := by
  have ht : factors N L u ⊆ factors N L endPoint := by
    intro p hp
    obtain ⟨h1,h2,h3,h4⟩ := cut_mem.mp hp
    exact cut_mem.mpr ⟨h1,h2.trans_le (power_mono hn hu),h3,h4⟩
  exact union_sdiff_of_subset ht

def translated (h : ℕ) (n : ℕ) := n+h

def sieved (N Q a h : ℕ) :=
  siftCount (primeSet N Q a) (translated h) 1 (factors N (Q*h) endPoint)

def fourth (N Q a h : ℕ) (u : ℝ) :=
  third (primeSet N Q a) (translated h) (factors N (Q*h) u) (band N (Q*h) u)

def preliminary (N Q a h : ℕ) (u : ℝ) :=
  let t := primeSet N Q a
  let f := translated h
  let A := factors N (Q*h) u
  let S := band N (Q*h) u
  siftCount t f 1 A - first t f A S + second t f A S

theorem buchstab_pair {N : ℕ} (hn : 0 < N) (Q a h : ℕ) {u : ℝ} (hu : u ≤ endPoint) :
    sieved N Q a h = preliminary N Q a h u - fourth N Q a h u := by
  rw [sieved,← band_union hn _ hu]
  exact three_buchstab _ _ _ _ (fun _ hp => (band_mem.mp hp).2.2.2.1)

theorem point_survives {N n L : ℕ} (hn : 0 < N) (hs : Real.sqrt N ≤ lowPoint N)
    (hp : admissible N n) : sift (factors N L endPoint) n = 1 := by
  apply ite_eq_left
  intro p h hd
  have ht := (cut_mem.mp h).2.1
  have he := ((Nat.dvd_prime hp.1).mp hd).resolve_left (by have := (cut_mem.mp h).1;omega)
  rw [he] at ht
  have hv : power N endPoint ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact power_mono hn (by norm_num [endPoint])
  exact (ht.trans_le (hv.trans hs)).not_gt hp.2.2

theorem pair_survives {N : ℕ} (hn : 0 < N) (hs : Real.sqrt N ≤ lowPoint N)
    (Q a h : ℕ) :
    shiftProduct N Q a h (P N) (P N) ≤ logn N^2 * sieved N Q a h := by
  have h0 (p : ℕ) : 0 ≤ P N p := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  apply (shiftProduct_extend h0 h0).trans
  rw [sieved,siftCount,primeSet,sum_filter,mul_sum]
  apply sum_le_sum
  intro n _
  by_cases ha : admissible N n
  case neg => simp [P,primeCount,ha]
  rw [ite_eq_left ha,show hits (translated h n) 1 = 1 from ite_eq_left (one_dvd _),one_mul]
  by_cases hb : admissible N (n+h)
  · rw [translated,point_survives hn hs hb]
    simp [P,primeCount,ha,hb,logn,sq]
  · simp only [P,primeCount,ite_eq_right hb,Nat.cast_zero,zero_mul,mul_zero]
    exact mul_nonneg (sq_nonneg _) (sift_nonnegative _ _)

end K3.Pair
end

/-! The preliminary sieve uses the level N^.49. In the terms with
three prescribed primes we use the same estimate up to N^.4995. -/
noncomputable section
open Filter Finset K3.Rosser
open scoped Classical
namespace K3.Pair

def baseLevel (N : ℕ) := power N 0.49
def switchLevel (N : ℕ) := power N 0.4995
def volume (N Q : ℕ) := primeLength N 0 N / (Q.totient:ℝ)
def distCost (N : ℕ) := 8 * power N 0.5001

def underControl (N Q : ℕ) : Prop :=
  ∀ a h : ℕ, a.Coprime Q → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ switchLevel N →
    d.Coprime (Q*h) →
    |inProgression (primeSet N Q a) (fun _ => logn N) (translated h) d -
      volume N Q/d.totient| ≤ distCost N

theorem prime_progression_eq (N Q a h d : ℕ) :
    inProgression (primeSet N Q a) (fun _ => logn N) (translated h) d =
      inProgression (population 0 N Q a) (P N) (translated h) d := by
  rw [inProgression,primeSet,sum_filter,inProgression]
  refine sum_congr rfl fun n _ => ?_
  by_cases ht : admissible N n <;> simp [P,primeCount,logn,ht]

theorem underControl_of_progression {Q : ℕ} (hQ : 0 < Q) (h : ProgressionError) :
    ∀ᶠ N : ℕ in atTop, underControl N Q := by
  filter_upwards [prime_control h,ap_level hQ (by norm_num : (0:ℝ)<0.0005)]
    with N hp hm
  intro a l hr d hd hD hc
  obtain ⟨r,hu,he⟩ := shifted_crt hr hd hc (aligned_add 0 N l) (P N)
    (fun n hn => P_off_low (hn.trans (Nat.zero_le _)))
  have hi : d ∈ Icc 1 ⌊levelSift N 0.0005⌋₊ := by
    rw [levelSift,show (1/2:ℝ)-0.0005=0.4995 by norm_num]
    exact mem_Icc.mpr ⟨hd,Nat.le_floor hD⟩
  have ht := hp _ (Nat.mul_pos hQ hd) (hm d hi).1 _ hu 0 N le_rfl
  rw [Nat.totient_mul (Nat.coprime_mul_iff_right.mp hc).1.symm,Nat.cast_mul] at ht
  have hf : translated l = fun n => n+l := rfl
  rw [prime_progression_eq,hf,he,volume,div_div]
  exact ht

def sieving (N Q h d : ℕ) (u : ℝ) (up : Bool) :=
  volume N Q/(d.totient:ℝ) * total up (baseLevel N / d) (factors N (Q*h) u) primeRate

def signedCount (N Q a h d : ℕ) (u : ℝ) (up : Bool) :=
  ∑ n ∈ primeSet N Q a, logn N * hits (n+h) d *
    total up (baseLevel N / d) (factors N (Q*h) u) (hits (n+h))

def cost (N d : ℕ) := baseLevel N * distCost N * (d:ℝ)⁻¹

structure Ready (N L d : ℕ) (u : ℝ) : Prop where
  pos : 0 < d
  small : (d:ℝ) < baseLevel N
  cop : d.Coprime L
  free : ∀ p ∈ factors N L u, p.Coprime d
  room : ∀ p ∈ factors N L u, (p:ℝ)^2 < baseLevel N/d

theorem Ready.data {N L d : ℕ} {u : ℝ} (hd : Ready N L d u) {up : Bool} {s : Finset ℕ}
    (hs : s ∈ selected up (baseLevel N/d) (factors N L u)) :
    0 < modulus s ∧ (modulus s:ℝ) < baseLevel N/d ∧
    (modulus s).Coprime L ∧ (modulus s).Coprime d := by
  have h1 : ∀ p ∈ factors N L u, p.Prime := fun p h => (cut_mem.mp h).2.2.1
  have h2 := (lt_div_iff₀ (Nat.cast_pos.mpr hd.pos : (0:ℝ)<d)).mpr
    (by rw [one_mul];exact hd.small : (1:ℝ)*d < baseLevel N)
  have h3 : s ⊆ factors N L u := mem_powerset.mp (mem_filter.mp hs).1
  refine ⟨prod_pos fun p h => (h1 _ (h3 h)).pos,?_,?_,?_⟩
  · cases up
    · exact (lower_level h2 h1 hd.room hs).1
    · exact (upper_level h2 h1 hs).1
  · exact Nat.Coprime.prod_left fun p h =>
      (h1 _ (h3 h)).coprime_iff_not_dvd.mpr (cut_mem.mp (h3 h)).2.2.2
  · exact Nat.Coprime.prod_left fun p h => hd.free _ (h3 h)

theorem Ready.card {N L d : ℕ} {u : ℝ} (hd : Ready N L d u) (up : Bool) :
    ((selected up (baseLevel N/d) (factors N L u)).card:ℝ) ≤ baseLevel N/d := by
  have h1 : ∀ p ∈ factors N L u, p.Prime := fun p h => (cut_mem.mp h).2.2.1
  have hs : (selected up (baseLevel N/d) (factors N L u)).image modulus ⊆
      Icc 1 ⌊baseLevel N/d⌋₊ := by
    intro e he
    obtain ⟨s,h,rfl⟩ := mem_image.mp he
    exact mem_Icc.mpr ⟨(hd.data h).1,Nat.le_floor (hd.data h).2.1.le⟩
  have ht := card_le_card hs
  rw [card_image_of_injOn (modulus_injective h1 _ _),Nat.card_Icc,Nat.add_sub_cancel] at ht
  exact (Nat.cast_le.mpr ht).trans (Nat.floor_le
    (div_nonneg (power_nonneg _ _) (Nat.cast_nonneg _)))

end K3.Pair
end

/-! A signed Rosser sum for a fixed initial product d has at most
N^.49/d distinct additional moduli. The total error can therefore
be summed harmonically over the extracted primes. -/
noncomputable section
open Finset Filter K3.Rosser
open scoped Classical
namespace K3.Pair

variable {N Q a h d : ℕ} {u : ℝ}

theorem signed_error (hc : underControl N Q) (hr : PairRange N Q a h)
    (hd : Ready N (Q*h) d u) (up : Bool) :
    |signedCount N Q a h d u up - sieving N Q h d u up| ≤ cost N d := by
  let s := factors N (Q*h) u
  let D := baseLevel N / d
  let w := fun n : ℕ => logn N * hits (n+h) d
  have hp : ∀ p ∈ s, p.Prime := fun _ hv => (cut_mem.mp hv).2.2.1
  have he (t : Finset ℕ) (ht : t ∈ selected up D s) :
      Rosser.discrepancy (primeSet N Q a) w (translated h) (volume N Q/d.totient) (modulus t) ≤
        distCost N := by
    obtain ⟨hg,hg',hu,hv⟩ := hd.data ht
    have h0 := hd.pos
    have hl : (↑(d*modulus t:ℕ):ℝ) ≤ baseLevel N := by
      rw [Nat.cast_mul]
      exact ((lt_div_iff₀' (Nat.cast_pos.mpr h0)).mp hg').le
    have hn : 0 < N := by
      by_contra! hn
      have hpos := (Nat.cast_pos (α:=ℝ)).mpr hr.pos
      have hx := hr.small
      rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,zero_div] at hx
      exact hpos.not_ge hx
    have hx := hc a h hr.first _ (Nat.mul_pos hd.pos hg)
      (hl.trans (power_mono hn (by norm_num : (0.49:ℝ) ≤ 0.4995)))
      (Nat.coprime_mul_iff_left.mpr ⟨hd.cop,hu⟩)
    have hi : inProgression (primeSet N Q a) w (translated h) (modulus t) =
        inProgression (primeSet N Q a) (fun _ => logn N) (translated h) (d*modulus t) := by
      refine sum_congr rfl fun n _ => ?_
      unfold w
      rw [translated,mul_assoc,hits_coprime hv]
    rw [Rosser.discrepancy,hi,div_div]
    rwa [Nat.totient_mul hv.symm,Nat.cast_mul] at hx
  apply (signed_bound (primeSet N Q a) w (translated h) (volume N Q / d.totient)
    D hp up).trans
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul,cost]
  have ht : 0 ≤ distCost N := mul_nonneg (by norm_num) (power_nonneg _ _)
  exact (mul_le_mul_of_nonneg_right (hd.card up) ht).trans_eq (by ring)

def partialCount (N Q a h d : ℕ) (u : ℝ) :=
  logn N * siftCount (primeSet N Q a) (translated h) d (factors N (Q*h) u)

theorem partial_bracket (hc : underControl N Q) (hr : PairRange N Q a h)
    (hd : Ready N (Q*h) d u) :
    sieving N Q h d u false - cost N d ≤ partialCount N Q a h d u ∧
      partialCount N Q a h d u ≤ sieving N Q h d u true + cost N d := by
  have hp : ∀ p ∈ factors N (Q*h) u, p.Prime := fun p hv => (cut_mem.mp hv).2.2.1
  have hw (n : ℕ) : 0 ≤ logn N * hits (n+h) d :=
    mul_nonneg (Real.log_natCast_nonneg _) (hits_bounds _ _).1
  have hl := (abs_le.mp (signed_error hc hr hd false)).1
  have hu := (abs_le.mp (signed_error hc hr hd true)).2
  unfold partialCount siftCount
  simp only [mul_sum,← mul_assoc,translated]
  constructor
  · apply le_trans (b:=signedCount N Q a h d u false) (by linarith only [hl])
    exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
      (sift_bracket hp (baseLevel N/d) (n+h)).1 (hw n)
  · apply le_trans (b:=signedCount N Q a h d u true) _ (by linarith only [hu])
    exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
      (sift_bracket hp (baseLevel N/d) (n+h)).2 (hw n)

theorem ready_of_size {L : ℕ} (hn : 1 < N) (hu : u ≤ 0.04)
    (h0 : 0 < d) (ht : (d:ℝ) ≤ power N (2*endPoint)) (hd : d.Coprime L)
    (hf : ∀ p ∈ factors N L u, p.Coprime d) :
    Ready N L d u := by
  have hp := zero_lt_one.trans hn
  have hh : (1:ℝ) < N := by exact_mod_cast hn
  refine ⟨h0, ht.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hh (by norm_num [endPoint])),
    hd,hf,?_⟩
  intro p h
  rw [lt_div_iff₀ (Nat.cast_pos.mpr h0)]
  apply lt_of_le_of_lt (mul_le_mul
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (cut_mem.mp h).2.1.le 2) ht
    (Nat.cast_nonneg _) (sq_nonneg _))
  rw [power_pow hp,power_mul hp]
  apply Real.rpow_lt_rpow_of_exponent_lt hh
  norm_num [endPoint]
  linarith

theorem ready_one {L : ℕ} (hn : 1 < N) (hu : u ≤ 0.04) :
    Ready N L 1 u := by
  refine ready_of_size hn hu one_pos ?_ (Nat.coprime_one_left _) (fun _ _ =>
    Nat.coprime_one_right _)
  rw [Nat.cast_one]
  exact Real.one_le_rpow (by exact_mod_cast hn.le) (by norm_num [endPoint])

theorem ready_prime {L p : ℕ} (hn : 1 < N) (hu : u ≤ 0.04) (hp : p ∈ band N L u) :
    Ready N L p u := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := band_mem.mp hp
  refine ready_of_size hn hu h4.pos (h3.le.trans (power_mono (zero_lt_one.trans hn)
    (by norm_num [endPoint]))) (h4.coprime_iff_not_dvd.mpr h5) ?_
  intro r hr
  obtain ⟨_,h6,h7,_⟩ := cut_mem.mp hr
  exact (Nat.coprime_primes h7 h4).mpr (Nat.cast_lt.mp (h6.trans_le h2)).ne

theorem ready_two {L p q : ℕ} (hn : 1 < N) (hu : u ≤ 0.04)
    (hp : p ∈ band N L u) (hq : q ∈ band N L u) :
    Ready N L (p*q) u := by
  have h1 := ready_prime hn hu hp
  have h2 := ready_prime hn hu hq
  apply ready_of_size hn hu (Nat.mul_pos h1.pos h2.pos) _
    (Nat.coprime_mul_iff_left.mpr ⟨h1.cop,h2.cop⟩)
    (fun r hr => Nat.coprime_mul_iff_right.mpr ⟨h1.free r hr,h2.free r hr⟩)
  rw [Nat.cast_mul,two_mul,← power_mul (zero_lt_one.trans hn)]
  exact mul_le_mul (band_mem.mp hp).2.2.1.le (band_mem.mp hq).2.2.1.le
    (Nat.cast_nonneg _) (power_nonneg _ _)

end K3.Pair
end

/-! The first three terms of Buchstab's identity. Their signed
Rosser main terms involve no prime counts in progressions. -/
noncomputable section
open Filter Finset K3.Rosser
open scoped Classical
namespace K3.Pair

def alternating (s : Finset ℕ) (F : Bool → ℕ → ℝ) :=
  F true 1 - (∑ p ∈ s, F false p) + ∑ p ∈ s, ∑ q ∈ Rosser.below s p, F true (p*q)

def mainTerms (N Q h : ℕ) (u : ℝ) :=
  logn N * alternating (band N (Q*h) u) (fun up d => sieving N Q h d u up)

def totalError (N : ℕ) (s : Finset ℕ) :=
  cost N 1 + (∑ p ∈ s, cost N p) + ∑ p ∈ s, ∑ q ∈ Rosser.below s p, cost N (p*q)

variable {N Q a h L : ℕ} {u : ℝ}

theorem preliminary_eq (N Q a h : ℕ) (u : ℝ) :
    logn N * preliminary N Q a h u =
      alternating (band N (Q*h) u) (fun _ d => partialCount N Q a h d u) := by
  simp only [preliminary,first,second,alternating,partialCount,mul_add,mul_sub,mul_sum]

theorem preliminary_bound (hc : underControl N Q) (hr : PairRange N Q a h)
    (hn : 1 < N) (hu : u ≤ 0.04) :
    logn N^2 * preliminary N Q a h u ≤
      mainTerms N Q h u + logn N * totalError N (band N (Q*h) u) := by
  let s := band N (Q*h) u
  have h0 := (partial_bracket hc hr (ready_one hn hu)).2
  have h1 : (∑ p ∈ s, sieving N Q h p u false) - (∑ p ∈ s, cost N p) ≤
      ∑ p ∈ s, partialCount N Q a h p u := by
    rw [← sum_sub_distrib]
    exact sum_le_sum fun p hp => (partial_bracket hc hr (ready_prime hn hu hp)).1
  have h2 : (∑ p ∈ s, ∑ q ∈ Rosser.below s p, partialCount N Q a h (p*q) u) ≤
      (∑ p ∈ s, ∑ q ∈ Rosser.below s p, sieving N Q h (p*q) u true) +
      ∑ p ∈ s, ∑ q ∈ Rosser.below s p, cost N (p*q) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    rw [← sum_add_distrib]
    exact sum_le_sum fun q hq =>
      (partial_bracket hc hr (ready_two hn hu hp (mem_filter.mp hq).1)).2
  rw [sq,mul_assoc,preliminary_eq,mainTerms,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg _)
  unfold alternating totalError
  unfold s at h1 h2
  linarith only [h0,h1,h2]

theorem band_subset (hn : 0 < N) (L : ℕ) (u : ℝ) : band N L u ⊆ Icc 1 N := by
  intro p h
  obtain ⟨h1,_,h2,_,_⟩ := band_mem.mp h
  exact mem_Icc.mpr ⟨by omega,Nat.cast_le.mp (h2.le.trans
    ((power_mono hn (by norm_num [endPoint] : endPoint ≤ 1)).trans_eq (power_one _)))⟩

theorem harmonic_on {s : Finset ℕ} (hs : s ⊆ Icc 1 N) (hl : 1 ≤ logn N) :
    ∑ p ∈ s, (p:ℝ)⁻¹ ≤ 2*logn N :=
  (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by positivity)).trans
    (harmonic_le_log le_rfl hl)

theorem error_bound (hn : 0 < N) (hl : 1 ≤ logn N) {s : Finset ℕ} (hs : s ⊆ Icc 1 N) :
    logn N * totalError N s ≤ 56 * logn N^3 * power N 0.9901 := by
  let c := baseLevel N * distCost N
  have h0 := zero_lt_one.trans_le hl
  have hc : 0 ≤ c := mul_nonneg (power_nonneg _ _) (mul_nonneg (by norm_num) (power_nonneg _ _))
  have he : c = 8 * power N 0.9901 := by
    unfold c baseLevel distCost
    rw [mul_left_comm,power_mul hn,show (0.49:ℝ)+0.5001=0.9901 by norm_num]
  have h1 : (∑ p ∈ s, cost N p) ≤ c*(2*logn N) := by
    simpa only [cost,c,mul_sum] using mul_le_mul_of_nonneg_left (harmonic_on hs hl) hc
  have h2 (p : ℕ) (_ : p ∈ s) :
      (∑ q ∈ Rosser.below s p, cost N (p*q)) ≤ (c*(2*logn N))*(p:ℝ)⁻¹ := by
    have hu := harmonic_on (show Rosser.below s p ⊆ Icc 1 N from (filter_subset _ _).trans hs) hl
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hc)
      (by positivity : 0 ≤ (p:ℝ)⁻¹))
    rw [mul_sum,sum_mul]
    exact le_of_eq (sum_congr rfl fun q _ => by rw [cost,Nat.cast_mul,mul_inv_rev];unfold c;ring)
  have h3 : (∑ p ∈ s, ∑ q ∈ Rosser.below s p, cost N (p*q)) ≤ c*(2*logn N)*(2*logn N) := by
    apply (sum_le_sum h2).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (harmonic_on hs hl) (mul_nonneg hc (by positivity))
  have h4 : cost N 1 = c := by simp [cost,c]
  have hv : totalError N s ≤ c*(7*logn N^2) := by
    rw [totalError,h4]
    have hw : 1+2*logn N+4*logn N^2 ≤ 7*logn N^2 := by nlinarith only [hl]
    linarith only [h1,h3,mul_le_mul_of_nonneg_left hw hc]
  rw [he] at hv
  exact (mul_le_mul_of_nonneg_left hv h0.le).trans_eq (by ring)

end K3.Pair
end

/-! The contribution of the absolute progression errors in the
first three terms of (A.17) tends to zero uniformly after division
by the singular series. -/
noncomputable section
open Filter Finset K3.Rosser
open scoped Classical
namespace K3.Pair

theorem head_small {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h → ∀ u : ℝ,
      logn N * totalError N (band N (2*primorialOdd b*h) u) ≤
        ε * pairScale N (2*primorialOdd b) h := by
  let Q := 2*primorialOdd b
  have hq : 0 < Q := Nat.mul_pos (by decide) (primorialOdd_pos b)
  filter_upwards [log_power_small 3 56 (by norm_num : (0.9901:ℝ)<1)
      (show 0 < ε/(2*Q:ℝ) by positivity),
    logn_top.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0]
    with N hs hl hn
  intro h hh u
  exact (error_bound hn hl (band_subset hn _ u)).trans
    (hs.trans (by rw [div_mul_eq_mul_div,mul_div_assoc];exact
      mul_le_mul_of_nonneg_left (pairScale_lower hb hh N) he.le))

theorem upper_from_head (primes : ProgressionError) {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a h, PairRange N (2*primorialOdd b) a h →
    ∀ u : ℝ, u ≤ 0.04 →
      shiftProduct N (2*primorialOdd b) a h (P N) (P N) ≤
        mainTerms N (2*primorialOdd b) h u + ε*pairScale N (2*primorialOdd b) h -
          logn N^2 * fourth N (2*primorialOdd b) a h u := by
  have hq := Nat.mul_pos (by decide : 0 < 2) (primorialOdd_pos b)
  filter_upwards [underControl_of_progression hq primes,head_small hb he,
    sqrt_cut,eventually_gt_atTop 1] with N hc hs hx hn
  intro a h hr u hu
  have h0 := zero_lt_one.trans hn
  apply (pair_survives h0 hx _ _ _).trans
  rw [buchstab_pair h0 _ _ _ (hu.trans (by norm_num [endPoint])),mul_sub]
  exact sub_le_sub ((preliminary_bound hc hr hn hu).trans
      (add_le_add le_rfl (hs _ hr.pos u))) le_rfl

def HeadBound (Q : ℕ) (A : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u₀ : ℝ, 0 < u₀ ∧
    ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ᶠ N : ℕ in atTop, ∀ a h, PairRange N Q a h →
      mainTerms N Q h u ≤ (A u+ε)*pairScale N Q h

def TripleBound (Q : ℕ) (B : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u₀ : ℝ, 0 < u₀ ∧
    ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ᶠ N : ℕ in atTop, ∀ a h, PairRange N Q a h →
      (B u-ε)*pairScale N Q h ≤ logn N^2 * fourth N Q a h u

def Combined (A B : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u ≤ u₀ → A u-B u ≤ c+ε

theorem combine (primes : ProgressionError) {b : ℕ} (hb : 2 ≤ b) {A B : ℝ → ℝ} {c : ℝ}
    (hA : HeadBound (2*primorialOdd b) A) (hB : TripleBound (2*primorialOdd b) B)
    (hC : Combined A B c) (hc : c < 3.415) :
    ∀ᶠ N : ℕ in atTop, FixedPairUpper N (2*primorialOdd b) (P N) (P N) 3.415 := by
  let ε := (3.415-c)/4
  have he : 0 < ε := by unfold ε;linarith
  obtain ⟨a,ha,ha'⟩ := hA ε he
  obtain ⟨d,hd,hd'⟩ := hB ε he
  obtain ⟨r,hr,hr'⟩ := hC ε he
  let u := min (0.04:ℝ) (min a (min d r))
  have hu : 0 < u := by unfold u;positivity
  have ha₁ : u ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hd₁ : u ≤ d := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₁ : u ≤ r := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht : (A u+ε)+ε-(B u-ε) ≤ 3.415 := by
    have hv : 4*ε=3.415-c := by unfold ε;ring
    linarith only [hr' _ hu hr₁,hv]
  filter_upwards [upper_from_head primes hb he,ha' u hu ha₁,hd' u hu hd₁] with N hp hi hj
  intro x h hx
  have hm := (div_nonneg (Nat.cast_nonneg N) (by positivity)).trans
    (pairScale_lower hb hx.pos N)
  apply (hp x h hx u (min_le_left _ _)).trans
  have hl := mul_le_mul_of_nonneg_right ht hm
  linarith only [hl,hi x h hx,hj x h hx]

theorem classes (primes : ProgressionError) {b : ℕ} (hb : 2 ≤ b) {A B : ℝ → ℝ} {c : ℝ}
    (hA : HeadBound (2*primorialOdd b) A) (hB : TripleBound (2*primorialOdd b) B)
    (hC : Combined A B c) (hc : c < 3.415) : PairClasses (primorialOdd b) := by
  unfold PairClasses EventuallyEven
  filter_upwards [combine primes hb hA hB hC hc,prime_support (primorialOdd b),
    max_power,three_small] with N hh hp hl hn _
  intro i hi j hj hij
  exact both_D (primorialOdd_odd b) hn hl hp hp hh hh hi hj hij

end K3.Pair
end

/-! Appendix A reduced to the ordinary main terms of the first
three sums and a lower estimate for the last, extracted triple.
The first three remainders use the progression estimate at level 0.49. -/
noncomputable section
open Filter Finset
namespace K3.Pair

def lowerIntegral (P : LinearProfile) (a : ℝ) := outer P.f a + Cubes.gain

theorem combined_bound (P : LinearProfile) :
    Combined roughHead (lowerIntegral P) (baselineCap - 0.028) := by
  intro ε he
  refine ⟨endPoint,by norm_num [endPoint],fun a ha ha' => ?_⟩
  rw [lowerIntegral]
  linarith only [baseline P ha ha',Cubes.gain_lower P,he]

theorem pair_classes (primes : ProgressionError) {b : ℕ} (hb : 2 ≤ b) (P : LinearProfile)
    (h : HeadBound (2*primorialOdd b) roughHead)
    (t : TripleBound (2*primorialOdd b) (lowerIntegral P)) :
    PairClasses (primorialOdd b) :=
  classes primes hb h t (combined_bound P) pair_constant

end K3.Pair
end
