import K3.Correlations.Diagonal

/-! # The two weights on ordered products of primes -/

/-! Passing from unshifted estimates in a reduced class modulo Q
to the shifted product which enters the mean square. Both signs of
the original difference are treated by interchanging the factors. -/
noncomputable section
open Finset Filter
namespace K3

structure PairRange (N Q a h : ℕ) : Prop where
  pos : 0 < h
  even : Even h
  small : (h:ℝ) ≤ (N:ℝ)/(Real.log N)^20
  first : a.Coprime Q
  second : (a+h).Coprime Q

def shiftProduct (N Q a h : ℕ) (f g : ℕ → ℝ) :=
  classSum 0 (N-h) Q a (fun n => f n*g (n+h))

def pairScale (N Q h : ℕ) : ℝ := (N:ℝ)*Q/(Q.totient:ℝ)^2 * series Q h

def FixedPairUpper (N Q : ℕ) (f g : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ a h, PairRange N Q a h → shiftProduct N Q a h f g ≤ c * pairScale N Q h

theorem classD_swap (N q i j : ℕ) (f g : ℕ → ℝ) (x : ZMod q) :
    classD N q f g i j x = classD N q g f j i x := by
  simp only [classD,mul_comm]

theorem kernelD_swap (q i j : ℕ) (x : ZMod q) :
    kernelD q i j x = kernelD q j i x := by
  rw [kernelD,kernelD,difPower_abs,difPower_abs,add_comm (2^i-2^j),mul_comm (rho q i x)]

theorem pairScale_lift {N q h : ℕ} [NeZero q] (ho : Odd q) (hn : 0 < N) (c : ℝ) :
    (q:ℝ)*(c*pairScale N (2*q) h)/(2*N) =
      c*(series (2*q) h*(kappa q*kappa q)) := by
  have hq := Nat.totient_pos.mpr (NeZero.pos q)
  rw [pairScale,Nat.totient_mul (Nat.coprime_two_left.mpr ho),Nat.totient_two,one_mul,kappa]
  push_cast
  field_simp

theorem positive_D {N q i j : ℕ} [NeZero q] (ho : Odd q) (hn : 3*2^length N < N)
    (hl : ((2^length N:ℕ):ℝ) ≤ (N:ℝ)/(Real.log N)^20)
    {f g : ℕ → ℝ} (hf : AdmissibleSupport N q f) (hg : AdmissibleSupport N q g)
    {c : ℝ} (h : FixedPairUpper N (2*q) f g c)
    (hi : i ∈ Icc 1 (length N)) (hj : j ∈ Icc 1 (length N)) (hij : j < i) :
    DUpper N q f g i j c := by
  intro x
  let d : ℕ := 2^i-2^j
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hn
  have hp := Nat.pow_lt_pow_right (by decide : 1 < 2) hij
  have hd : 0 < d := Nat.sub_pos_of_lt hp
  have ds : Even d := (power_even (mem_Icc.mp hi).1).tsub (power_even (mem_Icc.mp hj).1)
  obtain ⟨a,ha,hx,hg'⟩ := lift_odd ho i x
  have hu := lift_allowed ha hx
  have he : (a+d:ℕ).Coprime (2*q) ↔ allowed q x j := by
    apply lift_allowed (ha.add_even ds)
    rw [Nat.cast_add,hx,show d = 2^i-2^j from rfl,Nat.cast_sub hp.le]
    push_cast;ring
  have h₁ : difPower i j = d := by rw [difPower_abs,Nat.sub_eq_zero_of_le hp.le,add_zero]
  rw [D_class hn hi hj hg' hf hg,kernelD,h₁]
  by_cases hv : a.Coprime (2*q) ∧ allowed q x j
  · have h₂ : rho q i x = kappa q := ite_eq_left (hu.mp hv.1)
    have h₃ : rho q j x = kappa q := ite_eq_left hv.2
    have h₄ : (d:ℝ) ≤ (N:ℝ)/(Real.log N)^20 := by
      apply le_trans _ hl
      exact Nat.cast_le.mpr ((Nat.sub_le _ _).trans
        (Nat.pow_le_pow_right (by decide) (mem_Icc.mp hi).2))
    have hf' : secondD i j = fun n => n+d := by
      funext n;unfold secondD d;omega
    have hb := h a d ⟨hd,ds,h₄,hv.1,he.mpr hv.2⟩
    rw [h₂,h₃,hf',loD,Nat.sub_eq_zero_of_le hp.le,hiD,normalizedClass,
      ← pairScale_lift ho hN c]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) (by positivity)
  · have hz : rho q i x * rho q j x = 0 := by
      by_cases h' : a.Coprime (2*q)
      · simp [rho,show ¬allowed q x j from fun h₀ => hv ⟨h',h₀⟩]
      · simp [rho,mt hu.mpr h']
    rw [profile_zeros (lift_D hn hi hj hg') hv hf hg,hz,mul_zero,mul_zero]

theorem both_D {N q i j : ℕ} [NeZero q] (ho : Odd q) (hn : 3*2^length N < N)
    (hl : ((2^length N:ℕ):ℝ) ≤ (N:ℝ)/(Real.log N)^20)
    {f g : ℕ → ℝ} (hf : AdmissibleSupport N q f) (hg : AdmissibleSupport N q g)
    {c : ℝ} (h : FixedPairUpper N (2*q) f g c) (h' : FixedPairUpper N (2*q) g f c)
    (hi : i ∈ Icc 1 (length N)) (hj : j ∈ Icc 1 (length N)) (hij : i ≠ j) :
    DUpper N q f g i j c := by
  rcases lt_or_gt_of_ne hij with ht|ht
  · intro x
    rw [classD_swap,kernelD_swap]
    exact positive_D ho hn hl hg hf h' hj hi ht x
  · exact positive_D ho hn hl hf hg h hi hj ht

end K3
end

/-! §7. The class mean of a single shifted score, and the passing
of estimates with signed shifts to the two terms in the square. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace K3

theorem rough_support {i : ℕ} (hi : i < 104) (q : ℕ) [NeZero q] :
    ∀ᶠ N : ℕ in atTop, AdmissibleSupport N q (squared N i) ∧
      AdmissibleSupport N q (firstSift N i) ∧ AdmissibleSupport N q (sifted N i) := by
  have ht : 0 < meshT i := lt_of_lt_of_le (by norm_num) (t_range hi).1
  filter_upwards [(power_top ht).eventually (eventually_gt_atTop (↑(2*q:ℕ):ℝ))]
    with N hn
  have hs (n) (h : rough N (meshT i) n) : 1 ≤ n ∧ n ≤ N ∧ n.Coprime (2*q) := by
    have hu : (0:ℝ) < n := lt_of_le_of_lt (by positivity) h.1.2
    refine ⟨Nat.cast_pos.mp hu,h.1.1,Nat.coprime_of_dvd ?_⟩
    intro p hp hpn hpq
    have hv := Nat.le_of_dvd (Nat.mul_pos (by decide) (NeZero.pos q)) hpq
    exact hn.not_ge ((h.2 p hp hpn).trans (Nat.cast_le.mpr hv))
  refine ⟨fun n h => hs n ?_,fun n h => hs n ?_,fun n h => hs n ?_⟩
  all_goals
    by_contra hu
    exact h (by simp [firstSift,squared,sifted,flag,hu])

theorem single_shift_class {N q a i : ℕ} {x : ZMod q} (hi : i ∈ Icc 1 (length N))
    (hl : liftClass q i a x) {f : ℕ → ℝ} (hf : AdmissibleSupport N q f) :
    classMass N q f i x = (q:ℝ)*classSum 0 N (2*q) a f/(2*N) := by
  have hu := Nat.pow_le_pow_right (show 0 < 2 by decide) (mem_Icc.mp hi).2
  have he := reindex_shift hl hf (L:=0) (U:=N)
    (range (cutoff N (length N)+1)) (fun _ => 1) (fun _ => 1) id
    (fun n h => ⟨mem_range.mpr
      (Nat.lt_succ_of_le (Nat.add_le_add (mem_Ioc.mp h).2 hu)),rfl⟩)
    (fun y _ h _ => by
      obtain ⟨h1,h2⟩ := tr_support hf h
      exact ⟨y-2^i,mem_Ioc.mpr (by omega),Nat.sub_add_cancel h1.le⟩)
  simpa only [classMass,normalizedClass,mul_one] using he

def MassUpper (Q i : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven fun N => ∀ a : ℕ, a.Coprime Q →
    (Q.totient:ℝ)*classSum 0 N Q a (squared N i) ≤ (scoreD i+ε)*N

theorem rough_mass_of_upper {q i : ℕ} [NeZero q] (ho : Odd q) (hi : i < 104)
    (h : MassUpper (2*q) i) : RoughMass q i := by
  intro ε he
  have hk := kappa_pos q
  have hb := h (2*ε/kappa q) (by positivity)
  unfold EventuallyEven at *
  filter_upwards [hb,rough_support hi q,eventually_gt_atTop 0] with N hN hs hn hev
  intro j hj x
  obtain ⟨a,ha,hx,hl⟩ := lift_odd ho j x
  rw [single_shift_class hj hl hs.1]
  have hu := lift_allowed ha hx
  by_cases hc : a.Coprime (2*q)
  · have hm := hN hev a hc
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr ho),Nat.totient_two,one_mul] at hm
    have hp := Nat.totient_pos.mpr (NeZero.pos q)
    rw [show rho q j x = kappa q from ite_eq_left (hu.mp hc)]
    have hu' := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ kappa q/(2*N:ℝ) by positivity)
    rwa [show kappa q/(2*N:ℝ)*((q.totient:ℝ)*classSum 0 N (2*q) a (squared N i)) =
      (q:ℝ)*classSum 0 N (2*q) a (squared N i)/(2*N) by unfold kappa;field_simp,
      show kappa q/(2*N:ℝ)*((scoreD i+2*ε/kappa q)*N) =
        scoreD i/2*kappa q + ε by field_simp] at hu'
  · have hz : classSum 0 N (2*q) a (squared N i) = 0 := by
      refine sum_eq_zero fun n h' => ?_
      by_contra hy
      exact hc ((class_unit (mem_filter.mp h').2).mp (hs.1 n hy).2.2)
    simp [hz,rho,mt hu.mpr hc,he.le]

def SieveUpper (Q i : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven fun N =>
    ∀ l, l=i ∨ l=31 →
      FixedPairUpper N Q (firstSift N i) (sifted N l) (sieveUpper l * scoreG i + ε) ∧
      FixedPairUpper N Q (sifted N l) (firstSift N i) (sieveUpper l * scoreG i + ε)

theorem rough_sieve_of_upper {q i : ℕ} [NeZero q] (ho : Odd q) (hi : i < 104)
    (h : SieveUpper (2*q) i) : RoughUpper q i := by
  intro ε he
  have hb := h ε he
  unfold EventuallyEven at *
  filter_upwards [hb,rough_support hi q,rough_support (by decide : 31 < 104) q,
    three_small,max_power] with N hN hr hr' hn hl hev
  intro l ht j hj k hk hjk
  have hs : AdmissibleSupport N q (sifted N l) := by
    rcases ht with rfl|rfl
    · exact hr.2.2
    · exact hr'.2.2
  exact both_D ho hn hl hr.2.1 hs (hN hev l ht).1 (hN hev l ht).2 hj hk hjk

end K3
end

/-! A uniform lower bound for the singular series. We use it to
absorb absolute exceptional-set errors in relative sieve bounds. -/
noncomputable section
open Finset Filter
namespace K3

theorem euler_lower {b n : ℕ} (hb : 2 ≤ b) (hn : b ≤ n) (h : ℕ) :
    1 - 1/(n:ℝ)^2 ≤ eulerFactor (2*primorialOdd b) h (n+1) := by
  have ht : (2:ℝ) ≤ n := by exact_mod_cast hb.trans hn
  have h0 : 0 < (n:ℝ) := by linarith
  have he : 0 ≤ 1-1/(n:ℝ)^2 := sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr (by nlinarith))
  rw [euler_split hb]
  have hp : 1 - 1/(n:ℝ)^2 ≤ baseline b (n+1) := by
    rw [baseline,localLoss]
    split
    · rw [Nat.cast_succ,add_sub_cancel_right]
    · rw [sub_zero];exact sub_le_self _ (by positivity)
  have hg : 1 ≤ gain b h (n+1) := by
    rw [gain]
    split
    · exact le_add_of_nonneg_right (div_nonneg one_pos.le
        (by rw [Nat.cast_succ];linarith))
    · exact le_rfl
  exact hp.trans (le_mul_of_one_le_right (he.trans hp) hg)

theorem prefix_lower {b : ℕ} (hb : 2 ≤ b) (h : ℕ) {n : ℕ} (hn : b ≤ n) :
    (n:ℝ)/(2*((n:ℝ)-1)) ≤ prodQ b n h := by
  induction n, hn using Nat.le_induction with
  | base =>
    have he : (2:ℝ) ≤ b := by exact_mod_cast hb
    rw [prodQ,Ioc_self,prod_empty,div_le_one (by linarith)]
    linarith
  | succ n hn ih =>
    have ht : (2:ℝ) ≤ n := by exact_mod_cast hb.trans hn
    have hp : 0 < (n:ℝ) := by linarith
    have hq : 0 < (n:ℝ)-1 := by linarith
    have hu : 0 ≤ 1-1/(n:ℝ)^2 := sub_nonneg.mpr
      ((div_le_one (by positivity)).mpr (by nlinarith))
    have hm := mul_le_mul ih (euler_lower hb hn h) hu
      (prodQ_nonnegative hb n h)
    rw [prodQ,prod_Ioc_succ_top hn,Nat.cast_succ,add_sub_cancel_right]
    apply le_trans _ hm
    apply le_of_eq
    field_simp
    ring

theorem series_lower {b h : ℕ} (hb : 2 ≤ b) (hh : 0 < h) :
    1/2 ≤ series (2*primorialOdd b) h := by
  apply ge_of_tendsto (partial_series hb hh.ne')
  filter_upwards [eventually_ge_atTop b] with n hn
  have ht : (2:ℝ) ≤ n := by exact_mod_cast hb.trans hn
  apply le_trans _ (prefix_lower hb h hn)
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem pairScale_lower {b h : ℕ} (hb : 2 ≤ b) (hh : 0 < h) (N : ℕ) :
    (N:ℝ)/(2*↑(2*primorialOdd b:ℕ)) ≤ pairScale N (2*primorialOdd b) h := by
  let Q := 2*primorialOdd b
  have hQ : 0 < Q := Nat.mul_pos (by decide) (primorialOdd_pos _)
  have hφ := Nat.totient_pos.mpr hQ
  have he : ((Q.totient:ℝ))^2 ≤ (Q:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.totient_le Q)) _
  have hu := div_le_div_of_nonneg_left (show 0 ≤ (N:ℝ)*Q by positivity)
    (by positivity) he
  have hv := mul_le_mul hu (series_lower hb hh) (by norm_num) (by positivity)
  refine le_trans ?_ hv
  change (N:ℝ)/(2*Q) ≤ (N:ℝ)*Q/(Q:ℝ)^2*(1/2)
  exact le_of_eq (by field_simp)

end K3
end

/-! The exceptional integers in §7.1. The estimate is independent
of the residue class and of the shift. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace K3

def squareExceptions (N i : ℕ) :=
  (Icc 1 N).filter fun n => rough N (meshT i) n ∧ ¬Squarefree n

theorem square_mult (N : ℕ) {p : ℕ} (hp : 0 < p) :
    ((((Icc 1 N).filter fun n => p*p ∣ n).card:ℕ):ℝ) ≤ (N:ℝ)/(p:ℝ)^2 := by
  have h0 : 0 < p*p := by positivity
  by_cases he : p*p ≤ N
  · rw [grid_multiples (mem_Icc.mpr ⟨h0,he⟩)]
    apply (Nat.cast_le.mpr (card_image_le (f:=fun d : ℕ => d*(p*p)))).trans
    rw [Nat.card_Icc,Nat.add_sub_cancel,le_div_iff₀ (by positivity)]
    exact_mod_cast (show N/(p*p)*p^2 ≤ N by rw [sq];exact Nat.div_mul_le_self _ _)
  · have ht : ((Icc 1 N).filter fun n => p*p ∣ n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hv,h⟩ := mem_filter.mp hn
      exact he ((Nat.le_of_dvd (mem_Icc.mp hv).1 h).trans (mem_Icc.mp hv).2)
    rw [ht,card_empty,Nat.cast_zero];positivity

theorem reciprocal_sq_tail {d N : ℕ} (hd : 0 < d) (hn : d ≤ N) :
    (∑ j ∈ Ioc d N, (1:ℝ)/(j:ℝ)^2) ≤ 1/d-1/N := by
  induction N, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hu : (0:ℝ) < n := by exact_mod_cast hd.trans_le hn
    have he : 1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
      field_simp;linarith only [hu]
    rw [sum_Ioc_succ_top hn,Nat.cast_succ]
    linarith only [he,ih]

theorem square_cover {N i d : ℕ} (hd : (d:ℝ) < power N (meshT i)) :
    squareExceptions N i ⊆ (Ioc d N).biUnion (fun p => (Icc 1 N).filter fun n => p*p ∣ n) := by
  intro n hn
  obtain ⟨h0,hr,hs⟩ := mem_filter.mp hn
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hpn⟩ := hs
  have hv : p ∣ n := (dvd_mul_right _ _).trans hpn
  have h1 := Nat.cast_lt.mp (hd.trans_le (hr.2 p hp hv))
  have h2 := (Nat.le_of_dvd (mem_Icc.mp h0).1 hv).trans (mem_Icc.mp h0).2
  exact mem_biUnion.mpr ⟨p,mem_Ioc.mpr ⟨h1,h2⟩,mem_filter.mpr ⟨h0,hpn⟩⟩

theorem square_size {N i d : ℕ} (hd : (d:ℝ) < power N (meshT i)) (hp : 0 < d)
    (hn : d ≤ N) :
    ((squareExceptions N i).card:ℝ) ≤ (N:ℝ)/d := by
  have hc := (card_le_card (square_cover hd)).trans card_biUnion_le
  apply (Nat.cast_le.mpr hc).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (fun p h => square_mult N (hp.trans (mem_Ioc.mp h).1))).trans
  have ht := (reciprocal_sq_tail hp hn).trans
    (sub_le_self (1/(d:ℝ)) (by positivity))
  have hv := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) N)
  simp only [mul_sum,← mul_div_assoc,mul_one] at hv
  exact hv

theorem exceptional_size {i : ℕ} (hi : i < 104) :
    ∀ᶠ N : ℕ in atTop,
      ((squareExceptions N i).card:ℝ)*power N (meshT i) ≤ 2*N := by
  have hs : 0 < meshT i := lt_of_lt_of_le (by norm_num) (t_range hi).1
  filter_upwards [const_power 4 hs,eventually_gt_atTop 0] with N ht hn
  let d := ⌊power N (meshT i)-1⌋₊
  have h0 : (d:ℝ) ≤ power N (meshT i)-1 := Nat.floor_le (by linarith)
  have hd : (d:ℝ) < power N (meshT i) := by linarith only [h0]
  have h1 : power N (meshT i)-1 < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have h2 : power N (meshT i) ≤ 2*d := by linarith only [ht,h1]
  have hp : 0 < d := Nat.cast_pos.mp (by linarith only [ht,h1] : (0:ℝ) < d)
  have hv : d ≤ N := Nat.cast_le.mp (hd.le.trans
    ((power_mono hn (show meshT i ≤ 1 by linarith only [(t_range hi).2])).trans_eq (power_one _)))
  have hz := (le_div_iff₀ (by positivity : (0:ℝ) < d)).mp (square_size hd hp hv)
  linarith only [hz,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ)
    (squareExceptions N i).card)]

end K3
end

/-! Removing repeated prime factors in (7.4) and (7.5). In the
non-squarefree part a very crude bound by the divisor function suffices. -/
noncomputable section
open Filter Finset
namespace K3

theorem score_abs (N i : ℕ) {n : ℕ} (hn : 0 < n) :
    |score N i n| ≤ 2*(n.divisors.card:ℝ) := by
  have h : |divisorSum N i n| ≤ (n.divisors.card:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have hv (d : ℕ) (_ : d ∈ n.divisors) :
        |mu d * cStar i (Real.log d/logn N)| ≤ 1 := by
      obtain ⟨ha,hb⟩ := cStar_bound i (Real.log d/logn N)
      rw [abs_mul,abs_of_nonneg ha]
      exact (mul_le_of_le_one_right (abs_nonneg _) hb.le).trans (mu_le _)
    exact (sum_le_sum hv).trans_eq (by simp)
  have hc : (1:ℝ) ≤ n.divisors.card := by
    exact_mod_cast (show 1 ≤ n.divisors.card from
      card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd n,hn.ne'⟩⟩)
  rw [score,two_mul]
  exact (abs_sub _ _).trans (add_le_add (le_trans (by split <;> norm_num :
    |(if n.Prime then (1:ℝ) else 0)| ≤ 1) hc) h)

theorem score_weight {i : ℕ} (hi : i < 104) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ N →
      squared N i n ≤ power N 0.04 ∧
      ∀ l m : ℕ, firstSift N i n * sifted N l m ≤ power N 0.04 := by
  obtain ⟨hf,hf'⟩ := mix_range hi
  filter_upwards [tau_uniform (by norm_num : (0:ℝ)<0.01) 2 (by decide),
    absorb_log 2 (4/mixing i) (by norm_num : (0:ℝ)<0.03),
    logn_top.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with N hd hg hl hn
  intro n h1 h2
  have hp := zero_lt_one.trans_le hl
  have hu : 0 ≤ squared N i n := mul_nonneg (mul_nonneg hp.le (flag_bounds _ _ _).1)
    (sq_nonneg _)
  have hm : squared N i n ≤ 4*logn N*power N 0.01 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (score_abs N i h1) 2
    rw [sq_abs,mul_pow] at h
    have h' := mul_le_mul_of_nonneg_left (hd n h1 h2) (by norm_num : (0:ℝ)≤2^2)
    exact (mul_le_mul (mul_le_of_le_one_right hp.le (flag_bounds N i n).2)
      (h.trans h') (sq_nonneg _) hp.le).trans_eq (by ring)
  have hs : squared N i n / mixing i * logn N ≤ power N 0.04 := by
    apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm hf.le) hp.le).trans
    have hk := mul_le_mul_of_nonneg_right hg (power_nonneg N 0.01)
    rw [power_mul hn,show (0.03:ℝ)+0.01=0.04 by norm_num] at hk
    exact le_trans (le_of_eq (by ring)) hk
  constructor
  · refine le_trans ?_ hs
    exact (le_div_self hu hf hf').trans
      (le_mul_of_one_le_right (div_nonneg hu hf.le) hl)
  · intro l m
    have hr : mixing i ≤ Bstar N i n :=
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hf') (flag_bounds _ _ _).1)
    apply le_trans _ hs
    exact mul_le_mul (div_le_div_of_nonneg_left hu hf hr)
      (mul_le_of_le_one_right hp.le (flag_bounds N l m).2)
      (sift_nonneg _ _ _) (div_nonneg hu hf.le)

def exceptionalCost (N i : ℕ) := ((squareExceptions N i).card:ℝ) * power N 0.04

theorem exceptional_small {i : ℕ} (hi : i < 104) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, exceptionalCost N i ≤ ε*N := by
  have h1 : 0 < meshT i - 0.04 := by linarith only [(t_range hi).1]
  filter_upwards [exceptional_size hi,const_power (2/ε) h1,eventually_gt_atTop 0]
    with N hx hc hn
  have hu := mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp hc)
    (show 0 ≤ (squareExceptions N i).card * power N 0.04 from
      mul_nonneg (Nat.cast_nonneg _) (power_nonneg _ _))
  rw [← mul_assoc,mul_assoc (↑(squareExceptions N i).card:ℝ) (power N 0.04)
    (power N (meshT i-0.04)),power_mul hn,add_sub_cancel] at hu
  unfold exceptionalCost
  linarith only [hu,mul_le_mul_of_nonneg_right hx he.le]

end K3
end

/-! Only the variable carrying the score needs to be squarefree.
The change of variables n ↦ n+h is injective on the summation set. -/
noncomputable section
open Filter Finset
open scoped Classical
namespace K3

def squarePart (f : ℕ → ℝ) (n : ℕ) : ℝ := if Squarefree n then f n else 0

def ScoreCeiling (N i : ℕ) := ∀ n : ℕ, 0 < n → n ≤ N →
    squared N i n ≤ power N 0.04 ∧
    ∀ l m : ℕ, firstSift N i n * sifted N l m ≤ power N 0.04

theorem exception_sum {N i : ℕ} {s : Finset ℕ} {f g : ℕ → ℝ}
    (u : ℕ → ℕ) (hu : Function.Injective u)
    (hr : ∀ n ∈ s, u n ∈ Icc 1 N)
    (hf : ∀ n, ¬rough N (meshT i) (u n) → f n=0)
    (hg : ∀ n, g n = if Squarefree (u n) then f n else 0)
    (hb : ∀ n ∈ s, f n ≤ power N 0.04) :
    ∑ n ∈ s, f n ≤ (∑ n ∈ s, g n) + exceptionalCost N i := by
  let t := s.filter (fun n => u n ∈ squareExceptions N i)
  have he : t.image u ⊆ squareExceptions N i := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp hn).2
  have hc := card_le_card he
  rw [card_image_of_injective _ hu] at hc
  have h (n : ℕ) (hn : n ∈ s) :
      f n ≤ g n + if u n ∈ squareExceptions N i then power N 0.04 else 0 := by
    rw [hg n]
    by_cases hs : Squarefree (u n)
    · rw [ite_eq_left hs]
      exact le_add_of_nonneg_right (by split;exact power_nonneg _ _;exact le_rfl)
    by_cases hx : rough N (meshT i) (u n)
    · rw [ite_eq_right hs,ite_eq_left (show u n ∈ squareExceptions N i from
        mem_filter.mpr ⟨hr n hn,hx,hs⟩),zero_add]
      exact hb n hn
    · rw [ite_eq_right hs,hf _ hx,zero_add]
      split
      · exact power_nonneg _ _
      · exact le_rfl
  have ht := sum_le_sum h
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at ht
  exact ht.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hc) (power_nonneg _ _)) _)

theorem exception_mass {N i : ℕ} (h : ScoreCeiling N i) (Q a : ℕ) :
    classSum 0 N Q a (squared N i) ≤
      classSum 0 N Q a (squarePart (squared N i)) + exceptionalCost N i := by
  apply exception_sum id Function.injective_id
  · exact fun n hn => mem_Ioc.mp (mem_filter.mp hn).1 |> mem_Icc.mpr
  · intro n hn
    simp [squared,flag,show ¬rough N (meshT i) n from hn]
  · exact fun _ => rfl
  · intro n hn
    have hu := mem_Ioc.mp (mem_filter.mp hn).1
    exact (h n hu.1 hu.2).1

theorem exception_first {N i : ℕ} (hc : ScoreCeiling N i) (Q a h l : ℕ) :
    shiftProduct N Q a h (firstSift N i) (sifted N l) ≤
    shiftProduct N Q a h (squarePart (firstSift N i)) (sifted N l) + exceptionalCost N i := by
  unfold shiftProduct classSum
  apply exception_sum id Function.injective_id
  · intro n hn
    have hu := mem_Ioc.mp (mem_filter.mp hn).1
    exact mem_Icc.mpr ⟨hu.1,hu.2.trans (Nat.sub_le _ _)⟩
  · intro n hn
    simp [firstSift,squared,flag,show ¬rough N (meshT i) n from hn]
  · intro n
    simp only [id_eq,squarePart,ite_mul,zero_mul]
  · intro n hn
    have hu := mem_Ioc.mp (mem_filter.mp hn).1
    exact (hc n hu.1 (hu.2.trans (Nat.sub_le _ _))).2 _ _

theorem exception_second {N i : ℕ} (hc : ScoreCeiling N i) (Q a h l : ℕ) :
    shiftProduct N Q a h (sifted N l) (firstSift N i) ≤
    shiftProduct N Q a h (sifted N l) (squarePart (firstSift N i)) + exceptionalCost N i := by
  unfold shiftProduct classSum
  apply exception_sum (fun n => n+h) (fun _ _ he => Nat.add_right_cancel he)
  · intro n hn
    have hu := mem_Ioc.mp (mem_filter.mp hn).1
    exact mem_Icc.mpr (by omega)
  · intro n hn
    simp [firstSift,squared,flag,hn]
  · intro n
    simp only [squarePart,mul_ite,mul_zero]
  · intro n hn
    have hu := mem_Ioc.mp (mem_filter.mp hn).1
    rw [mul_comm]
    exact (hc (n+h) (by omega) (by omega)).2 _ _

end K3
end

/-! Absorbing the discarded nonsquarefree terms in the relative error
with the same fixed modulus Q as in the manuscript. -/
noncomputable section
open Filter Finset
namespace K3

def SquarefreeMass (Q i : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven fun N => ∀ a : ℕ, a.Coprime Q →
    (Q.totient:ℝ)*classSum 0 N Q a (squarePart (squared N i)) ≤ (scoreD i+ε)*N

def SquarefreeSieve (Q i : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven fun N =>
    ∀ l, l=i ∨ l=31 →
      FixedPairUpper N Q (squarePart (firstSift N i)) (sifted N l) (sieveUpper l * scoreG i + ε) ∧
      FixedPairUpper N Q (sifted N l) (squarePart (firstSift N i)) (sieveUpper l * scoreG i + ε)

theorem mass_restore {Q i : ℕ} (hp : 0 < Q) (hi : i < 104) (h : SquarefreeMass Q i) :
    MassUpper Q i := by
  intro ε he
  have hQ : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hp
  have h0 := h (ε/2) (half_pos he)
  unfold EventuallyEven at *
  filter_upwards [h0,score_weight hi,
    exceptional_small hi (show 0 < ε/2/Q.totient by positivity)] with N hv ht hu hev
  intro a ha
  have hs := mul_le_mul_of_nonneg_left (exception_mass ht Q a) hQ.le
  have hh := mul_le_mul_of_nonneg_left hu hQ.le
  rw [← mul_assoc,mul_div_cancel₀ _ hQ.ne'] at hh
  linarith only [hh,hs,hv hev a ha]

theorem relative_small {i b : ℕ} (hb : 2 ≤ b) (hi : i < 104) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h →
      exceptionalCost N i ≤ ε/2*pairScale N (2*primorialOdd b) h := by
  let Q := 2*primorialOdd b
  have hp : 0 < Q := Nat.mul_pos (by decide) (primorialOdd_pos _)
  filter_upwards [exceptional_small hi (show 0 < ε/(4*Q) by positivity)] with N hn
  intro h hh
  have hl := mul_le_mul_of_nonneg_left (pairScale_lower hb hh N) (half_pos he).le
  exact hn.trans ((le_of_eq (by change ε/(4*Q)*N=ε/2*(N/(2*Q));ring)).trans hl)

theorem sieve_restore {b i : ℕ} (hb : 2 ≤ b) (hi : i < 104)
    (h : SquarefreeSieve (2*primorialOdd b) i) :
    SieveUpper (2*primorialOdd b) i := by
  let Q := 2*primorialOdd b
  intro ε he
  have h0 := h (ε/2) (half_pos he)
  unfold EventuallyEven at *
  filter_upwards [h0,score_weight hi,relative_small hb hi he] with N hv ht hu hev
  intro l hl
  obtain ⟨hf,hg⟩ := hv hev l hl
  constructor
  · intro a r hr
    apply (exception_first ht Q a r l).trans
    exact (add_le_add (hf a r hr) (hu r hr.pos)).trans_eq (by ring)
  · intro a r hr
    apply (exception_second ht Q a r l).trans
    exact (add_le_add (hg a r hr) (hu r hr.pos)).trans_eq (by ring)

theorem mass_squarefree {q i : ℕ} [NeZero q] (ho : Odd q) (hi : i < 104)
    (h : SquarefreeMass (2*q) i) : RoughMass q i :=
  rough_mass_of_upper ho hi (mass_restore (Nat.mul_pos (by decide) (NeZero.pos q)) hi h)

theorem upper_squarefree {b i : ℕ} (hb : 2 ≤ b) (hi : i < 104)
    (h : SquarefreeSieve (2*primorialOdd b) i) : RoughUpper (primorialOdd b) i :=
  rough_sieve_of_upper (primorialOdd_odd b) hi (sieve_restore hb hi h)

end K3
end

/-! The exact equality of the score on an integer with (7.8), on
squarefree arguments. The empty subset has logarithmic sum zero. -/
noncomputable section
open ArithmeticFunction Finset
open scoped Classical
namespace K3

def sectionScore {ι : Type*} (i : ℕ) (s : Finset ι) (x : ι → ℝ) :=
  (if s.card=1 then (1:ℝ) else 0) -
    ∑ t ∈ s.powerset, (-1:ℝ)^t.card*cStar i (∑ j ∈ t, x j)

def factorLog (N p : ℕ) := logn p / logn N

theorem factors_count {n : ℕ} (hn : Squarefree n) :
    cardFactors n = n.primeFactors.card := by
  rw [cardFactors_apply,← Nat.toFinset_factors,List.toFinset_card_of_nodup hn.nodup_primeFactorsList]

theorem mu_by_factors {n : ℕ} (hn : Squarefree n) :
    mu n = (-1:ℝ)^n.primeFactors.card := by
  rw [mu,moebius_apply_of_squarefree hn,factors_count hn]
  push_cast;rfl

theorem total_factorLog (N : ℕ) {n : ℕ} (hn : Squarefree n) :
    ∑ p ∈ n.primeFactors, factorLog N p = factorLog N n := by
  have he : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hn]
  unfold factorLog logn
  rw [← sum_div,he,Real.log_prod (fun _ h =>
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero)]

theorem score_factors {n : ℕ} (hn : Squarefree n) (N i : ℕ) :
    score N i n = sectionScore i n.primeFactors (factorLog N) := by
  have he : n.Prime ↔ n.primeFactors.card=1 :=
    cardFactors_eq_one_iff_prime.symm.trans (by rw [factors_count hn])
  rw [score,sectionScore,divisorSum,if_congr he rfl rfl]
  congr 1
  refine sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_
  · exact fun _ hd => mem_powerset.mpr
      (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn.ne_zero)
  · intro d hd e he hde
    rw [← Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)),
      ← Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors he)),hde]
  · intro s hs
    have ht := mem_powerset.mp hs
    have hd : (∏ p ∈ s, p) ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ _ ht).trans n.prod_primeFactors_dvd
    exact ⟨∏ p ∈ s, p,Nat.mem_divisors.mpr ⟨hd,hn.ne_zero⟩,Nat.primeFactors_prod
      (fun p hp => Nat.prime_of_mem_primeFactors (ht hp))⟩
  · intro d hd
    have hs := hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
    rw [mu_by_factors hs,total_factorLog N hs]
    rfl

theorem section_image {ι κ : Type*} [DecidableEq κ] (s : Finset ι)
    (f : ι → κ) (hf : Function.Injective f) (x : κ → ℝ) (i : ℕ) :
    sectionScore i (s.image f) x = sectionScore i s (fun j => x (f j)) := by
  rw [sectionScore,sectionScore,card_image_of_injective _ hf]
  congr 1
  symm
  refine sum_bij (fun t _ => t.image f) ?_ ?_ ?_ ?_
  · exact fun t ht => mem_powerset.mpr (image_mono f (mem_powerset.mp ht))
  · intro u _ v _ h
    apply Finset.ext
    intro j
    have he (a : Finset ι) : f j ∈ a.image f ↔ j ∈ a := by
      constructor
      · intro ht
        obtain ⟨l,hl,hl'⟩ := mem_image.mp ht
        exact hf hl' ▸ hl
      · exact fun h' => mem_image_of_mem _ h'
    rw [← he u,h,he v]
  · intro t ht
    let u := s.filter (fun j => f j ∈ t)
    refine ⟨u,mem_powerset.mpr (filter_subset _ _),?_⟩
    apply Finset.ext
    intro y
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
    · intro hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_powerset.mp ht hy)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hy⟩,rfl⟩
  · intro t _
    rw [card_image_of_injective _ hf,sum_image hf.injOn]

end K3
end

/-! Ordered products, including repetitions, as used before the
linear sieve in Lemma 7. Each coordinate is a prime in [N^t,N].
The normalization 1/k! is applied within each fibre of the product. -/
noncomputable section
open Finset
open scoped Classical
namespace K3

def listLengths (i : ℕ) :=
  (Icc 1 13).filter (fun k : ℕ => (k:ℝ)*meshT i ≤ 1)

def primePool (N i : ℕ) : Finset ℕ :=
  N.primesLE.filter (fun p : ℕ => power N (meshT i) ≤ (p:ℝ))

def orderedPrimes (N i k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => primePool N i)).filter
    (fun p : Fin k → ℕ => inWindow N (∏ j, p j))

def tupleAt (N i k n : ℕ) : Finset (Fin k → ℕ) :=
  (orderedPrimes N i k).filter fun p : Fin k → ℕ => (∏ j, p j) = n

def tupleB (N i : ℕ) {k : ℕ} (p : Fin k → ℕ) :=
  mixing i + (1-mixing i) *
    if ∀ j, power N meshY ≤ (p j:ℝ) then (1:ℝ) else 0

def tupleValue (N i : ℕ) (divide : Bool) {k : ℕ} (p : Fin k → ℕ) :=
  logn N * sectionScore i univ (fun j => factorLog N (p j))^2 /
    (if divide then tupleB N i p else 1)

def tupleSum (N i : ℕ) (divide : Bool) (n : ℕ) :=
  ∑ k ∈ listLengths i, (∑ p ∈ tupleAt N i k n, tupleValue N i divide p)/(k.factorial:ℝ)

theorem tupleB_pos {i : ℕ} (hi : i < 104) (N : ℕ) {k : ℕ} (p : Fin k → ℕ) :
    0 < tupleB N i p := by
  obtain ⟨h1,h2⟩ := mix_range hi
  unfold tupleB
  split <;> linarith only [h1,h2]

theorem tupleValue_nonneg {i N : ℕ} (hi : i < 104) (hn : 0 < logn N)
    (divide : Bool) {k : ℕ} (p : Fin k → ℕ) : 0 ≤ tupleValue N i divide p := by
  rw [tupleValue]
  have hv := tupleB_pos hi N p
  split <;> positivity

theorem tupleSum_nonneg {i N : ℕ} (hi : i < 104) (hn : 0 < logn N)
    (divide : Bool) (n : ℕ) : 0 ≤ tupleSum N i divide n := by
  unfold tupleSum
  refine sum_nonneg fun k _ => div_nonneg (sum_nonneg fun p _ => ?_) (Nat.cast_nonneg _)
  exact tupleValue_nonneg hi hn divide p

theorem factor_count_bound {N i n : ℕ} (hi : i < 104) (hN : 0 < N) (hl : 0 < logn N)
    (hn : 1 < n) (hr : rough N (meshT i) n) (hs : Squarefree n) :
    n.primeFactors.card ∈ listLengths i := by
  have h1 : 0 < n.primeFactors.card := by
    rw [← factors_count hs,ArithmeticFunction.cardFactors_pos_iff_one_lt];exact hn
  have hv (p : ℕ) (hp : p ∈ n.primeFactors) : meshT i ≤ factorLog N p := by
    have h := hr.2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    have he := Real.log_le_log (power_pos hN _) h
    rw [power,Real.log_rpow (by positivity)] at he
    rw [factorLog,le_div_iff₀ hl]
    exact he
  have hh := sum_le_sum hv
  rw [sum_const,nsmul_eq_mul,total_factorLog N hs,factorLog] at hh
  have h2 : (n.primeFactors.card:ℝ)*meshT i ≤ 1 := hh.trans
    ((div_le_one hl).mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr hr.1.1)))
  have h3 : (n.primeFactors.card:ℝ) < 14 := by
    nlinarith only [h2,(t_range hi).1,Nat.cast_nonneg (α:=ℝ) n.primeFactors.card]
  have ht : n.primeFactors.card < 14 := by exact_mod_cast h3
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,by omega⟩,h2⟩

def enumerate {k n : ℕ} (e : Fin k ≃ n.primeFactors) : Fin k → ℕ :=
  fun j => (e j).val

theorem enumerate_injective {k n : ℕ} (e : Fin k ≃ n.primeFactors) :
    Function.Injective (enumerate e) :=
  fun _ _ h => e.injective (Subtype.ext h)

theorem enumerate_distinct {k n : ℕ} :
    Function.Injective (fun e : Fin k ≃ n.primeFactors => enumerate e) := by
  intro a b h
  exact Equiv.ext fun j => Subtype.ext (congrFun h j)

theorem enumerate_image {k n : ℕ} (e : Fin k ≃ n.primeFactors) :
    univ.image (enumerate e) = n.primeFactors := by
  ext p
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (e j).prop
  · intro hp
    obtain ⟨j,hj⟩ := e.surjective ⟨p,hp⟩
    exact mem_image.mpr ⟨j,mem_univ _,by unfold enumerate;rw [hj]⟩

theorem enumerate_mem {N n i k : ℕ} (hr : rough N (meshT i) n) (hs : Squarefree n)
    (e : Fin k ≃ n.primeFactors) : enumerate e ∈ tupleAt N i k n := by
  have he : ∏ j, enumerate e j = n := by
    refine Eq.trans ?_ (Nat.prod_primeFactors_of_squarefree hs)
    exact ((prod_image (f:=fun p : ℕ => p) (enumerate_injective e).injOn).symm.trans
      (congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) (enumerate_image e)))
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,by rw [he];exact hr.1⟩,he⟩
  intro j
  have hp : enumerate e j ∈ n.primeFactors := (e j).prop
  obtain ⟨hp',hd,hn⟩ := Nat.mem_primeFactors.mp hp
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans hr.1.1,hp'⟩,hr.2 _ hp' hd⟩

end K3
end

/-! Counting ordered products before sieving. On a squarefree input
we inject all k! orderings into the product sum. Other tuples have
nonnegative weights and can be retained, also in progressions. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace K3

def scoreWeight (N i : ℕ) (divide : Bool) (n : ℕ) :=
  if divide then firstSift N i n else squared N i n

theorem enumerate_B {N k n : ℕ} (hn : n ≠ 0) (hw : inWindow N n)
    (e : Fin k ≃ n.primeFactors) (i : ℕ) :
    tupleB N i (enumerate e) = Bstar N i n := by
  have ht : (∀ j, power N meshY ≤ (enumerate e j:ℝ)) ↔ rough N (meshT 31) n := by
    constructor
    · intro h
      refine ⟨hw,fun p hp hd => ?_⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp
        ((enumerate_image e).symm ▸ Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩ :
          p ∈ univ.image (enumerate e))
      exact h j
    · intro h j
      have hp := Nat.mem_primeFactors.mp (e j).prop
      exact h.2 _ hp.1 hp.2.1
  rw [tupleB,Bstar,flag,if_congr ht rfl rfl]

theorem enumerate_weight {N i n k : ℕ} (hs : Squarefree n) (hr : rough N (meshT i) n)
    (e : Fin k ≃ n.primeFactors) (divide : Bool) :
    tupleValue N i divide (enumerate e) = scoreWeight N i divide n := by
  have he := section_image univ (enumerate e) (enumerate_injective e) (factorLog N) i
  rw [enumerate_image,← score_factors hs] at he
  rw [tupleValue,← he,enumerate_B hs.ne_zero hr.1]
  cases divide <;> simp [scoreWeight,firstSift,squared,flag,hr]

theorem tuple_preimage {N i n k : ℕ} (hi : i < 104) (hl : 0 < logn N) (hs : Squarefree n)
    (hr : rough N (meshT i) n) (hk : n.primeFactors.card=k) (divide : Bool) :
    (k.factorial:ℝ)*scoreWeight N i divide n ≤
      ∑ p ∈ tupleAt N i k n, tupleValue N i divide p := by
  let s := (univ : Finset (Fin k ≃ n.primeFactors)).image (fun e => enumerate e)
  have hsub : s ⊆ tupleAt N i k n := by
    intro p hp
    obtain ⟨e,_,rfl⟩ := mem_image.mp hp
    exact enumerate_mem hr hs e
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun p => tupleValue N i divide p)
    hsub (fun p _ _ => tupleValue_nonneg hi hl _ p))
  let e₀ : Fin k ≃ n.primeFactors := (Finset.equivFinOfCardEq hk).symm
  unfold s
  rw [sum_image enumerate_distinct.injOn]
  simp only [enumerate_weight hs hr,sum_const,card_univ,Fintype.card_equiv e₀,Fintype.card_fin,
    nsmul_eq_mul,le_refl]

theorem single_length {N i n k : ℕ} (hi : i < 104) (hl : 0 < logn N)
    (hk : k ∈ listLengths i) (divide : Bool) :
    (∑ p ∈ tupleAt N i k n, tupleValue N i divide p)/(k.factorial:ℝ) ≤
      tupleSum N i divide n := by
  unfold tupleSum
  refine single_le_sum (f:=fun m => (∑ p ∈ tupleAt N i m n, tupleValue N i divide p)/(m.factorial:ℝ))
    (fun m _ => div_nonneg (sum_nonneg (fun p _ => ?_)) (Nat.cast_nonneg _)) hk
  exact tupleValue_nonneg hi hl divide p

theorem tuple_dominates {i : ℕ} (hi : i < 104) :
    ∀ᶠ N : ℕ in atTop, ∀ (divide : Bool) (n : ℕ),
      squarePart (scoreWeight N i divide) n ≤ tupleSum N i divide n := by
  filter_upwards [logn_pos,large_prime_cut,eventually_gt_atTop 0] with N hl hc hN
  intro divide n
  have hp := tupleSum_nonneg hi hl divide n
  rw [squarePart]
  split
  case isFalse => exact hp
  case isTrue hs =>
    by_cases hr : rough N (meshT i) n
    case neg =>
      have hz : scoreWeight N i divide n = 0 := by
        cases divide <;> simp [scoreWeight,squared,firstSift,flag,hr]
      rwa [hz]
    have hn : 1 < n := by
      have ht : (2:ℝ) < n := hc.trans hr.1.2
      exact (show 1 < 2 by decide).trans (by exact_mod_cast ht)
    have hk := factor_count_bound hi hN hl hn hr hs
    apply le_trans _ (single_length hi hl hk divide)
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact tuple_preimage hi hl hs hr rfl divide

end K3
end

/-! Monotonicity before applying the sieve to ordered products.
The exceptional cost has already been estimated independently of
the modulus. Both orientations are retained because only one factor
in the product carries the score. -/
noncomputable section
open Finset Filter
namespace K3

def TupleMass (Q i : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven fun N => ∀ a : ℕ, a.Coprime Q →
    (Q.totient:ℝ)*classSum 0 N Q a (tupleSum N i false) ≤ (scoreD i+ε)*N

def TupleSieve (Q i : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven fun N =>
    ∀ l, l=i ∨ l=31 →
      FixedPairUpper N Q (tupleSum N i true) (sifted N l) (sieveUpper l * scoreG i + ε) ∧
      FixedPairUpper N Q (sifted N l) (tupleSum N i true) (sieveUpper l * scoreG i + ε)

theorem mass_from_tuples {Q i : ℕ} (hi : i < 104) (h : TupleMass Q i) :
    SquarefreeMass Q i := by
  intro ε he
  have hv := h ε he
  unfold EventuallyEven at *
  filter_upwards [hv,tuple_dominates hi] with N hn ht hev
  intro a ha
  apply le_trans _ (hn hev a ha)
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => ht false n) (Nat.cast_nonneg _)

theorem sieve_from_tuples {Q i : ℕ} (hi : i < 104) (h : TupleSieve Q i) :
    SquarefreeSieve Q i := by
  intro ε he
  have hv := h ε he
  unfold EventuallyEven at *
  filter_upwards [hv,tuple_dominates hi] with N hn ht hev
  intro l hl
  have hu (n) : squarePart (firstSift N i) n ≤ tupleSum N i true n := ht true n
  constructor
  · intro a r hr
    apply le_trans _ ((hn hev l hl).1 a r hr)
    unfold shiftProduct classSum
    exact sum_le_sum (fun n _ => mul_le_mul_of_nonneg_right (hu n) (sift_nonneg _ _ _))
  · intro a r hr
    apply le_trans _ ((hn hev l hl).2 a r hr)
    unfold shiftProduct classSum
    exact sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left (hu (n+r)) (sift_nonneg _ _ _))

theorem rough_mass_from_tuples {q i : ℕ} [NeZero q] (ho : Odd q) (hi : i < 104)
    (h : TupleMass (2*q) i) : RoughMass q i :=
  mass_squarefree ho hi (mass_from_tuples hi h)

theorem rough_upper_from_tuples {b i : ℕ} (hb : 2 ≤ b) (hi : i < 104)
    (h : TupleSieve (2*primorialOdd b) i) : RoughUpper (primorialOdd b) i :=
  upper_squarefree hb hi (sieve_from_tuples hi h)

end K3
end
