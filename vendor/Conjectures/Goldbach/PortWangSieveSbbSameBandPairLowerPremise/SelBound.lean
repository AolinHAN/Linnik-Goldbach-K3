import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.GeoBound
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Selberg
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SelSlow

/- SelDefs -/
section

/-! A geometric estimate with arbitrary dependence between frequencies.
The envelope belongs to the first frequency. -/

open Finset Filter
open scoped ContDiff
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section
namespace BB.Spectrum

def DoubleAt (H : ℕ) (δ : ℝ) : Prop :=
  ∀ (r s L : ℕ), Odd r → Odd s → r.Coprime s →
    0 < L → L ≤ H → ((r*s : ℕ) : ℝ) ≤ (H:ℝ)^(1/2:ℝ) →
    L.Coprime (r*s) → ∀ ε : ℤ, |ε| = 1 → ∀ D M N : ℝ,
    (H:ℝ)^(-(10:ℝ)) ≤ D → D ≤ (H:ℝ)^(δ/20:ℝ) →
    M ≤ (H:ℝ)^10 → N ≤ (H:ℝ)^10 →
    ∀ S T : Finset ℕ, freqBox S M → freqBox T N →
    ∀ (φ : ℝ → ℂ) (R : ℝ), ContDiff ℝ ∞ φ →
    Function.support φ ⊆ Set.Icc (-8:ℝ) 8 → 0 ≤ R →
    (∀ u ∈ Set.Icc (-8:ℝ) 8, ∀ n : ℕ, n ≤ 4 → ‖iteratedDeriv n φ u‖ ≤ R) →
    ∀ (a : ℕ → ℕ → ℂ) (b : ℕ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ m ∈ S, ∀ n ∈ T, ‖a m n‖ ≤ ‖b m‖) → (∀ m ∈ S, ‖b m‖ ≤ B) →
      ‖∑ m ∈ S, ∑ n ∈ T, a m n * geom r s ε (logTest D φ) m (L*n)‖ ≤
        R * max 1 D⁻¹ * (H:ℝ)^(1/4+δ:ℝ) * Real.sqrt (M*N/((r*s:ℕ):ℝ)) *
          (B + Real.sqrt (N/((r*s:ℕ):ℝ)) * Real.sqrt (coeffSq S b))

end BB.Spectrum
end

end

/- SelEnergy -/
section

/-! Energy for an envelope on the first frequency.

The packet argument and the scalar square-root estimates adapt
Goldbach-Proofs, WeakChenLi2026S1SieveLower.Boxes.Selberg
(af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0).
The exact level identity accounts for both occurrences of the second
frequency's stride after the energy has been transposed. -/

open Finset WeakChenS1.Geo
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

noncomputable section
namespace BB.Spectrum.Sel

theorem packet_energy_left {d u : ℕ} {E : Pairs} {S T : Finset ℕ}
    (he : E ⊆ many d S ×ˢ many u T) (a : ℕ × ℕ → ℂ) (b : ℕ → ℂ)
    (ha : ∀ p ∈ E, ‖a p‖ ≤ ‖b p.1‖) :
    (∑ p ∈ E, ‖a p‖^2) ≤ ((many u T).card:ℝ) * coeffSq (many d S) b := by
  calc
    _ ≤ ∑ p ∈ E, ‖b p.1‖^2 := sum_le_sum fun p hp =>
      pow_le_pow_left₀ (norm_nonneg _) (ha p hp) _
    _ ≤ ∑ p ∈ many d S ×ˢ many u T, ‖b p.1‖^2 :=
      sum_le_sum_of_subset_of_nonneg he fun _ _ _ => sq_nonneg _
    _ = _ := by simp only [sum_product,sum_const,nsmul_eq_mul,coeffSq,←mul_sum]

theorem packet_left {r L d j H : ℕ} {E : Pairs} {S T : Finset ℕ} {U V B Q : ℝ}
    (hs : freqBox S U) (ht : freqBox T V) (hu : U≤H) (hv : V≤H)
    (hd : 0 < d) (he : E ⊆ packetSet r L d j S T) (a : ℕ × ℕ → ℂ) (b : ℕ → ℂ)
    (ha : ∀ p ∈ E, ‖a p‖ ≤ ‖b p.1‖) (hb : ∀ k ∈ S, ‖b k‖ ≤ B)
    (h0 : 0≤Q) (hQ : ∀ t : ℕ, t≤4*H^2 → (t.divisors.card:ℝ) ≤ Q) :
    let Z := coeffSq (E.image (value L d j)) (folded (value L d j) E a)
    Z ≤ Q * ((2*U/d) * (2*V/stride L d*B^2)) ∧
    Z ≤ Q * ((2*V/stride L d) * coeffSq S b) := by
  have hmem := fun p (hp : p ∈ E) => packet_mem (he hp)
  have hdata : ∀ p ∈ E, factor L d j * value L d j p = p.1*p.2 ∧
      0 < p.1 ∧ 0 < p.2 ∧ p.1≤2*H ∧ p.2≤2*H := by
    intro p hp
    obtain ⟨hm,hk,hg⟩ := hmem p hp
    exact ⟨value_spec hg,freq_int_pos hs hm,freq_int_pos ht hk,
      freq_le hs hu hm,freq_le ht hv hk⟩
  have hp := folded_energy a (folded_card hdata hQ)
  have hle := hp.trans (mul_le_mul_of_nonneg_left
    (packet_energy_left (he.trans (packet_sub _ _ _ _ _ _)) a b ha) h0)
  have hm := many_le hs hd
  have hn := many_le ht (stride_pos L hd)
  have hV := freq_pos ht
  have hs' : coeffSq (many d S) b ≤ 2*U/d*B^2 := by
    calc
      _ ≤ ∑ _ ∈ many d S, B^2 := sum_le_sum fun k hk =>
        pow_le_pow_left₀ (norm_nonneg _) (hb k (mem_filter.mp hk).1) _
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  have ht' : coeffSq (many d S) b ≤ coeffSq S b :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  rw [show (2*U/d) * (2*V/stride L d*B^2) = (2*V/stride L d)*(2*U/d*B^2) by ring]
  exact ⟨hle.trans (mul_le_mul_of_nonneg_left (mul_le_mul hn hs'
      (coeffSq_nonneg _ _) (by positivity)) h0),
    hle.trans (mul_le_mul_of_nonneg_left (mul_le_mul hn ht'
      (coeffSq_nonneg _ _) (by positivity)) h0)⟩


theorem level_exact {r s L d j : ℕ} (h : L.Coprime (r*s)) (hj : j ∣ L) :
    d * (r*s) = (L*s).gcd d * stride L d * (r*moduli s d j) := by
  have hc := (Nat.coprime_mul_iff_right.mp h).2
  have hjc : (cut s d).Coprime j :=
    (hc.symm.coprime_dvd_left (divides_cut s d)).coprime_dvd_right hj
  have he : moduli s d j = cut s d := by
    unfold moduli
    rw [show cut (cut s d) j = cut s d / ((cut s d).gcd j) from rfl, hjc.gcd_eq_one,
      Nat.div_one]
  rw [he, Nat.gcd_comm (L*s) d, Nat.Coprime.gcd_mul d hc, Nat.gcd_comm d L,
    Nat.gcd_comm d s]
  calc
    _ = (L.gcd d * stride L d) * (r * (s.gcd d * cut s d)) := by
      unfold stride cut
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right L d), Nat.mul_div_cancel' (Nat.gcd_dvd_left s d)]
    _ = _ := by ring

theorem scale_left {P R d u g U V B Q F Z J : ℝ}
    (hP : 0 < P) (hR : 1 ≤ R) (hd : 0 < d) (hu : 1 ≤ u) (hg : 1 ≤ g)
    (hU : 0 < U) (hV : 0 < V) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hF : 0 ≤ F) (hZ : 0 ≤ Z) (hJ : 0 ≤ J)
    (hd1 : 1 ≤ d) (hpr : d * P = g * u * R)
    (hb : J ≤ 1+2*(U*V)/(d*u))
    (h1 : Z ≤ Q * (2*U/d * (2*V/u * B^2))) (h2 : Z ≤ Q * (2*V/u * F)) :
    Real.sqrt (1+J/R) * Real.sqrt Z / Real.sqrt R ≤
      4 * Real.sqrt Q * (g/d) * Real.sqrt (U*V) / P *
        (Real.sqrt P * B + Real.sqrt V * Real.sqrt F) := by
  have hr : 0 < R := by linarith
  have hu' : 0 < u := by linarith
  have hp' : d*P ≤ g^2*u*R := by
    rw [hpr]
    gcongr
    nlinarith
  have h₁ : 2*Z/R ≤ 8*Q*(g/d)^2*(U*V)/P*B^2 := by
    calc
      _ ≤ 2*(Q * (2*U/d * (2*V/u * B^2)))/R := by gcongr
      _ = (8*Q*U*V*B^2/(d^2*u*R*P))*(d*P) := by field_simp; ring
      _ ≤ (8*Q*U*V*B^2/(d^2*u*R*P))*(g^2*u*R) :=
        mul_le_mul_of_nonneg_left hp' (by positivity)
      _ = _ := by field_simp
  have h₂ : 2*(U*V)/(d*u)/R*Z/R ≤ 4*Q*(g/d)^2*(U*V)/P^2*(V*F) := by
    have hx : d*P^2 ≤ g^2*u^2*R^2 := by
      rw [←mul_pow, ←mul_pow, ←hpr, mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    calc
      _ ≤ 2*(U*V)/(d*u)/R*(Q*(2*V/u*F))/R := by gcongr
      _ = (4*Q*(U*V)*(V*F)/(d^2*u^2*R^2*P^2))*(d*P^2) := by field_simp; ring
      _ ≤ (4*Q*(U*V)*(V*F)/(d^2*u^2*R^2*P^2))*(g^2*u^2*R^2) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := by field_simp
  have hb' : 1+J/R ≤ 2+2*(U*V)/(d*u)/R := by
    have hl := div_le_div_of_nonneg_right hb hr.le
    rw [add_div] at hl
    linarith [div_le_one_of_le₀ hR hr.le]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow,mul_pow,Real.sq_sqrt (show 0 ≤ 1+J/R by positivity),Real.sq_sqrt hZ,Real.sq_sqrt hr.le]
  let T := 4 * Real.sqrt Q * (g/d) * Real.sqrt (U*V) / P
  have hT : T^2 = 16 * Q * (g/d)^2 * (U*V) / P^2 := by
    unfold T
    rw [div_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hQ,Real.sq_sqrt (show 0 ≤ U*V by positivity)]
    ring
  have hm : P*B^2 + V*F ≤ (Real.sqrt P * B + Real.sqrt V * Real.sqrt F)^2 := by
    rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt hP.le,Real.sq_sqrt hV.le,Real.sq_sqrt hF]
    linarith [show 0 ≤ 2*(Real.sqrt P * B)*(Real.sqrt V * Real.sqrt F) by positivity]
  calc
    _ ≤ (2+2*(U*V)/(d*u)/R)*Z/R := by gcongr
    _ ≤ 8*Q*(g/d)^2*(U*V)/P*B^2 + 4*Q*(g/d)^2*(U*V)/P^2*(V*F) := by
      rw [add_mul,add_div]
      exact add_le_add h₁ h₂
    _ ≤ 16*Q*(g/d)^2*(U*V)/P*B^2 + 16*Q*(g/d)^2*(U*V)/P^2*(V*F) := by
      gcongr <;> norm_num
    _ = T^2 * (P*B^2 + V*F) := by rw [hT]; field_simp
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hm (sq_nonneg T)

end BB.Spectrum.Sel
end

end

/- SelTransfer -/
section

/-! Selberg transfer to the full two-frequency sum.

The dyadic partition and interchange of finite sums adapt the public
Goldbach-Proofs, WeakChenLi2026S1SieveLower.Boxes.Estimate
(af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0).
Here the input is uniform for divisors of both parameters, for a fixed
test. The array on the product need not factor through either index. -/

open Finset WeakChenS1.Geo
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

noncomputable section
namespace BB.Spectrum.Sel

structure Data (X r s L : ℕ) (ε : ℤ) (Φ : ℝ → ℂ) (U V C Q : ℝ) : Prop where
  rp : 0 < r
  sp : 0 < s
  lp : 0 < L
  cop : L.Coprime (r*s)
  unit : |ε|=1
  cutoff : ∃ δ : ℝ, 0 < δ ∧ ∀ x < δ, Φ x = 0
  uh : U ≤ X
  vh : V ≤ X
  c0 : 0 ≤ C
  q0 : 0 ≤ Q
  tau : ∀ t : ℕ, t ≤ 4*X^2 → (t.divisors.card:ℝ) ≤ Q
  bound : ∀ s' L' : ℕ, s' ∣ s → L' ∣ L → ∀ (J : ℝ) (Y : Finset ℕ), freqBox Y J →
    ∀ b : ℕ → ℂ, ‖∑ n ∈ Y, b n * geom r s' ε Φ L' n‖ ≤
      C / Real.sqrt ((r*s':ℕ):ℝ) * Real.sqrt (1 + J/((r*s':ℕ):ℝ)) * Real.sqrt (coeffSq Y b)

def size (U V P B F : ℝ) : ℝ :=
  Real.sqrt (U*V/P) * (B + Real.sqrt (V/P)*Real.sqrt F)

theorem size_eq {U V P : ℝ} (B F : ℝ) (hu : 0 < U) (hv : 0 < V) (hp : 0 < P) :
    size U V P B F = Real.sqrt (U*V) / P *
      (Real.sqrt P * B + Real.sqrt V * Real.sqrt F) := by
  rw [size, Real.sqrt_div (by positivity), Real.sqrt_div hv.le]
  have hs : 0 < Real.sqrt P := by positivity
  calc
    _ = Real.sqrt (U*V) / Real.sqrt P ^ 2 *
        (Real.sqrt P * B + Real.sqrt V * Real.sqrt F) := by field_simp
    _ = _ := by rw [Real.sq_sqrt hp.le]

section
variable {X r s L d j : ℕ} {ε : ℤ} {Φ : ℝ → ℂ} {U V C Q B J : ℝ}
  {S T : Finset ℕ} {E : Pairs} {a : ℕ × ℕ → ℂ} {b : ℕ → ℂ}

theorem Data.shrink (h : Data X r s L ε Φ U V C Q)
    (hd : 0 < d) (hj : j∣L) (hj' : 0 < j) (hu : 0 < U) (hv : 0 < V)
    (hb : 0≤B) {F Z : ℝ} (hf : 0≤F) (hz : 0≤Z)
    (hj0 : 0≤J) (hJ : J ≤ 1+2*band U V L d j)
    (h1 : Z ≤ Q * (2*U/d * (2*V/stride L d * B^2)))
    (h2 : Z ≤ Q * (2*V/stride L d * F)) :
    Real.sqrt (1+J/((r*moduli s d j:ℕ):ℝ)) * Real.sqrt Z /
        Real.sqrt ((r*moduli s d j:ℕ):ℝ) ≤
      4 * Real.sqrt Q * loss L s d * size U V ((r*s:ℕ):ℝ) B F := by
  have hp := Nat.mul_pos h.rp h.sp
  have hst := stride_pos L hd
  have hR := Nat.mul_pos h.rp (moduli_pos h.sp d j)
  have hf' : (d:ℝ)*stride L d ≤ (factor L d j:ℝ) := by
    exact_mod_cast (show d * stride L d ≤ factor L d j from Nat.le_mul_of_pos_right _ hj')
  have hx : 2*band U V L d j ≤ 2*(U*V)/(d*stride L d) := by
    rw [band,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hf'
  have hg : 1 ≤ (L*s).gcd d := Nat.gcd_pos_of_pos_right _ hd
  rw [size_eq B F hu hv (by positivity)]
  exact (scale_left (P:=((r*s:ℕ):ℝ)) (R:=((r*moduli s d j:ℕ):ℝ))
    (d:=(d:ℝ)) (u:=(stride L d:ℝ)) (g:=((L*s).gcd d:ℝ)) (by positivity)
    (by exact_mod_cast (show 1 ≤ r*moduli s d j from hR))
    (by positivity) (by exact_mod_cast (show 1 ≤ stride L d from hst)) (by exact_mod_cast hg)
    hu hv hb h.q0 hf hz hj0 (by exact_mod_cast (show 1 ≤ d from hd))
    (by exact_mod_cast level_exact (d:=d) h.cop hj)
    (hJ.trans (add_le_add_right hx _)) h1 h2).trans_eq (by unfold loss; ring)

def block (r s L d j : ℕ) (ε : ℤ) (Φ : ℝ → ℂ) (E : Pairs)
    (a : ℕ × ℕ → ℂ) : ℂ :=
  ∑ p ∈ E, a p * geom r (moduli s d j) ε Φ (sing L d j) (value L d j p)

theorem Data.one_band (h : Data X r s L ε Φ U V C Q)
    (hd : 0 < d) (hj : 0 < j) (hj' : j∣L)
    (hs : freqBox S U) (ht : freqBox T V) (hs' : E ⊆ packetSet r L d j S T)
    (hE : freqBox (E.image (value L d j)) J) (hJ : J ≤ 1+2*band U V L d j)
    (hB : 0≤B) (hb : ∀ k ∈ S, ‖b k‖ ≤ B) (ha : ∀ p ∈ E, ‖a p‖ ≤ ‖b p.1‖) :
    ‖block r s L d j ε Φ E a‖ ≤
      C * (4 * Real.sqrt Q * loss L s d * size U V ((r*s:ℕ):ℝ) B (coeffSq S b)) := by
  have hc := h.c0
  by_cases h0 : E.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h0, block, sum_empty, norm_zero]
    unfold size loss
    positivity
  obtain ⟨p,hp⟩ := h0
  have hjc := (packet_mem (hs' hp)).2.2.2.2.2.2.1
  let A := folded (value L d j) E a
  let Y := E.image (value L d j)
  have hz := packet_left hs ht h.uh h.vh hd hs' a b ha hb h.q0 h.tau
  have ha' := h.shrink (F:=coeffSq S b) (Z:=coeffSq Y A) hd hj' hj (freq_pos hs)
    (freq_pos ht) hB (coeffSq_nonneg _ _) (coeffSq_nonneg _ _) (freq_pos hE).le hJ hz.1 hz.2
  have hc' := h.bound _ _ (moduli_dvd s d j) (sing_dvd hjc) J _ hE A
  rw [show block r s L d j ε Φ E a =
      ∑ n ∈ Y, A n * geom r (moduli s d j) ε Φ (sing L d j) n from
      (folded_mul _ _ _ _).symm]
  exact hc'.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left ha' hc))

theorem Data.bands (h : Data X r s L ε Φ U V C Q)
    (hd : 0 < d) (hj : 0 < j) (hj' : j∣L)
    (hs : freqBox S U) (ht : freqBox T V)
    (hB : 0≤B) (hb : ∀ k ∈ S, ‖b k‖ ≤ B)
    (ha : ∀ p ∈ packetSet r L d j S T, ‖a p‖ ≤ ‖b p.1‖) :
    ‖block r s L d j ε Φ (packetSet r L d j S T) a‖ ≤
      2 * (C * (4 * Real.sqrt Q * loss L s d * size U V ((r*s:ℕ):ℝ) B (coeffSq S b))) := by
  let E := packetSet r L d j S T
  let J := band U V L d j
  let f := value L d j
  let low := fun (p : ℕ × ℕ) => (f p:ℝ) ≤ 2*J
  let P := E.filter low
  let Q₁ := E.filter (fun p => ¬low p)
  have hp : P ⊆ E := filter_subset _ _
  have hq : Q₁ ⊆ E := filter_subset _ _
  have hu := freq_pos hs
  have hv := freq_pos ht
  have hM := factor_pos L hd hj
  have hJ : 0 < J := by unfold J band; positivity
  have hP : freqBox (P.image f) (max (1/2) J) := by
    exact dyadic_image hJ fun p h' => ⟨(packet_value hs ht hd hj (hp h')).1,(mem_filter.mp h').2⟩
  have hQ : freqBox (Q₁.image f) (max (1/2) (2*J)) := by
    refine dyadic_image (by positivity) fun p h' => ⟨lt_of_not_ge (mem_filter.mp h').2,?_⟩
    exact (packet_value hs ht hd hj (hq h')).2.trans_eq (show 4*J = 2*(2*J) by ring)
  have h1 := h.one_band (a:=a) hd hj hj' hs ht hp hP
    (show max (1/2) J ≤ 1+2*J from max_le (by linarith) (by linarith))
    hB hb (fun p h' => ha p (hp h'))
  have h2 := h.one_band (a:=a) hd hj hj' hs ht hq hQ
    (show max (1/2) (2*J) ≤ 1+2*J from max_le (by linarith) (by linarith))
    hB hb (fun p h' => ha p (hq h'))
  have heq : block r s L d j ε Φ E a =
      block r s L d j ε Φ P a + block r s L d j ε Φ Q₁ a :=
    (sum_filter_add_sum_filter_not E low _).symm
  rw [two_mul,heq]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

def sliced (L r s : ℕ) (ε : ℤ) (Φ : ℝ → ℂ) (S T : Finset ℕ)
    (a : ℕ → ℕ → ℂ) (d j : ℕ) : ℂ :=
  block r s L d j ε Φ (packetSet r L d j S T) (fun p => a p.1 p.2 * coeff true j)

theorem Data.split (h : Data X r s L ε Φ U V C Q)
    (hs : freqBox S U) (T : Finset ℕ) (a : ℕ → ℕ → ℂ) :
    ∑ m ∈ S, ∑ n ∈ T, a m n * geom r s ε Φ m (L*n) =
      ∑ d ∈ Icc 1 (2*X), ∑ j ∈ L.divisors, sliced L r s ε Φ S T a d j := by
  obtain ⟨δ,hδ,hΦ⟩ := h.cutoff
  simp only [sliced,block,packetSet,sum_filter]
  rw [sum_comm_cycle, ←sum_product' S T (fun m n => a m n * geom r s ε Φ m (L*n))]
  refine sum_congr rfl fun p hp => ?_
  have hm := (mem_product.mp hp).1
  rw [shift (k:=p.2) h.rp h.sp h.lp (freq_int_pos hs hm) (freq_le hs h.uh hm)
    ε h.unit hδ hΦ]
  simp only [mul_sum]
  refine sum_congr rfl fun d _ => sum_congr rfl fun j _ => ?_
  split
  · exact (mul_assoc _ _ _).symm
  · rw [mul_zero]

theorem Data.transfer (h : Data X r s L ε Φ U V C Q)
    (hs : freqBox S U) (ht : freqBox T V)
    (hcost : (L.divisors.card:ℝ) * (∑ d ∈ Icc 1 (2*X), loss L s d) ≤ Q^3)
    (a : ℕ → ℕ → ℂ) (hB : 0 ≤ B) (hb : ∀ k ∈ S, ‖b k‖ ≤ B)
    (ha : ∀ m ∈ S, ∀ n ∈ T, ‖a m n‖ ≤ ‖b m‖) :
    ‖∑ m ∈ S, ∑ n ∈ T, a m n * geom r s ε Φ m (L*n)‖ ≤
      C * (8 * Real.sqrt Q * Q^3) * size U V ((r*s:ℕ):ℝ) B (coeffSq S b) := by
  let Z := size U V ((r*s:ℕ):ℝ) B (coeffSq S b)
  have hc := h.c0
  have hz : 0 ≤ Z := by unfold Z size; positivity
  have hterm (d : ℕ) (hd : d ∈ Icc 1 (2*X)) (j : ℕ) (hj : j ∈ L.divisors) :
      ‖sliced L r s ε Φ S T a d j‖ ≤ 2 * (C * (4 * Real.sqrt Q * loss L s d * Z)) := by
    apply h.bands (a:=fun p => a p.1 p.2 * coeff true j)
      (mem_Icc.mp hd).1 (Nat.pos_of_mem_divisors hj) (Nat.dvd_of_mem_divisors hj)
      hs ht hB hb
    intro p hp
    have hm := packet_mem hp
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (coeff_norm true j)).trans
      (ha _ hm.1 _ hm.2.1)
  rw [h.split hs T]
  calc
    _ ≤ ∑ d ∈ Icc 1 (2*X), ∑ _j ∈ L.divisors,
        2 * (C * (4 * Real.sqrt Q * loss L s d * Z)) :=
      (norm_sum_le _ _).trans <| sum_le_sum fun d hd =>
        (norm_sum_le _ _).trans <| sum_le_sum (hterm d hd)
    _ = C * (8 * Real.sqrt Q * ((L.divisors.card:ℝ) * ∑ d ∈ Icc 1 (2*X), loss L s d)) * Z := by
      simp only [sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
      ring
    _ ≤ C * (8 * Real.sqrt Q * Q^3) * Z := by gcongr

end
end BB.Spectrum.Sel
end

end

/- SelBound -/
section

/-! The two-frequency estimate with an arbitrary coefficient array. -/

open Finset Filter
open Goldbach.Dyadic2k.HighModulus.BilateralLocal

noncomputable section
namespace BB.Spectrum

theorem double_of_single {H : ℕ} {δ : ℝ} (hH : 1 ≤ H)
    (hq : Sel.Budget (H^10) ((H:ℝ)^(δ/10:ℝ))) (h : SingleAt H (δ/2)) :
    DoubleAt H δ := by
  intro r s L hr hs hrs hL hLH hP hcop ε hε D U V hd hd' hu hv S T hS hT
    φ R hφ hsupp hR hdr a b B hB ha hb
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hp : 0 < (H:ℝ) := by linarith
  have h₀ : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hpow : H ≤ H^10 := by simpa only [pow_one] using pow_le_pow_right₀ hH (by decide : 1 ≤ 10)
  have hsH : s ≤ H := by
    have hsP : s ≤ r*s := Nat.le_mul_of_pos_left _ hr.pos
    have hPH : (H:ℝ)^(1/2:ℝ) ≤ (H:ℝ) := Real.rpow_le_self_of_one_le hH' (by norm_num)
    exact hsP.trans (Nat.cast_le.mp (hP.trans hPH))
  let C := R * max 1 D⁻¹ * (H:ℝ)^(1/4 + δ/2:ℝ)
  let Q := (H:ℝ)^(δ/10:ℝ)
  have hc : 0 ≤ C := by unfold C; positivity
  have hdata : Sel.Data (H^10) r s L ε (logTest D φ) U V C Q := by
    refine ⟨hr.pos,hs.pos,hL,hcop,hε,logTest_zero h₀ hsupp,
      by exact_mod_cast hu,by exact_mod_cast hv,hc,by unfold Q; positivity,hq.tau,?_⟩
    intro s' L' hss hLL J Y hY c
    have hs' := hs.of_dvd_nat hss
    have hr' := hrs.coprime_dvd_right hss
    have hLd := Nat.pos_of_dvd_of_pos hLL hL
    have hLh := (Nat.le_of_dvd hL hLL).trans hLH
    have hdv := mul_dvd_mul_left r hss
    have hcop' := (hcop.coprime_dvd_left hLL).coprime_dvd_right hdv
    have hlev := (Nat.cast_le.mpr (Nat.le_of_dvd (hr.mul hs).pos hdv)).trans hP
    have hd'' : D ≤ (H:ℝ)^(δ/2/10:ℝ) := hd'.trans_eq (by congr 1; ring)
    exact h r s' L' hr hs' hr' hLd hLh hlev hcop' ε hε D J hd hd'' Y hY φ R hφ hsupp hR hdr c
  have cost := hq.cost hL hs.pos (hLH.trans hpow) (hsH.trans hpow)
  refine (hdata.transfer hS hT cost a hB hb ha).trans ?_
  have hsum : C * (8 * Real.sqrt Q * Q^3) ≤
      R * max 1 D⁻¹ * (H:ℝ)^(1/4+δ:ℝ) := by
    apply (mul_le_mul_of_nonneg_left (Sel.absorb hq) hc).trans_eq
    unfold C
    rw [mul_assoc _ ((H:ℝ)^(1/4+δ/2:ℝ)), ←Real.rpow_add hp]
    congr 2
    ring
  rw [Sel.size,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg _))
    (by positivity)

theorem double_input (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ H : ℕ in atTop, DoubleAt H δ := by
  filter_upwards [eventually_ge_atTop 1, Sel.budget_eventually δ hδ,
    single_input (δ/2) (by positivity)] with H hH hq h
  exact double_of_single hH hq h

end BB.Spectrum
end

end
