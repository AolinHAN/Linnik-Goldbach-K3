import K3.SectionWeights.Mass
import K3.SectionWeights.Progressions
import K3.Sieve.SieveLimit

/-! # The coefficient in (7.5)

The coefficient here is the value of the continuous sieve function.
The table of rational upper bounds is needed only for the applications
after Lemma 7. -/

noncomputable section
open Finset Filter K3.Rosser
open scoped Classical Topology
namespace K3.SectionWeight

/-- The factor exp(-γ) is included in Pair.canonical.F. -/
def U (i : ℕ) : ℝ := Pair.canonical.F (1/(2*meshT i))/meshT i

theorem U_nonneg {i : ℕ} (hi : i < 104) : 0 ≤ U i :=
  div_nonneg (Pair.euler_pos.le.trans (Pair.profile_upper _)) (Slice.mesh_pos hi).le

def ExactSieve (l : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η < 1/2 ∧
    ∀ᶠ N : ℕ in atTop, logn N * total true (levelSift N η) (primes 1 (sieveLimit N l)) primeRate
      ≤ (U l+ε)*twinBase

open K3.Pair in
theorem ordinary {i : ℕ} (hi : i < 104) : ExactSieve i := by
  intro ε he
  let y := meshT i
  have hy : 0 < y := lt_of_lt_of_le (by norm_num) (t_range hi).1
  have hy' : y < 1/2 := (t_range hi).2.trans_lt (by norm_num)
  let S := fun η : ℝ => (1/2-η)/y
  have ht : 1 < S 0 := by
    rw [show S 0=(1/2)/y from by simp [S]]
    exact (one_lt_div hy).mpr hy'
  have hs : Continuous S := by unfold S; fun_prop
  have hf : Continuous (fun z => canonical.F (S z)) := canonical.contF.comp hs
  have h0 : canonical.F (S 0) < y*(U i+ε)-y*ε/2 := by
    rw [show S 0 = 1/(2*meshT i) by unfold S y;field_simp;ring]
    have hb : canonical.F (1/(2*meshT i)) = y*U i :=
      (mul_div_cancel₀ _ hy.ne').symm
    linarith only [hb,mul_pos he hy]
  have hp : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  obtain ⟨η,hη,hη',hv⟩ := (hp.and
    (((hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt ht).and
     ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const h0))).exists
  have hη0 : η < 1/2 := by
    have hh : 0 < (1/2-η)/y := zero_lt_one.trans hη'
    linarith [(lt_div_iff₀ hy).mp hh]
  refine ⟨η,hη,hη0,?_⟩
  have hx := ordinary_sieve y (S η) (S η) (y*ε/2) hy hη' le_rfl (by positivity)
  rw [show S η*y=1/2-η by unfold S;field_simp] at hx
  filter_upwards [hx] with N hN
  have H := (hN (levelSift N η) le_rfl le_rfl).2
  have hb := mul_le_mul_of_nonneg_right
    (show canonical.F (S η)+y*ε/2 ≤ y*(U i+ε) by linarith only [hv]) twin_pos.le
  apply (mul_le_mul_iff_right₀ hy).mp
  rw [← mul_assoc,← mul_assoc]
  exact H.trans hb

theorem filtered {l b : ℕ} (hl : l < 104) (hb : 2 ≤ b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1/2 ∧ ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h →
      logn N*total true (levelSift N η)
        (primes (2*primorialOdd b*h) (sieveLimit N l)) primeRate ≤
          (U l+ε)*(kappa (2*primorialOdd b)*series (2*primorialOdd b) h) := by
  obtain ⟨η,hη,hη',h⟩ := ordinary hl ε he
  refine ⟨η,hη,hη',?_⟩
  filter_upwards [h,sieveLimit_large hl b,logn_pos] with N hc hy hn
  exact fun _ hh => upper_filtered hb hh.ne' hy hn.le
    (add_nonneg (U_nonneg hl) he.le) hc

theorem translate {b l : ℕ} (hb : 2 ≤ b) (hl : l < 104)
    {F : ℕ → ℕ → ℝ} (hF : APBound F) (hp : ∀ᶠ N in atTop, ∀ n, 0 ≤ F N n)
    {c : ℝ} (hc : 0 ≤ c) (hm : MassCeiling F c)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (a h e : ℕ) (m : ℕ → ℕ),
      0 < h → a.Coprime (2*primorialOdd b) → Aligned e N h m → (∀ n ≤ e, F N n = 0) →
      (∑ n ∈ population e N (2*primorialOdd b) a, F N n*sifted N l (m n)) ≤
        (U l*c+ε)*pairScale N (2*primorialOdd b) h := by
  let Q := 2*primorialOdd b
  have hQ : 0 < Q := Nat.mul_pos (by decide) (primorialOdd_pos _)
  obtain ⟨δ,hδ,hu⟩ := choose_errors hc (U_nonneg hl) he
  obtain ⟨η,hη,hη',h1⟩ := filtered hl hb hδ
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
  rw [← add_mul,mul_comm (U l) c]
  exact mul_le_mul_of_nonneg_right hu ((by positivity : 0 ≤ (N:ℝ)/(2*Q)).trans hlow)

theorem low {N i n : ℕ} {P : Profile} (hn : (n:ℝ) ≤ (N:ℝ)/(logn N)^10) :
    ordered P i N n = 0 := by
  refine sum_eq_zero fun k _ => ?_
  have he : tupleAt N i k n = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨hs,hp'⟩ := mem_filter.mp hp
    have h := (mem_filter.mp hs).2
    rw [hp'] at h
    exact hn.not_gt h.2
  rw [he,sum_empty,zero_div]

theorem shift_low {N Q a h : ℕ} (hr : PairRange N Q a h) (hl : 1 ≤ logn N)
    (i : ℕ) (P : Profile) : ∀ n ≤ h, ordered P i N n=0 := by
  intro n hn
  apply low
  exact (Nat.cast_le.mpr hn).trans (hr.small.trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg N)
      (pow_pos (zero_lt_one.trans_le hl) _) (pow_le_pow_right₀ hl (by decide))))

theorem mean_nonneg (primes : ProgressionError) {i : ℕ} (hi : i < 104) (P : Profile) :
    0 ≤ mean P i := by
  by_contra! h
  obtain ⟨N,hh,hn⟩ := ((upper primes hi P _ (half_pos (neg_pos.mpr h))).and
    (eventually_gt_atTop 0)).exists
  have hv : 0 ≤ totalWeight N (ordered P i N) := sum_nonneg fun _ _ => ordered_nonneg ..
  exact (mul_neg_of_neg_of_pos (by linarith : mean P i + -mean P i / 2 < 0)
    (Nat.cast_pos.mpr hn)).not_ge (hv.trans hh)

theorem both_shifts (grh : Goldbach.GRH) (P : Profile) {b i l : ℕ}
    (hb : 2 ≤ b) (hi : i < 104) (hl : l < 104)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
    FixedPairUpper N (2*primorialOdd b) (ordered P i N) (sifted N l)
        (U l * mean P i + ε) ∧
    FixedPairUpper N (2*primorialOdd b) (sifted N l) (ordered P i N)
        (U l * mean P i + ε) := by
  have hp : ∀ᶠ N in atTop, ∀ n, 0 ≤ ordered P i N n :=
    Eventually.of_forall (fun _ _ => ordered_nonneg ..)
  have primes := progression_of_grh grh
  have hs := translate hb hl (progression grh hi P) hp (mean_nonneg primes hi P)
    (upper primes hi P) he
  filter_upwards [hs,hp,logn_top.eventually (eventually_ge_atTop 1)]
    with N ht hu hn
  constructor
  · intro a h hr
    apply (shiftProduct_extend hu (sift_nonneg N l)).trans
    exact ht a h 0 _ hr.pos hr.first (aligned_add 0 N h) (fun n hn' =>
      low (by rw [Nat.eq_zero_of_le_zero hn',Nat.cast_zero];positivity))
  · intro a h hr
    rw [shiftProduct_swap]
    exact ht (a+h) h h _ hr.pos hr.second (aligned_sub le_rfl) (shift_low hr hn _ _)

end K3.SectionWeight
end
