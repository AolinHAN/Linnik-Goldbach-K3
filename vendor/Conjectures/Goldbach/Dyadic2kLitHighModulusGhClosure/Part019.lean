import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part018


/- Source module R5BadSExpand

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5BadPiece (e d : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (x y : ℕ × ℕ) : ℂ :=
  if x.1 % e=y.1 % e ∧ ¬r5IsGood x y then
    ((A x.1:ℂ) * ell d x.2) * star ((A y.1:ℂ) * ell d y.2) else 0

def r5BadSlice (H N R q d e m : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) : ℂ :=
  ∑ x ∈ r5BadJoint H N R q d e m A, ∑ y ∈ r5BadJoint H N R q d e m A,
    r5BadPiece e d A ell x y

theorem r5_bad_term_sharp (H N R q d e m : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (x : ℕ × ℕ) (hx : x ∈ r5BadCoords H N R q d e A) :
    r4ZeroTerm ell (fun n => (A n:ℂ)) d x * r5S H (q*d) m x =
      if m*x.1 ≡ H [MOD q*d*x.2] then (A x.1:ℂ)*ell d x.2 else 0 := by
  have hr := (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
  have hc : (x.2:ℂ) ≠ 0 := by exact_mod_cast (r4_zero_r_range hr).1.ne'
  unfold r4ZeroTerm r5S
  by_cases h : m*x.1 ≡ H [MOD q*d*x.2]
  · rw [ite_eq_left h]
    unfold Nat.ModEq at h
    rw [ite_eq_left h,div_mul_cancel₀ _ hc]
  · rw [ite_eq_right h]
    unfold Nat.ModEq at h
    rw [ite_eq_right h,mul_zero]

theorem r5_bad_s_expand (H M N R q d e : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    r5Pairs H N R q d e A ell (r5BadS H M (q*d)) =
    ∑ m ∈ r5MS M, (r5Weight M m:ℂ) * r5BadSlice H N R q d e m A ell := by
  rw [r5_bad_coords]
  simp only [r5BadSlice,r5BadJoint,sum_filter,mul_sum]
  rw [sum_comm (s := r5MS M)]
  refine sum_congr rfl fun x hx => ?_
  simp only [mul_ite,mul_zero,mul_sum,ite_sum_zero]
  rw [sum_comm (s := r5MS M)]
  refine sum_congr rfl fun y hy => ?_
  by_cases hc : x.1 % e=y.1 % e ∧ ¬r5IsGood x y
  case neg =>
    by_cases he : x.1 % e=y.1 % e
    · have hg : r5IsGood x y := by tauto
      simp [r5BadPiece,r5BadS,hg]
    · simp [r5BadPiece,he]
  simp only [r5BadPiece,r5BadS,ite_eq_left hc.1,ite_eq_right hc.2,ite_eq_left hc,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  let W := r4ZeroTerm ell (fun n => (A n:ℂ)) d
  let S := r5S H (q*d) m
  trans (r5Weight M m:ℂ) * ((W x * S x) * star (W y * S y))
  · simp only [W,S,star_mul]; ring
  · unfold W S
    rw [r5_bad_term_sharp _ _ _ _ _ _ _ _ _ _ hx,r5_bad_term_sharp _ _ _ _ _ _ _ _ _ _ hy]
    split_ifs <;> simp_all [hc.1,hc.2]

theorem r5_bad_slice_reindex (H N R q d e m : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    r5BadSlice H N R q d e m A ell =
      ∑ n ∈ r5BadNDiv H N (q*d) m A, ∑ v ∈ r5BadNDiv H N (q*d) m A,
      ∑ r ∈ r5BadRs H N R q d e m A n, ∑ s ∈ r5BadRs H N R q d e m A v,
        r5BadPiece e d A ell (n,r) (v,s) := by
  simp only [r5BadSlice,r5_bad_joint_reindex]
  exact sum_congr rfl fun _ _ => sum_comm

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5BadSMass

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {H k M N Q D R a P m n v q d e J : ℕ} {A B : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}

theorem r5_bad_piece_mass (hp : R4Physical (2^k) P M N B A) (h₂ : 2 ∈ r3Primes (2^k))
    (hℓ : R4Lambda J D R (2^k) ell) (ho : Odd (q*d)) (hd : d ∈ r4Ds (2^k) D)
    (hc : (q*d).Coprime e)
    (hn : n ∈ r5BadNDiv (2^k) N (q*d) m A) (hv : v ∈ r5BadNDiv (2^k) N (q*d) m A) :
    ‖∑ r ∈ r5BadRs (2^k) N R q d e m A n, ∑ s ∈ r5BadRs (2^k) N R q d e m A v,
      r5BadPiece e d A ell (n,r) (v,s)‖ ≤
    if r5BadSRel (2^k) m (q*d) e n v then
      r5BadU (2^k) J m A n * r5BadU (2^k) J m A v else 0 := by
  split
  · refine le_trans ?_ (mul_le_mul (r5_bad_r_mass hp h₂ hℓ hd hn e)
      (r5_bad_r_mass hp h₂ hℓ hd hv e) (sum_nonneg fun _ _ => norm_nonneg _)
      (by unfold r5BadU; positivity))
    rw [sum_mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_))
    unfold r5BadPiece
    split
    · simp only [norm_mul,norm_star,le_refl]
    · rw [norm_zero]
      positivity
  · rename_i hb
    rw [sum_eq_zero]
    · exact le_of_eq norm_zero
    intro r hr
    refine sum_eq_zero fun s hs => ?_
    exact ite_eq_right (fun h => hb (r5_bad_s_rel hp h₂ ho hc hr hs h.1 h.2))

theorem R5BadScale.s_mass (h : R5BadScale (2^k) N Q D R a)
    (hp : R4Physical (2^k) P M N B A) (h₂ : 2 ∈ r3Primes (2^k))
    (hℓ : R4Lambda J D R (2^k) ell) (hq : q ∈ r4Band Q) (hd : d ∈ r4Ds (2^k) D)
    (he : e ∈ r4Aux (2^k) N) (hc : (q*d).Coprime e) (hm : m ∈ r5MS M) :
    ‖r5BadSlice (2^k) N R q d e m A ell‖ ≤
    (4*N/(r5Y (2^k) N Q D:ℝ)*((Real.log ((2^k:ℕ):ℝ))^a)⁻¹) *
      ∑ n ∈ r5BadNDiv (2^k) N (q*d) m A, r5BadU (2^k) J m A n ^ 2 := by
  have ho := (mem_filter.mp hq).2.1.mul (mem_filter.mp (mem_filter.mp hd).1).2.1
  have hsym := r5_symmetric_mass (r5BadNDiv (2^k) N (q*d) m A)
    (r5BadSRel (2^k) m (q*d) e) (r5_bad_s_symm _ _ _ _) (r5BadU (2^k) J m A)
    (fun _ => 4*N/(r5Y (2^k) N Q D:ℝ)*((Real.log ((2^k:ℕ):ℝ))^a)⁻¹)
    (h.s_fiber hp h₂ (r5_bad_base_aux hq hd he) hm)
  rw [← mul_sum] at hsym
  rw [r5_bad_slice_reindex]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun n hn => ?_) hsym)
  rw [sum_filter]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ hv => r5_bad_piece_mass hp h₂ hℓ ho hd hc hn hv)

theorem R5BadScale.s_point (h : R5BadScale (2^k) N Q D R a)
    (hp : R4Physical (2^k) P M N B A) (h₂ : 2 ∈ r3Primes (2^k))
    (hℓ : R4Lambda J D R (2^k) ell) (hq : q ∈ r4Band Q) (hd : d ∈ r4Ds (2^k) D)
    (he : e ∈ r4Aux (2^k) N) (hc : (q*d).Coprime e) :
    ‖r5Pairs (2^k) N R q d e A ell (r5BadS (2^k) M (q*d))‖ ≤
    (4*N/(r5Y (2^k) N Q D:ℝ)*((Real.log ((2^k:ℕ):ℝ))^a)⁻¹) *
      ∑ m ∈ r5MS M, ∑ n ∈ r5BadNDiv (2^k) N (q*d) m A, r5BadU (2^k) J m A n ^ 2 := by
  rw [r5_bad_s_expand,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (r5_weight_nonneg _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (r5DispersionTest_mem_unit _).2).trans
    (h.s_mass hp h₂ hℓ hq hd he hc hm)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5BadSCount

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {H k M N Q D R a P m n J : ℕ} {A B : ℕ → ℝ}

theorem r5_bad_qd_card (H Q D : ℕ) {t : ℕ} (ht : 0 < t) :
    (((r4Band Q ×ˢ r4Ds H D).filter (fun z => z.1*z.2 ∣ t)).card:ℝ) ≤
      (t.divisors.card:ℝ)^2 := by
  have h : (r4Band Q ×ˢ r4Ds H D).filter (fun z => z.1*z.2 ∣ t) ⊆ t.divisors ×ˢ t.divisors := by
    intro z hz
    have hd := (mem_filter.mp hz).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hd,ht.ne'⟩,
      Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hd,ht.ne'⟩⟩
  have hc := card_le_card h
  rw [card_product,← sq] at hc
  exact_mod_cast hc

theorem r5_bad_qd_point (hp : R4Physical (2^k) P M N B A) (h₂ : 2 ∈ r3Primes (2^k))
    (Q D J m : ℕ) (hn : n ∈ r5BadNs N A) :
    (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds (2^k) D,
      if q*d ∣ ablShiftedDivisorArgument (2^k) (m*n) then r5BadU (2^k) J m A n ^ 2 else 0) ≤
      (Real.log ((2^k:ℕ):ℝ))^8 * (((ablShiftedDivisorArgument (2^k) (m*n)).divisors.card:ℝ)^(4*J+4) *
        (n.divisors.card:ℝ)^8) := by
  let H := (2:ℕ)^k
  let t := ablShiftedDivisorArgument H (m*n)
  have ht := r5_bad_shift_pos hp h₂ m hn
  rw [← sum_product',← sum_filter,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (r5_bad_qd_card _ _ _ ht) (sq_nonneg _)).trans ?_
  unfold r5BadU
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (hp.shortWeight n) (by positivity)) 2) (sq_nonneg _)).trans_eq ?_
  ring

theorem r5_bad_qd_sum (hp : R4Physical (2^k) P M N B A) (h₂ : 2 ∈ r3Primes (2^k))
    (Q D J : ℕ) :
    (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds (2^k) D, ∑ m ∈ r5MS M,
      ∑ n ∈ r5BadNDiv (2^k) N (q*d) m A, r5BadU (2^k) J m A n ^ 2) ≤
    (Real.log ((2^k:ℕ):ℝ))^8 *
      ∑ p ∈ r5MS M ×ˢ r5BadNs N A,
        ((ablShiftedDivisorArgument (2^k) (p.1*p.2)).divisors.card:ℝ)^(4*J+4) *
          (p.2.divisors.card:ℝ)^8 := by
  simp only [r5BadNDiv,sum_filter,sum_product,mul_sum]
  simp_rw [sum_comm (s := r4Ds (2^k) D) (t := r5MS M)]
  rw [sum_comm (s := r4Band Q) (t := r5MS M)]
  refine sum_le_sum fun m _ => ?_
  simp_rw [sum_comm (s := r4Ds (2^k) D) (t := r5BadNs N A)]
  rw [sum_comm (s := r4Band Q) (t := r5BadNs N A)]
  exact sum_le_sum fun n hn => r5_bad_qd_point hp h₂ Q D J m hn

def r5BadSPow (J : ℕ) := (2^(2*(4*J+4))-1)+(2^(2*(8+1))-1)

theorem r5_bad_shift_moment (hp : R4Physical (2^k) P M N B A) (h₂ : 2 ∈ r3Primes (2^k))
    (J : ℕ) (hl : 6 ≤ Real.log ((2^k:ℕ):ℝ)) :
    (∑ p ∈ r5MS M ×ˢ r5BadNs N A,
        ((ablShiftedDivisorArgument (2^k) (p.1*p.2)).divisors.card:ℝ)^(4*J+4) *
          (p.2.divisors.card:ℝ)^8) ≤
      12*((2^k:ℕ):ℝ)*(Real.log ((2^k:ℕ):ℝ))^r5BadSPow J := by
  let H := (2:ℕ)^k
  let K := r5BadSPow J
  let L := Real.log H
  have hH : 0 < H := by unfold H; positivity
  have hS : ∀ p ∈ r5MS M ×ˢ r5BadNs N A, p.1*p.2 ∈ (Ioc 0 (6*H)).erase H := by
    intro p hp'
    obtain ⟨hm,hn⟩ := mem_product.mp hp'
    have ht : 0 < ablShiftedDivisorArgument H (p.1*p.2) := r5_bad_shift_pos hp h₂ p.1 hn
    have hnz : p.1*p.2 ≠ H := by intro he; simp [ablShiftedDivisorArgument,he] at ht
    exact mem_erase.mpr ⟨hnz,r5_bad_product hp hm hn⟩
  have hs := abl_sq_sum_shifted_divisor_factorPairs_le (J := 4*J+4) (K := 8)
    (show H ≤ 6*H by omega) (by positivity) _ hS
  have hL : 6 ≤ L := hl
  have hl₀ : 0 < L := by linarith
  have hl₂ : 1+Real.log ((6*H:ℕ):ℝ) ≤ L^2 := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    change 1+(Real.log 6 + L) ≤ L^2
    nlinarith only [hL,Real.log_le_sub_one_of_pos (show (0:ℝ) < 6 by norm_num)]
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (pow_nonneg hl₀.le _))
  refine hs.trans ?_
  have hl₃ := Real.log_natCast_nonneg (6*H)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl₂ K)
    (by positivity)).trans ?_
  change 2*((6*H:ℕ):ℝ)^2 * (L^2)^K ≤ (12*(H:ℝ)*L^K)^2
  rw [Nat.cast_mul,Nat.cast_ofNat,← pow_mul L, Nat.mul_comm 2 K,pow_mul]
  nlinarith only [mul_nonneg (sq_nonneg (H:ℝ)) (sq_nonneg (L^K))]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5BadBound

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

private theorem r5_bad_pay {M N Q D E H L : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hQ : 0 < Q) (hD : 0 < D) (hE : 0 < E) (hL : 0 < L) (K P a : ℕ)
    (h : H ≤ 4*M*N*L^P) :
    (2*E*(4*N/(Q*D*E)*(L^a)⁻¹)) * (L^8*(12*H*L^K)) ≤
      384 * (M*N^2/(Q*D)) * L^(P+8+K) * (L^a)⁻¹ := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 12))
      (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  rw [pow_add L (P+8) K,pow_add L P 8]
  field_simp
  <;> ring

variable {k M N Q D R a P J : ℕ} {A B : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}

theorem R5BadScale.s_sum (h : R5BadScale (2^k) N Q D R a)
    (hp : R4Physical (2^k) P M N B A) (h₂ : 2 ∈ r3Primes (2^k))
    (hℓ : R4Lambda J D R (2^k) ell) (hl : 6 ≤ Real.log ((2^k:ℕ):ℝ)) :
    r5BadSCost (2^k) M N Q D R A ell ≤
    384 * ((M:ℝ)*N^2/((Q:ℝ)*D)) * (Real.log ((2^k:ℕ):ℝ))^(P+8+r5BadSPow J) *
      ((Real.log ((2^k:ℕ):ℝ))^a)⁻¹ := by
  let H := (2:ℕ)^k
  let L := Real.log H
  let E := r4ZeroE H N
  let C := 4*N/(r5Y H N Q D:ℝ)*(L^a)⁻¹
  let G (q d : ℕ) := ∑ m ∈ r5MS M, ∑ n ∈ r5BadNDiv H N (q*d) m A, r5BadU H J m A n ^ 2
  have hl₀ : 0 < L := by change 6 ≤ L at hl; linarith
  have he₀ : 0 < E := r4_zero_e_pos (by unfold H; positivity) N
  have hq₀ := h.hQ
  have hd₀ := h.hD
  have hC : 0 ≤ C := by unfold C; positivity
  refine le_trans (b := 2*(E:ℝ)*C*(∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D, G q d)) ?_ ?_
  · rw [r5BadSCost,r5Sum,mul_sum]
    refine sum_le_sum fun q hq => ?_
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    refine (sum_le_sum fun e he =>
      h.s_point hp h₂ hℓ hq hd (mem_filter.mp he).1 (mem_filter.mp he).2).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_assoc (2*(E:ℝ))]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_filter_le _ _).trans (r5_bad_aux_card H N))
      (mul_nonneg hC (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  · have hsum := (r5_bad_qd_sum hp h₂ Q D J).trans
      (mul_le_mul_of_nonneg_left (r5_bad_shift_moment hp h₂ J hl) (by positivity))
    refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*(E:ℝ)*C)).trans ?_
    unfold C r5Y
    rw [Nat.cast_mul,Nat.cast_mul]
    exact r5_bad_pay (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) (by positivity)
      (by positivity) hl₀ (r5BadSPow J) P a hp.lower

theorem r5_bad_s_bound : R5Bound r5BadSCost := by
  intro J P a
  let b := P+8+r5BadSPow J
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (r5_bad_scale (b+(a+1))),ht.eventually r4_two_mem,
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop 384]
      with k hu h₂ hl H M N B A hp Q D R hs ell hℓ
  have h := hu P M N Q D R B A hp hs
  have hQ := h.hQ
  have hD := h.hD
  have hL : 0 < Real.log H := zero_lt_two.trans_le h.hL
  have hL' : 384 ≤ Real.log H := hl
  refine (h.s_sum hp h₂ hℓ ((by norm_num : (6:ℝ) ≤ 384).trans hL')).trans
    (le_trans (le_of_eq ?_) (r5_pay (H := H) M N Q D a hL' hL))
  change 384*((M:ℝ)*N^2/((Q:ℝ)*D))*(Real.log H)^b*((Real.log H)^(b+(a+1)))⁻¹ =
    384*((M:ℝ)*N^2/((Q:ℝ)*D*(Real.log H)^(a+1)))
  rw [pow_add (Real.log H) b (a+1)]
  field_simp

theorem r5_bad_bound : R5Bound r5BadCost :=
  r5_bad_of_split r5_bad_s_bound r5_bad_z_bound

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5MixTotal

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

private theorem r5_mix_freq_pay {U M Q D : ℝ} (hu : 8 ≤ U) (hM : 0 ≤ M)
    (hQ : 0 < Q) (hD : 0 < D) (hd : D ≤ U) :
    M*(U^621*(U^3/Q^2*(Q/U^745))) ≤ M/(Q*D^2*U)/2 := by
  have hu₀ : 0 < U := by linarith
  have h : Q*D^2*U*2 ≤ Q*U^121 := calc
    _ ≤ Q*U^2*U*U := by gcongr; linarith
    _ = Q*U^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ U) (by decide)) hQ.le
  rw [div_div]
  refine le_trans ?_ (div_le_div_of_nonneg_left hM (by positivity) h)
  exact le_of_eq (by field_simp)

theorem r5_mix_freq_num : R5MixFreqNum := by
  intro H M N Q D R n d a U h hm _ hn hd ha ha'
  have hu : 0 < U := by linarith [h.big]
  have hq := h.bd.hQ
  have hd₀ := h.bd.hD
  have hN := h.bd.hN
  have hn₁ := (mem_Ioc.mp hn).1
  have hn₀ := hN.trans hn₁
  have h₁ : |(H:ℝ)/((M:ℝ)*n)| ≤ U := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    refine h.long.trans ?_
    gcongr
  have hw := h.profile _ h₁
  have hmd : (M:ℝ)/d ≤ M := div_le_self (by positivity)
    (by exact_mod_cast (mem_filter.mp (mem_filter.mp hd).1).2.1.pos)
  refine le_trans ?_ (r5_mix_freq_pay h.big (Nat.cast_nonneg M)
    (by exact_mod_cast hq : (0:ℝ) < Q) (by exact_mod_cast hd₀ : (0:ℝ) < D) h.small)
  have hc := r5C_nonneg r5Fourier ((H:ℝ)/((M:ℝ)*n))
  have hterm (t : ℤ) (ht : t ∈ r5Frequencies (U^620)) :
      5*r5C r5Fourier ((H:ℝ)/((M:ℝ)*n))/(Q:ℝ)^2 * r5Prefix n d a (2*Q) t ≤
        U^3/(Q:ℝ)^2*((Q:ℝ)/U^745) := by
    have hv := r5_weil_nn n t
    exact mul_le_mul (div_le_div_of_nonneg_right hw (sq_nonneg _))
      (h.initialSegment hn hd ha ha' ht) (by unfold r5Prefix;positivity) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity : 0 ≤ (M:ℝ)/d)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul hmd (mul_le_mul_of_nonneg_right (r5_mix_count h.big) (by positivity))
    (by positivity) (Nat.cast_nonneg _)

theorem r5_mixed_bound : R5Bound r5MixedCost :=
  r5_mixed_of_num r5_mix_tail_num r5_mix_freq_num r5_mix_scale

theorem frozen_of_good_pairs (hj : R5Bound r5GoodCost) : Frozen :=
  frozen_of_three hj r5_bad_bound r5_mixed_bound

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6LogCalc

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r6ι : ℝ := 1 / 1000000000
def r6η : ℝ := 1 / 1000000

class R6Large (H : ℕ) : Prop where
  large : 1 < (H:ℝ)
  small : 64 ≤ (H:ℝ)^r6ι

structure R6Up (H : ℕ) (x a : ℝ) : Prop where
  nn : 0 ≤ x
  le : x ≤ (H:ℝ)^a

variable {H : ℕ} [h : R6Large H] {x y a b c : ℝ}
include h in
theorem r6_pos : 0 < (H:ℝ) := zero_lt_one.trans h.large

include h in
theorem r6_mono (hab : a ≤ b) : (H:ℝ)^a ≤ (H:ℝ)^b :=
  Real.rpow_le_rpow_of_exponent_le h.large.le hab

include h in
theorem r6_exp_le (hab : (H:ℝ)^a ≤ (H:ℝ)^b) : a ≤ b :=
  (Real.rpow_le_rpow_left_iff h.large).mp hab

include h in
theorem r6_cst (hx : 0 ≤ x) (h' : x ≤ 64) : R6Up H x r6ι := ⟨hx,h'.trans h.small⟩

theorem r6_unit (H : ℕ) : R6Up H 1 0 := ⟨zero_le_one,by simp⟩

theorem r6_exact (H : ℕ) (a : ℝ) : R6Up H ((H:ℝ)^a) a := ⟨by positivity,le_rfl⟩

omit h in
theorem R6Up.of_le (hx : R6Up H x a) (hy : 0 ≤ y) (hl : y ≤ x) : R6Up H y a :=
  ⟨hy,hl.trans hx.le⟩

include h in
theorem R6Up.raise (hx : R6Up H x a) (hl : a ≤ b) : R6Up H x b :=
  ⟨hx.nn,hx.le.trans (r6_mono hl)⟩

include h in
theorem R6Up.times (hx : R6Up H x a) (hy : R6Up H y b) : R6Up H (x*y) (a+b) :=
  ⟨mul_nonneg hx.nn hy.nn,by
    rw [Real.rpow_add r6_pos]; exact mul_le_mul hx.le hy.le hy.nn (by positivity)⟩

include h in
theorem R6Up.over (hx : R6Up H x a) (hy : (H:ℝ)^b ≤ y) : R6Up H (x/y) (a-b) := by
  have hb := Real.rpow_pos_of_pos (r6_pos (H := H)) b
  refine ⟨div_nonneg hx.nn (hb.le.trans hy),?_⟩
  rw [Real.rpow_sub r6_pos]
  exact (div_le_div_of_nonneg_right hx.le (hb.le.trans hy)).trans
    (div_le_div_of_nonneg_left (by positivity) hb hy)

include h in
theorem R6Up.plus (hx : R6Up H x a) (hy : R6Up H y b) (hac : a ≤ c) (hbc : b ≤ c) :
    R6Up H (x+y) (c+r6ι) := by
  refine ⟨add_nonneg hx.nn hy.nn,?_⟩
  have h₂ : (2:ℝ) ≤ (H:ℝ)^r6ι := (by norm_num : (2:ℝ) ≤ 64).trans h.small
  rw [Real.rpow_add r6_pos]
  exact (add_le_add (hx.raise hac).le (hy.raise hbc).le).trans
    (by rw [← mul_two];exact mul_le_mul_of_nonneg_left h₂ (by positivity))

omit h in
theorem R6Up.power (hx : R6Up H x a) (j : ℕ) : R6Up H (x^j) (a*j) :=
  ⟨pow_nonneg hx.nn _,by
    rw [Real.rpow_mul_natCast (by positivity)];exact pow_le_pow_left₀ hx.nn hx.le j⟩

omit h in
theorem R6Up.realPower (hx : R6Up H x a) (hb : 0 ≤ b) : R6Up H (x^b) (a*b) :=
  ⟨Real.rpow_nonneg hx.nn _,by
    rw [Real.rpow_mul (by positivity)];exact Real.rpow_le_rpow hx.nn hx.le hb⟩

omit h in
theorem R6Up.root (hx : R6Up H x a) : R6Up H (Real.sqrt x) (a*(1/2)) := by
  rw [Real.sqrt_eq_rpow]
  exact hx.realPower (by norm_num)

include h in
theorem r6_lower_mul (hx : (H:ℝ)^a ≤ x) (hy : (H:ℝ)^b ≤ y) :
    (H:ℝ)^(a+b) ≤ x*y := by
  rw [Real.rpow_add r6_pos]
  exact mul_le_mul hx hy (by positivity) ((by positivity : 0 ≤ (H:ℝ)^a).trans hx)

def r6Log (H N : ℕ) : ℝ := Real.log N / Real.log H

include h in
theorem r6_log_eq {N : ℕ} (hn : 0 < N) : (H:ℝ)^(r6Log H N) = N := by
  rw [r6Log,Real.rpow_def_of_pos r6_pos,mul_div_cancel₀ _ (Real.log_pos h.large).ne',
    Real.exp_log (by positivity)]

include h in
theorem r6_log_nn {N : ℕ} (hn : 0 < N) : 0 ≤ r6Log H N :=
  r6_exp_le (H := H) (by rw [Real.rpow_zero,r6_log_eq hn];exact_mod_cast hn)

include h in
theorem r6_up {N : ℕ} (hn : 0 < N) : R6Up H N (r6Log H N) :=
  ⟨by positivity,(r6_log_eq hn).ge⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6LogAxis

-/
set_option maxHeartbeats 1000000 in
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

structure R6Axis where
  n : ℝ
  q : ℝ
  d : ℝ
  r : ℝ
  w : ℝ
  t : ℝ
  a : ℝ
  u : ℝ
  nr : 333/1000 ≤ n ∧ n ≤ 1/2
  q0 : 0 ≤ q
  d0 : 0 ≤ d
  r0 : 0 ≤ r
  q1 : q ≤ hbSplit n
  d1 : d ≤ r6η
  r1 : r ≤ 14/25 - hbSplit n
  high : 49999/100000 ≤ r6ι + q + d + r
  cut : (n < 4399/10000 ∧ w = r ∧ t = 0 ∧ a = 0 ∧ u = 11*r6η) ∨
    (4399/10000 ≤ n ∧ w = 0 ∧ t = r ∧ a = 4*r6η ∧ u = 0)

def R6Axis.f (x : R6Axis) := x.n-x.q-x.d-x.a+2*r6ι
def R6Axis.b (x : R6Axis) := x.q+x.d+2*x.r+x.n-1+r6η+x.u+5*r6ι
def R6Axis.y (x : R6Axis) := r6η+x.a+x.r+x.t+5*r6ι
def R6Axis.l (x : R6Axis) := 1/10000+2*(x.n+x.w-x.r)/9+2*r6ι
def R6Axis.z (x : R6Axis) := 2*x.n+4*x.r-x.d-x.a-x.w
def R6Axis.v (x : R6Axis) := 1+x.n-x.q-x.d

variable (x : R6Axis)

theorem R6Axis.wt : x.w + x.t = x.r := by
  have hq := R6Axis.q1 x
  have hr := R6Axis.r1 x
  have hd := R6Axis.d1 x
  have hn := R6Axis.nr x
  have hq' := R6Axis.q0 x
  have hr' := R6Axis.r0 x
  have hd' := R6Axis.d0 x
  have hs := R6Axis.high x
  rcases R6Axis.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis.w0 : 0 ≤ x.w := by
  have hq := R6Axis.q1 x
  have hr := R6Axis.r1 x
  have hd := R6Axis.d1 x
  have hn := R6Axis.nr x
  have hq' := R6Axis.q0 x
  have hr' := R6Axis.r0 x
  have hd' := R6Axis.d0 x
  have hs := R6Axis.high x
  rcases R6Axis.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis.t0 : 0 ≤ x.t := by
  have hq := R6Axis.q1 x
  have hr := R6Axis.r1 x
  have hd := R6Axis.d1 x
  have hn := R6Axis.nr x
  have hq' := R6Axis.q0 x
  have hr' := R6Axis.r0 x
  have hd' := R6Axis.d0 x
  have hs := R6Axis.high x
  rcases R6Axis.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis.a0 : 0 ≤ x.a := by
  have hq := R6Axis.q1 x
  have hr := R6Axis.r1 x
  have hd := R6Axis.d1 x
  have hn := R6Axis.nr x
  have hq' := R6Axis.q0 x
  have hr' := R6Axis.r0 x
  have hd' := R6Axis.d0 x
  have hs := R6Axis.high x
  rcases R6Axis.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis.u0 : 0 ≤ x.u := by
  have hq := R6Axis.q1 x
  have hr := R6Axis.r1 x
  have hd := R6Axis.d1 x
  have hn := R6Axis.nr x
  have hq' := R6Axis.q0 x
  have hr' := R6Axis.r0 x
  have hd' := R6Axis.d0 x
  have hs := R6Axis.high x
  rcases R6Axis.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis.a1 : x.a ≤ 4*r6η := by
  have hq := R6Axis.q1 x
  have hr := R6Axis.r1 x
  have hd := R6Axis.d1 x
  have hn := R6Axis.nr x
  have hq' := R6Axis.q0 x
  have hr' := R6Axis.r0 x
  have hd' := R6Axis.d0 x
  have hs := R6Axis.high x
  rcases R6Axis.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis.n1 : x.n-x.a ≥ 0 := by
  have hq := R6Axis.q1 x
  have hr := R6Axis.r1 x
  have hd := R6Axis.d1 x
  have hn := R6Axis.nr x
  have hq' := R6Axis.q0 x
  have hr' := R6Axis.r0 x
  have hd' := R6Axis.d0 x
  have hs := R6Axis.high x
  rcases R6Axis.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis.q2 : x.q ≤ 1/2 := by
  have hq := R6Axis.q1 x
  have hr := R6Axis.r1 x
  have hd := R6Axis.d1 x
  have hn := R6Axis.nr x
  have hq' := R6Axis.q0 x
  have hr' := R6Axis.r0 x
  have hd' := R6Axis.d0 x
  have hs := R6Axis.high x
  rcases R6Axis.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis.r2 : x.r ≤ 1/4 := by
  have hq := R6Axis.q1 x
  have hr := R6Axis.r1 x
  have hd := R6Axis.d1 x
  have hn := R6Axis.nr x
  have hq' := R6Axis.q0 x
  have hr' := R6Axis.r0 x
  have hd' := R6Axis.d0 x
  have hs := R6Axis.high x
  rcases R6Axis.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis.f2 : x.f ≤ 1 := by
  have hq := R6Axis.q1 x
  have hr := R6Axis.r1 x
  have hd := R6Axis.d1 x
  have hn := R6Axis.nr x
  have hq' := R6Axis.q0 x
  have hr' := R6Axis.r0 x
  have hd' := R6Axis.d0 x
  have hs := R6Axis.high x
  rcases R6Axis.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis.b2 : x.b ≤ x.r+x.t := by
  have hq := R6Axis.q1 x
  have hr := R6Axis.r1 x
  have hd := R6Axis.d1 x
  have hn := R6Axis.nr x
  have hq' := R6Axis.q0 x
  have hr' := R6Axis.r0 x
  have hd' := R6Axis.d0 x
  have hs := R6Axis.high x
  rcases R6Axis.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis.b0 : r6ι ≤ x.b := by
  have hq := R6Axis.q1 x
  have hr := R6Axis.r1 x
  have hd := R6Axis.d1 x
  have hn := R6Axis.nr x
  have hq' := R6Axis.q0 x
  have hr' := R6Axis.r0 x
  have hd' := R6Axis.d0 x
  have hs := R6Axis.high x
  rcases R6Axis.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis.z0 : 1/2 ≤ x.z := by
  have hq := R6Axis.q1 x
  have hr := R6Axis.r1 x
  have hd := R6Axis.d1 x
  have hn := R6Axis.nr x
  have hq' := R6Axis.q0 x
  have hr' := R6Axis.r0 x
  have hd' := R6Axis.d0 x
  have hs := R6Axis.high x
  rcases R6Axis.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis.v0 : 1/2 ≤ x.v - x.d - x.a := by
  have hq := R6Axis.q1 x
  have hr := R6Axis.r1 x
  have hd := R6Axis.d1 x
  have hn := R6Axis.nr x
  have hq' := R6Axis.q0 x
  have hr' := R6Axis.r0 x
  have hd' := R6Axis.d0 x
  have hs := R6Axis.high x
  rcases R6Axis.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis.diag : x.f+x.b+x.r+x.t+(x.n+x.w)+x.n-x.a+30*r6ι ≤ x.z-1600*r6ι := by
  have hq := R6Axis.q1 x
  have hr := R6Axis.r1 x
  have hd := R6Axis.d1 x
  have hn := R6Axis.nr x
  have hq' := R6Axis.q0 x
  have hr' := R6Axis.r0 x
  have hd' := R6Axis.d0 x
  have hs := R6Axis.high x
  rcases R6Axis.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis.zero : x.f+2*x.b+2*x.r+2*x.t+x.n-x.a+30*r6ι ≤ x.z-1600*r6ι := by
  have hq := R6Axis.q1 x
  have hr := R6Axis.r1 x
  have hd := R6Axis.d1 x
  have hn := R6Axis.nr x
  have hq' := R6Axis.q0 x
  have hr' := R6Axis.r0 x
  have hd' := R6Axis.d0 x
  have hs := R6Axis.high x
  rcases R6Axis.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]

theorem R6Axis.spectral : x.n+x.r-x.a+x.y/2+x.r+x.t+x.l+x.f/2+x.b+x.r+x.t+50*r6ι ≤ x.z-1600*r6ι := by
  have hq := R6Axis.q1 x
  have hr := R6Axis.r1 x
  have hd := R6Axis.d1 x
  have hn := R6Axis.nr x
  have hq' := R6Axis.q0 x
  have hr' := R6Axis.r0 x
  have hd' := R6Axis.d0 x
  have hs := R6Axis.high x
  rcases R6Axis.cut x with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [R6Axis.f,R6Axis.b,R6Axis.y,R6Axis.l,R6Axis.v,R6Axis.z,r6ι,r6η] at *
    linarith [hn.1,hn.2]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6BoxDef

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r6BoxL (H R C : ℕ) : ℝ := (H:ℝ)^(1/10000:ℝ)*((C:ℝ)^2/(R:ℝ)^2)^(1/9:ℝ)

theorem r6_box_l_nonneg (H R C : ℕ) : 0 ≤ r6BoxL H R C := by
  unfold r6BoxL
  positivity

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6LogFit

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

structure R6Fit (H M N Q D R : ℕ) (s : Bool) (x : R6Axis) : Prop where
  n : (H:ℝ)^x.n = N
  q : (H:ℝ)^x.q = Q
  d : (H:ℝ)^x.d = D
  r : (H:ℝ)^x.r = R
  w : (H:ℝ)^x.w = r5WSize s R
  t : (H:ℝ)^x.t = r5WSize (!s) R
  e : (H:ℝ)^x.a ≤ r4ZeroE H N
  e' : R6Up H (r4ZeroE H N) (x.a+r6ι)
  ml : (H:ℝ)^(1-x.n-r6ι) ≤ M
  mu : R6Up H M (1-x.n)

variable {H M N P Q D R : ℕ} {s : Bool} {x : R6Axis} {A₀ A : ℕ → ℝ}
  [hh : R6Large H]

theorem r6_from_eq {X a : ℝ} (hx : (H:ℝ)^a = X) : R6Up H X a :=
  hx ▸ r6_exact H a

include hh in
theorem r6_fit (hp : R4Physical H P M N A₀ A) (hs : R4Scale H (r4X H N) Q D R)
    (hl : 4*(Real.log H)^P ≤ (H:ℝ)^r6ι) :
    ∃ x : R6Axis, R6Fit H M N Q D R (r5DispShort H N) x := by
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hN := r6_log_eq (H := H) hn
  have hQ := r6_log_eq (H := H) hs.qpos
  have hD := r6_log_eq (H := H) hs.dpos
  have hR := r6_log_eq (H := H) hs.rpos
  have hq := r6_exp_le (hQ.le.trans hs.qmax)
  have hd := r6_exp_le (hD.le.trans hs.dmax)
  have hr := r6_exp_le (hR.le.trans hs.rmax)
  have ht := (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).times
    (r6_up hs.qpos)).times (r6_up hs.dpos)).times (r6_up hs.rpos)
  have hhigh := r6_exp_le (hs.lower.le.trans ht.le)
  have hm : (H:ℝ)^(1-r6Log H N-r6ι) ≤ M := by
    rw [Real.rpow_sub r6_pos,Real.rpow_sub r6_pos,Real.rpow_one,hN]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos r6_pos _)).mpr
    apply (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr
    exact hp.lower.trans (by
      rw [show 4*(M:ℝ)*N*(Real.log H)^P = M*(4*(Real.log H)^P)*N by ring]
      gcongr)
  have hm' : R6Up H M (1-r6Log H N) := by
    refine ⟨by positivity,?_⟩
    rw [Real.rpow_sub r6_pos,Real.rpow_one,hN,le_div_iff₀ (by positivity : 0 < (N:ℝ))]
    exact_mod_cast hp.upper
  by_cases ht' : Real.log N / Real.log H < 4399/10000
  · let y : R6Axis := ⟨r6Log H N,r6Log H Q,r6Log H D,r6Log H R,r6Log H R,0,0,11*r6η,
      hp.exponent,r6_log_nn hs.qpos,r6_log_nn hs.dpos,r6_log_nn hs.rpos,hq,hd,hr,hhigh,
      Or.inl ⟨ht',rfl,rfl,rfl,rfl⟩⟩
    refine ⟨y,hN,hQ,hD,hR,?_,?_,?_,?_,hm,hm'⟩
    · simpa [r5DispShort,ht',r5WSize,y] using hR
    · simp [r5DispShort,ht',r5WSize,y]
    · simp [r4ZeroE,ht',y]
    · simp only [r4ZeroE,ht',↓reduceIte,y,Nat.cast_one,zero_add]
      exact r6_cst zero_le_one (by norm_num)
  · let y : R6Axis := ⟨r6Log H N,r6Log H Q,r6Log H D,r6Log H R,0,r6Log H R,4*r6η,0,
      hp.exponent,r6_log_nn hs.qpos,r6_log_nn hs.dpos,r6_log_nn hs.rpos,hq,hd,hr,hhigh,
      Or.inr ⟨le_of_not_gt ht',rfl,rfl,rfl,rfl⟩⟩
    refine ⟨y,hN,hQ,hD,hR,?_,?_,?_,?_,hm,hm'⟩
    · simp [r5DispShort,ht',r5WSize,y]
    · simpa [r5DispShort,ht',r5WSize,y] using hR
    · simp only [r4ZeroE,r4E,ht',↓reduceIte,y,r6η]
      rw [show (4:ℝ)*(1/1000000) = 4/1000000 by norm_num]
      exact Nat.le_ceil _
    · simp only [r4ZeroE,r4E,ht',↓reduceIte,y,r6η]
      rw [show (4:ℝ)*(1/1000000) = 4/1000000 by norm_num]
      exact ((r6_exact H (4/1000000)).plus (r6_unit H) le_rfl (by norm_num)).of_le
        (by positivity) (Nat.ceil_lt_add_one (by positivity)).le

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6LogLengths

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {H M N Q D R e C : ℕ} {s : Bool} {x : R6Axis}
  [hh : R6Large H]

theorem r6_fit_e (h : R6Fit H M N Q D R s x) (he : e ∈ r4Aux H N) :
    (H:ℝ)^x.a ≤ e ∧ R6Up H e (x.a+2*r6ι) := by
  have ha := r4_zero_aux_mem he
  refine ⟨h.e.trans (Nat.cast_le.mpr ha.1),?_⟩
  have ht := (r6_cst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times h.e'
  exact (ht.of_le (Nat.cast_nonneg e) (by exact_mod_cast ha.2)).raise (by linarith)

theorem r6_fit_F (h : R6Fit H M N Q D R s x) (hg : R6DispRanges H M N Q D R ((H:ℝ)^r6η)) :
    R6Up H (r6DispF N Q D (r4ZeroE H N)) x.f := by
  have hc := (r6_cst (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).times (r6_from_eq h.n)
  have hv := hc.over (r6_lower_mul (r6_lower_mul h.q.le h.d.le) h.e)
  exact (hv.of_le (by positivity) hg.f_upper).raise (by unfold R6Axis.f r6ι;linarith)

theorem r6_fit_B (h : R6Fit H M N Q D R s x) :
    R6Up H (r6DispB M Q D R ((H:ℝ)^r6η)) x.b := by
  have hc := (r6_cst (by norm_num : (0:ℝ) ≤ 32) (by norm_num)).times (r6_from_eq h.q)
  have hv := (r6_exact H r6η).times
    ((((hc.times (r6_from_eq h.d)).times (r6_from_eq h.r)).times (r6_from_eq h.r)).over h.ml)
  have h' := hv.plus (r6_unit H) (c := x.b-r6ι)
    (by unfold R6Axis.b; linarith [x.u0,show 0 < r6ι by unfold r6ι; norm_num])
    (by linarith [x.b0])
  exact (h'.of_le (Nat.cast_nonneg _) (Nat.ceil_lt_add_one hv.nn).le).raise (by linarith)

theorem r6_fit_M' (h : R6Fit H M N Q D R s x)
    (he : e ∈ r4Aux H N) (hc : C ≤ 3*(N*r5WSize s R)) :
    R6Up H (r6DispM N e C (r5WSize (!s) R) ((H:ℝ)^r6η)) x.y := by
  have hn : 0 < N := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.n)
  have h₀ := (r6_cst (by norm_num : (0:ℝ) ≤ 24) (by norm_num)).times (r6_exact H r6η)
  have hv := ((h₀.times (r6_fit_e h he).2).times (r6_from_eq h.r)).times (r6_from_eq h.t)
  exact (hv.of_le (Nat.cast_nonneg _) (r6_secondary_sharp s hn
    (Real.rpow_pos_of_pos r6_pos _) hc)).raise (by unfold R6Axis.y r6ι;linarith)

theorem r6_fit_C (h : R6Fit H M N Q D R s x) (hc : C ≤ 3*(N*r5WSize s R)) :
    R6Up H C (x.n+x.w+r6ι) := by
  have hv := (r6_cst (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).times
    ((r6_from_eq h.n).times (r6_from_eq h.w))
  exact (hv.of_le (Nat.cast_nonneg _) (by exact_mod_cast hc)).raise (by linarith)

theorem r6_fit_box (h : R6Fit H M N Q D R s x) (hc : C ≤ 3*(N*r5WSize s R)) :
    R6Up H (r6BoxL H R C) x.l := by
  have hR : (H:ℝ)^(x.r*2) ≤ (R:ℝ)^2 := by
    rw [mul_two,Real.rpow_add r6_pos,h.r,sq]
  have hv := (r6_exact H (1/10000)).times
    ((((r6_fit_C h hc).power 2).over hR).realPower (by norm_num : (0:ℝ) ≤ 1/9))
  exact hv.raise (by unfold R6Axis.l r6ι;norm_num;linarith)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6LogSlow

-/
section
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform SchwartzMap
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r6_ιpos : 0 < r6ι := by unfold r6ι;norm_num

theorem r6_ηpos : 0 < r6η := by unfold r6η;norm_num

theorem r6_large : ∀ᶠ H : ℕ in atTop, R6Large H := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_gt_atTop 1,ht.eventually
    ((tendsto_rpow_atTop r6_ιpos).eventually_ge_atTop 64)] with H h h'
  exact ⟨h,h'⟩

theorem r6_tau_slow (j : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ m : ℕ, R6Up H m 10 → R6Up H ((r3Tau m:ℝ)^j) r6ι := by
  let a := r6ι / ((j:ℝ)+1)
  have ha : 0 < a := div_pos r6_ιpos (by positivity)
  obtain ⟨C,hC,hc⟩ := divisors_completion_loss (div_pos ha (by norm_num : (0:ℝ)<20))
  filter_upwards [r6_large,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((tendsto_rpow_atTop (div_pos ha (by norm_num : (0:ℝ)<2))).eventually_ge_atTop C)]
    with H hh hH m hm
  letI : R6Large H := hh
  have hτ : R6Up H (r3Tau m) a := by
    refine ⟨by positivity,?_⟩
    by_cases h : (Icc 1 m).Nonempty
    · obtain ⟨n,hn,he⟩ := exists_mem_eq_sup (Icc 1 m) h (fun v : ℕ => v.divisors.card)
      rw [r3Tau,he]
      have hn' := (mem_Icc.mp hn).1
      have hL := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn')
      have h' : R6Up H C (a/2) := ⟨hC.le,hH⟩
      have hk := hm.of_le (Nat.cast_nonneg n) (Nat.cast_le.mpr (mem_Icc.mp hn).2)
      have h'' := h'.times (hk.realPower (div_pos ha (by norm_num : (0:ℝ)<20)).le)
      exact (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 3+2*Real.log n)).trans
        ((hc n hn').trans (h''.raise (b := a) (by linarith)).le)
    · rw [r3Tau,not_nonempty_iff_eq_empty.mp h,Finset.sup_empty]
      change ((0:ℕ):ℝ) ≤ _
      positivity
  refine (hτ.power j).raise ?_
  have hh' : a*((j:ℝ)+1) = r6ι := div_mul_cancel₀ _ (by positivity)
  linarith

structure R6Slow (H k J : ℕ) : Prop where
  tau : ∀ m : ℕ, R6Up H m 10 → R6Up H (r3Tau m) r6ι
  tauJ : ∀ m : ℕ, R6Up H m 10 → R6Up H ((r3Tau m:ℝ)^J) r6ι
  log : R6Up H (Real.log H) r6ι
  index : R6Up H (2*(k:ℝ)+1) r6ι
  integral : R6Up H ‖𝓕 (r5DispersionSchwartzTest : ℝ → ℂ) 0‖ r6ι

theorem r6_slow (J : ℕ) : ∀ᶠ k : ℕ in atTop, R6Slow (2^k) k J := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [ht.eventually (r6_tau_slow 1),ht.eventually (r6_tau_slow J),
    hu.eventually (abl_eventually_logPower_mul_le_rpow 1 (C := 1) one_pos r6_ιpos),
    hu.eventually (abl_eventually_logPower_mul_le_rpow 1 (C := 3/Real.log 2) (by positivity) r6_ιpos),
    hu.eventually ((tendsto_rpow_atTop r6_ιpos).eventually_ge_atTop
      ‖𝓕 (r5DispersionSchwartzTest : ℝ → ℂ) 0‖),eventually_ge_atTop 1] with k h₁ hj hL hK hI hk
  have hl : Real.log ((↑(2^k:ℕ)):ℝ) = k*Real.log 2 := by push_cast;rw [Real.log_pow]
  refine ⟨fun m hm => by simpa only [pow_one] using h₁ m hm,hj,
    ⟨by rw [hl];positivity,?_⟩,⟨by positivity,?_⟩,⟨norm_nonneg _,hI⟩⟩
  · simpa only [Function.comp_apply,pow_one,one_mul] using hL
  · change 3/Real.log 2 * Real.log ((↑(2^k:ℕ)):ℝ)^1 ≤ _ at hK
    rw [pow_one,hl,show 3/Real.log 2 * (k*Real.log 2) = 3*k by field_simp] at hK
    exact (by linarith [show (1:ℝ) ≤ k by exact_mod_cast hk] : 2*(k:ℝ)+1 ≤ 3*k).trans hK

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6CostEnergy

-/
set_option maxHeartbeats 800000 in
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {H M N Q D R F B K T e C k J : ℕ} {s : Bool} {x : R6Axis}
  [hh : R6Large H]

theorem r6_real_height (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (hr : R6Up H R x.r) (ht : R6Up H T x.t) (hw : R6Up H K x.w) :
    R6Up H (r3Height B F R T K) 8 := by
  have h₁ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num))).times (hr.power 2)
  have h₂ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num))).times (ht.power 2)
  have h₃ := ((((((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num))).times hf).times hb).times hw).times h₂)
  have ht' : x.t ≤ 1/4 := by linarith [x.r2,x.w0,x.wt]
  have h₄ := h₁.plus h₂ (c := 2) (by norm_num [r6ι];linarith [x.r2]) (by norm_num [r6ι];linarith)
  have h₅ := h₄.plus h₃ (c := 7) (by norm_num [r6ι])
    (by norm_num [r6ι];linarith [x.r2,x.b2,x.f2,x.wt,x.t0])
  unfold r3Height
  push_cast
  exact h₅.raise (by norm_num [r6ι])

theorem r6_log_factor {X : ℕ} (hl : R6Slow H k J) (hX : 0 < X)
    (hx : R6Up H X 1) : R6Up H (1+Real.log X) (2*r6ι) := by
  have h₁ : (X:ℝ) ≤ H := by simpa only [Real.rpow_one] using hx.le
  have h₂ := hl.log.of_le (Real.log_nonneg (show 1 ≤ (X:ℝ) by exact_mod_cast hX))
    (Real.log_le_log (by positivity) h₁)
  exact ((r6_unit H).plus h₂ r6_ιpos.le le_rfl).raise (by linarith)

theorem r6_energy (hl : R6Slow H k J) (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (hr : (H:ℝ)^x.r = R) (ht : (H:ℝ)^x.t = T) (hw : R6Up H K x.w) :
    R6Up H (Real.sqrt (r3Energy B F R T K)) (x.f/2+x.b+x.r+x.t+15*r6ι) := by
  have hR := r6_from_eq hr
  have hT := r6_from_eq ht
  have hX := hl.tau _ ((r6_real_height hf hb hR hT hw).raise (by norm_num))
  have h₁ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times hR
  have h₂ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times hT
  have h₃ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times hb
  have hr' : 0 < R := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq hr)
  have ht' : 0 < T := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq ht)
  have h₄ := r6_log_factor (X := 2*R) hl (by positivity)
    (by push_cast;exact h₁.raise (by unfold r6ι;linarith [x.r2]))
  have h₅ := r6_log_factor (X := 2*T) hl (by positivity)
    (by push_cast;exact h₂.raise (by unfold r6ι;linarith [x.r2,x.w0,x.wt]))
  have h₆ := (h₁.power 2).times (h₂.power 2)
  have h₇ := ((h₃.over (r6_lower_mul hr.le ht.le)).times
    ((h₁.power 2).times h₄)).times ((h₂.power 2).times h₅)
  have h₈ := h₆.plus h₇ (c := 2*x.r+2*x.t+9*r6ι)
    (by norm_num;linarith [r6_ιpos]) (by norm_num;linarith [x.b2])
  have h₉ := ((hX.power 4).times ((hf.times (h₃.power 2)).times h₈)).root
  exact h₉.raise (by norm_num;linarith [r6_ιpos])

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6CostGeo

-/
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {H M N Q D R F B K T e C k J : ℕ} {s : Bool} {x : R6Axis}
  [hh : R6Large H]

theorem r6_cost_off (hk : H = 2^k) (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (he : e ∈ r4Aux H N) (hc : C ≤ 3*(N*r5WSize s R)) :
    R6Up H (r6OffCost F B R (r5WSize (!s) R) (r5WSize s R) e k
      (r6DispM N e C (r5WSize (!s) R) ((H:ℝ)^r6η)) N (1/(H:ℝ)^2) (2*r6BoxL H R C))
      (x.z-1598*r6ι) := by
  have hR := r6_from_eq h.r
  have hT := r6_from_eq h.t
  have hN := r6_from_eq h.n
  have hW := r6_from_eq h.w
  have hE := (r6_fit_e h he).1
  have hX := r6_real_height hf hb hR hT hW
  have hY : R6Up H (2^k:ℕ) 1 := by rw [← hk];exact ⟨by positivity,by simp⟩
  have hτ := hl.tau (2^k*r3Height B F R (r5WSize (!s) R) (r5WSize s R))
    (by rw [Nat.cast_mul];exact (hY.times hX).raise (by norm_num))
  have hc₆ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 64) le_rfl
  have h₁ := ((((hc₆.times hf).times (hb.power 2)).times (hR.power 2)).times (hT.power 2)).times
    (((((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (hN.times hl.integral)).over hE).times hτ)
  have h₂ := h₁.raise (b := x.z-1600*r6ι) (by norm_num;linarith only [x.zero,r6_ιpos])
  have h₃ := r6_energy hl hf hb h.r h.t hW
  have h₄ := (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r6_fit_box h hc)).times (r6_fit_M' h he hc).root
  have h₅ := hl.index.of_le (by positivity : (0:ℝ) ≤ k+1) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h₆ := ((((hN.times (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times hR)).over hE).times
    ((((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (h₅.power 2)).times h₄)).times ((((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num))).times hR).times hT)).times h₃
  have h₇ := h₆.raise (b := x.z-1600*r6ι) (by norm_num;linarith only [x.spectral,r6_ιpos])
  have h₈ : R6Up H (1/(H:ℝ)^2) (0-2) :=
    (r6_unit H).over (by norm_num : (H:ℝ)^(2:ℝ) ≤ (H:ℝ)^2)
  have h₉ := h₈.plus h₇ (by unfold r6ι;linarith [x.z0]) le_rfl
  exact (h₂.plus h₉ (by linarith only [r6_ιpos]) le_rfl).raise (by linarith)

theorem r6_cost_geo (hk : H = 2^k) (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (he : e ∈ r4Aux H N) (hc : C ≤ 3*(N*r5WSize s R)) :
    R6Up H (r6GeoCost s N R e F B C k
      (r6DispM N e C (r5WSize (!s) R) ((H:ℝ)^r6η)) (1/(H:ℝ)^2) (2*r6BoxL H R C))
      (x.z-1596*r6ι) := by
  have hR := r6_from_eq h.r
  have hT := r6_from_eq h.t
  have hN := r6_from_eq h.n
  have hE := (r6_fit_e h he).1
  have hX := (hb.times (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times hR)).times (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times hT)
  have hτ := hl.tau (B * (2*R) * (2*r5WSize (!s) R))
    (by push_cast; exact hX.raise (by unfold r6ι;linarith [x.b2,x.r2,x.wt,x.w0]))
  have h₁ := (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r6_fit_C h hc)).plus (r6_unit H) le_rfl
    (by linarith [x.w0,x.nr.1,r6_ιpos])
  have h₃ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  have h₄ := ((h₃.times hN).over hE).of_le (Nat.cast_nonneg (α := ℝ) ((3*N)/e))
    (by refine Nat.cast_div_le.trans ?_;push_cast;exact le_rfl)
  have h₅ := h₄.plus (r6_unit H) le_rfl (by linarith [x.n1,r6_ιpos])
  have h₆ := h₁.times h₅
  have h₇ : R6Up H (((2*C+1)*((3*N)/e+1):ℕ):ℝ) (x.n+x.w+x.n-x.a+5*r6ι) := by
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    exact h₆.raise (by linarith)
  have h₈ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have h₉ := (((((h₈.times hf).times hb).times hR).times hT).times (hτ.power 2)).times h₇
  have h₁₀ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r6_cost_off hk hl h hf hb he hc)
  exact (h₉.plus h₁₀ (by norm_num;linarith only [x.diag,r6_ιpos]) le_rfl).raise (by linarith)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispRapid

-/
section
open Filter Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r6_tail_scale (G : 𝓢(ℝ, ℂ)) (j : ℕ) (X L δ : ℝ) :
    r3TailCost G j X L δ = r3TailCost G j 1 1 1 * X * L / δ^j := by
  unfold r3TailCost
  rw [one_pow,div_one]
  ring

theorem r6_tail_rapid (G : 𝓢(ℝ, ℂ)) (T a b : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ j : ℕ, ∀ᶠ H : ℕ in atTop, ∀ X L : ℝ,
      0 ≤ X → X ≤ (H:ℝ)^a → 0 ≤ L → L ≤ (H:ℝ)^b →
      r3TailCost G j X L ((H:ℝ)^η) ≤ 1/(H:ℝ)^T := by
  obtain ⟨j,hj⟩ := exists_nat_gt (((1+a+b+T:ℕ):ℝ)/η)
  have hpow : ((1+a+b+T:ℕ):ℝ) ≤ η*j := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hη).mp hj).le
  refine ⟨j,?_⟩
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_ge_atTop 1,ht.eventually_ge_atTop (r3TailCost G j 1 1 1)]
    with H hH hC X L hx hX hl hL
  change (1:ℝ) ≤ H at hH
  change r3TailCost G j 1 1 1 ≤ (H:ℝ) at hC
  have h := zero_lt_one.trans_le hH
  rw [r6_tail_scale,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (H:ℝ) * (H:ℝ)^a * (H:ℝ)^b * (H:ℝ)^T := by gcongr
    _ = (H:ℝ)^((1+a+b+T:ℕ):ℝ) := by
      rw [Real.rpow_natCast,pow_add,pow_add,pow_add,pow_one]
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast h.le]
      exact Real.rpow_le_rpow_of_exponent_le hH hpow

theorem r6_tail_cost (G : 𝓢(ℝ, ℂ)) (T a b c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ j : ℕ, ∀ᶠ H : ℕ in atTop, ∀ W X L : ℝ,
      0 ≤ W → W ≤ (H:ℝ)^c → 0 ≤ X → X ≤ (H:ℝ)^a → 0 ≤ L → L ≤ (H:ℝ)^b →
      W * r3TailCost G j X L ((H:ℝ)^η) ≤ 1/(H:ℝ)^T := by
  obtain ⟨j,hj⟩ := r6_tail_rapid G (T+c) a b hη
  refine ⟨j,?_⟩
  filter_upwards [hj,eventually_gt_atTop 0] with H h hH W X L hw hW hx hX hl hL
  refine (mul_le_mul hW (h _ _ hx hX hl hL) ?_ (by positivity)).trans_eq ?_
  · unfold r3TailCost
    have := apply_nonneg (SchwartzMap.seminorm ℝ (j+2) 0) (𝓕 G)
    exact mul_nonneg (div_nonneg (by positivity) (by positivity))
      (tsum_nonneg fun _ => by positivity)
  · rw [pow_add]
    field_simp

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispPoly

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {H M N Q D R F B E e C : ℕ} {s : Bool} {δ : ℝ}

theorem r6_cut_pos (hn : 0 < N) (hm : 0 < M) (hq : 0 < Q) (hd : 0 < D) (hr : 0 < R)
    (he : 0 < E) (hδ : 0 < δ) :
    0 < r6DispF N Q D E ∧ 0 < r6DispB M Q D R δ := by
  unfold r6DispF r6DispB r5LengthCap
  exact ⟨Nat.ceil_pos.mpr (by positivity),Nat.ceil_pos.mpr (by positivity)⟩

theorem r6_cuts_upper (hr : 0 < R) (hf : 0 < F) (hb : 0 < B)
    (hfb : 4*F*B*r5WSize s R*(4*(r5WSize (!s) R)^2) ≤ H) : F ≤ H ∧ B ≤ H := by
  have h' := (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide : 0 < 4)
    (pow_pos (r5_wsize_pos (!s) hr) 2))).trans hfb
  have h'' := (Nat.le_mul_of_pos_right _ (r5_wsize_pos s hr)).trans h'
  exact ⟨(Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
    ((Nat.le_mul_of_pos_right _ hb).trans h''), (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (by decide : 0 < 4) hf)).trans h''⟩

theorem r6_W_card (s : Bool) (H R : ℕ) (hr : 0 < R) : (r5W s H R).card ≤ R := by
  cases s
  · simp [r5W]
    exact hr
  · exact (card_filter_le _ _).trans ((card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega))

theorem r6_first_poly (hH : 64 ≤ H) (hr : 0 < R) (hq : Q ≤ H) (hR : R ≤ H)
    (hN : N ≤ H) (hF : F ≤ H) (s : Bool) (e : ℕ) :
    (Icc 1 F).card * (r4Band Q).card * (Ioc N (2*N)).card * (r5W s H R).card *
      (r5PhysP s H R e).card ≤ H^12 := by
  have hp : (r5PhysP s H R e).card ≤ H*H := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product]
    exact Nat.mul_le_mul ((r6_W_card true H R hr).trans hR)
      ((r6_W_card (!s) H R hr).trans hR)
  have hw := (r6_W_card s H R hr).trans hR
  have hj : (r4Band Q).card ≤ H := (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
  have hi : (Icc 1 F).card ≤ H := by rw [Nat.card_Icc]; omega
  have hn : (Ioc N (2*N)).card ≤ H := by rw [Nat.card_Ioc]; omega
  calc
    _ ≤ H*H*H*H*(H*H) := by gcongr
    _ = H^6 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)

theorem r6_first_length (hH : 64 ≤ H) (hm : 0 < M) (hq : Q ≤ H) (hd : D ≤ H)
    (hr : R ≤ H) : r5LengthCap M Q D R ≤ (H:ℝ)^8 := by
  have hx : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hu : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have h₁ : (32:ℝ) ≤ H := by exact_mod_cast (by omega : 32 ≤ H)
  refine (div_le_self (by positivity) hx).trans ?_
  calc
    _ ≤ (H:ℝ)*H*H*H*H := by gcongr
    _ = (H:ℝ)^5 := by ring
    _ ≤ _ := pow_le_pow_right₀ hu (by decide)

theorem r6_second_poly (hH : 64 ≤ H) (hr : R ≤ H) (hD : D ≤ H) (hF : F ≤ H)
    (hB : B ≤ H) (hC : C ≤ H^3) (e : ℕ) :
    64*F*B^2*R^2*D^2*(r5CSlot C e).card ≤ H^12 := by
  have hc : (r5CSlot C e).card ≤ H^4 := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc,pow_succ H 3]
    have h₁ : 1 ≤ H^3 := one_le_pow₀ (by omega)
    have := Nat.mul_le_mul_left (H^3) (by omega : 2 ≤ H)
    omega
  calc
    _ ≤ H*H*H^2*H^2*H^2*H^4 := by gcongr
    _ = _ := by ring

theorem r6_second_lengths (hH : 64 ≤ H) (hn : 0 < N) (hD : D ≤ H)
    (he : e ≤ H^2) (hC : C ≤ H^3) :
    let X := 4*D^2*(2*C)
    X ≤ H^8 ∧ ((e*X:ℕ):ℝ)/N ≤ (H:ℝ)^8 := by
  intro X
  have hh : 1 ≤ H := by omega
  have hx : X ≤ H^6 := by
    unfold X
    calc
      _ = 8*D^2*C := by ring
      _ ≤ H*H^2*H^3 := by
        have : 8 ≤ H := by omega
        gcongr
      _ = H^6 := by ring
  have hu : e*X ≤ H^8 := (Nat.mul_le_mul he hx).trans_eq (by ring)
  exact ⟨hx.trans (pow_le_pow_right₀ hh (by decide)),
    (div_le_self (by positivity) (by exact_mod_cast hn : (1:ℝ) ≤ N)).trans
      (by exact_mod_cast hu)⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispTail

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def R6Rapid (H j : ℕ) (δ ε : ℝ) : Prop :=
  ∀ W X L : ℝ, 0 ≤ W → W ≤ (H:ℝ)^12 → 0 ≤ X → X ≤ (H:ℝ)^8 →
    0 ≤ L → L ≤ (H:ℝ)^8 →
    W * r3TailCost r5DispersionSchwartzTest j X L δ ≤ ε

theorem r6_rapid (T : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ j : ℕ, ∀ᶠ H : ℕ in atTop, R6Rapid H j ((H:ℝ)^η) (1/(H:ℝ)^T) :=
  r6_tail_cost r5DispersionSchwartzTest T 8 8 12 hη

variable {H M N Q D R F B e C j : ℕ} {s : Bool} {δ ε : ℝ}

theorem r6_geo_reduced (h : R6Rapid H j δ ε)
    (hH : 64 ≤ H) (hr : 0 < R) (hn : 0 < N) (hR : R ≤ H)
    (hF : F ≤ H) (hB : B ≤ H) (hC : C ≤ H^3) (he : e ≤ H^2) (k M : ℕ) (L : ℝ) :
    r5GeoCost s N R e F B C k M j δ L ≤ r6GeoCost s N R e F B C k M ε L := by
  let T := r5WSize (!s) R
  have hT : T ≤ H := (r6_T_size s hr).2.1.trans hR
  have hw := r6_second_poly hH hR hT hF hB hC e
  obtain ⟨hx,hl⟩ := r6_second_lengths hH hn hT he hC
  let X := 4*T^2*(2*C)
  have ht := h (64*(F:ℝ)*B^2*R^2*T^2*(r5CSlot C e).card) X (((e*X:ℕ):ℝ)/N)
    (by positivity) (by exact_mod_cast hw) (Nat.cast_nonneg _) (by exact_mod_cast hx)
    (by positivity) hl
  simp only [r5GeoCost,r6GeoCost,r3OffCost,r6OffCost,one_mul,mul_one]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (add_le_add ?_ le_rfl)) (by norm_num))
  rw [← mul_assoc]
  exact ht

theorem r6_phys_reduced (h : R6Rapid H j δ ε)
    (hH : 64 ≤ H) (hm : 0 < M) (hr : 0 < R)
    (hq : Q ≤ H) (hd : D ≤ H) (hR : R ≤ H) (hN : N ≤ H) (hF : F ≤ H)
    (d e : ℕ) (U V : ℝ) {Z Z' : ℝ} (hz : Z ≤ Z') :
    r5PhysCost s H M N Q D R d e F j U V δ Z ≤ r6PhysCost s H M N Q R d F U V ε Z' := by
  have hw := r6_first_poly hH hr hq hR hN hF s e
  have hu : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have ht := h (((Icc 1 F).card:ℝ)*(r4Band Q).card*(Ioc N (2*N)).card*(r5W s H R).card*
    (r5PhysP s H R e).card) 1 (r5LengthCap M Q D R) (by positivity) (by exact_mod_cast hw)
    zero_le_one (one_le_pow₀ hu) (by unfold r5LengthCap; positivity)
    (r6_first_length hH hm hq hd hR)
  unfold r5PhysCost r6PhysCost
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · unfold r5CSCost
    gcongr
  · unfold r5TruncCost
    rw [← mul_assoc]
    exact ht

theorem r6_color_mono (s : Bool) (H N R e : ℕ) {f g : ℕ → ℝ}
    (h : ∀ C ∈ r5Centers (N*r5WSize s R), f C ≤ g C) :
    r5SquareBound s H N R e f ≤ r5SquareBound s H N R e g :=
  sum_le_sum fun C hc => mul_le_mul_of_nonneg_left (h C hc) (sq_nonneg _)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispLocal

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

def R6LocalBoxes (k M N Q D R : ℕ) (δ : ℝ) (L : ℕ → ℕ → ℝ) : Prop :=
  let H : ℕ := 2^k
  let s := r5DispShort H N
  let F := r6DispF N Q D (r4ZeroE H N)
  let B := r6DispB M Q D R δ
  ∀ e ∈ r4Aux H N, ∀ [NeZero e], ∀ C ∈ r5Centers (N*r5WSize s R),
    ∀ U ⊆ r5PhysP s H R e, (∀ r ∈ U, ∀ r' ∈ U, (r.1*r'.1).Coprime (r.2*r'.2)) →
    ∀ ξ : ℤ → ℕ × ℕ → ℂ, (∀ n ∈ r3SignedFrequencies B, ∀ r ∈ U, ‖ξ n r‖ ≤ 1) →
    ∀ t : ℤ, t = 1 ∨ t = -1 → ∀ p ∈ r3Rows (r3J B (Icc 1 F) U t),
    ∀ τ : ℤ, τ = 1 ∨ τ = -1 → ∀ u ∈ range (k+1), ∀ v ∈ range (k+1),
      r3Width u ≤ r6DispY N e C δ p.2 →
      r3Width v ≤ (↑(4*F*B*r5WSize s R*p.2:ℕ):ℝ) →
      let S := r3Bucket (Icc 1 ⌊r6DispY N e C δ p.2⌋₊) u
      let V := r3Bucket (r3Heights (r3J B (Icc 1 F) U t) p) v
      let b := r3DispRight (r3β B (Icc 1 F) U t ξ) p
      r6LocalEstimate k p.1 p.2 e N C t τ (r3Width u) (r3Width v) S V
        (r3DispLeft e p.2 τ) b (L e C)

set_option maxHeartbeats 1000000 in
theorem r6_good_with_ranges {k M N Q D R J P : ℕ} {A₀ A : ℕ → ℝ}
    {ell : ℕ → ℕ → ℂ} {δ : ℝ} (j : ℕ) (L : ℕ → ℕ → ℝ)
    (hp : R4Physical (2^k) P M N A₀ A)
    (hsc : R4Scale (2^k) (r4X (2^k) N) Q D R) (hv : R4Lambda J D R (2^k) ell)
    (hδ : 0 < δ) (h : R6DispRanges (2^k) M N Q D R δ)
    (hl : ∀ e C, 0 ≤ L e C)
    (hbox : R6LocalBoxes k M N Q D R δ L) :
    let H : ℕ := 2^k
    let s := r5DispShort H N
    let F := r6DispF N Q D (r4ZeroE H N)
    let B := r6DispB M Q D R δ
    r5GoodCost H M N Q D R A ell ≤
      ∑ d ∈ r4Ds H D, ∑ e ∈ r4Aux H N,
        2*r5PhysCost s H M N Q D R d e F j (r5DispU H N) (r5DispV J D R) δ
          (r5SquareBound s H N R e
            (fun C => r5GeoCost s N R e F B C k (r6DispM N e C (r5WSize (!s) R) δ)
              j δ (2*L e C))) := by
  intro H s F B
  refine r5_good_geo j j (fun e C => r6DispY N e C δ)
    (fun e C => r6DispM N e C (r5WSize (!s) R) δ) (fun e C => 2*L e C)
    hp hsc hv h.f_lower hδ h.first hδ h.nlarge h.height ?_ ?_
  · intro e he C hc
    refine ⟨mul_nonneg (by norm_num) (hl _ _),h.second _ he _ hc,?_⟩
    intro σ hσ
    exact ⟨le_rfl,Nat.floor_mono (r6_Y_mono N e C hδ (mem_Icc.mp hσ).2)⟩
  · intro e he inst C hc U hu hx ξ hξ t ht p hp' τ hτ u hu' v hv'
    exact r6_local_apply (ξ := ξ) (C := C) (τ := τ) h he hsc.rpos hu hx hp' hu' hv' (hl _ _)
      (hbox e he C hc U hu hx ξ hξ t ht p hp' τ hτ u hu' v hv')

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispMain

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

set_option maxHeartbeats 850000 in
theorem r6_good_remove {k M N Q D R J P j : ℕ} {A₀ A : ℕ → ℝ}
    {ell : ℕ → ℕ → ℂ} {δ : ℝ} (T : ℕ) (L : ℕ → ℕ → ℝ)
    (hp : R4Physical (2^k) P M N A₀ A)
    (hsc : R4Scale (2^k) (r4X (2^k) N) Q D R) (hv : R4Lambda J D R (2^k) ell)
    (hδ : 0 < δ) (h : R6DispRanges (2^k) M N Q D R δ)
    (hH : 64 ≤ (2^k:ℕ)) (ht : R6Rapid (2^k) j δ (1/((2^k:ℕ):ℝ)^T))
    (hl : ∀ e C, 0 ≤ L e C) (hbox : R6LocalBoxes k M N Q D R δ L) :
    r5GoodCost (2^k) M N Q D R A ell ≤ r6DispCost (2^k) M N Q D R J k T δ L := by
  let H : ℕ := 2^k
  let s := r5DispShort H N
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hm := hn.trans_le hp.order
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N hm).trans hp.upper
  have hR : R ≤ H := (Nat.le_mul_of_pos_left R (by decide : 0 < 2)).trans h.rmax
  have he' := r4_zero_e_pos (by positivity : 0 < (2^k:ℕ)) N
  have hqd : Q*D ≤ H := ((Nat.le_mul_of_pos_right _ he').trans h.qde).trans hN
  have hq := (Nat.le_mul_of_pos_right _ hsc.dpos).trans hqd
  have hd := (Nat.le_mul_of_pos_left _ hsc.qpos).trans hqd
  have hE : r4ZeroE H N ≤ H :=
    ((Nat.le_mul_of_pos_left _ (Nat.mul_pos hsc.qpos hsc.dpos)).trans h.qde).trans hN
  obtain ⟨hf,hb⟩ := r6_cut_pos hn hm hsc.qpos hsc.dpos hsc.rpos he' hδ
  obtain ⟨hF,hB⟩ := r6_cuts_upper hsc.rpos hf hb h.height
  have h₂ : 2 ≤ H := (by decide : 2 ≤ 64).trans hH
  have h₃ : 3 ≤ H := (by decide : 3 ≤ 64).trans hH
  refine (r6_good_with_ranges j L hp hsc hv hδ h hl hbox).trans ?_
  refine sum_le_sum fun d _ => sum_le_sum fun e he => ?_
  refine mul_le_mul_of_nonneg_left (r6_phys_reduced ht hH hm hsc.rpos hq hd hR hN hF
    d e _ _ (r6_color_mono s H N R e ?_)) (by norm_num)
  intro C hc
  have hc' := (r5_centers_range h.nlarge hc).2.2
  have hC : C ≤ H^3 :=
    hc'.trans ((Nat.mul_le_mul h₃ (Nat.mul_le_mul hN
      ((r6_T_size s hsc.rpos).1.trans hR))).trans_eq (by ring))
  have he'' : e ≤ H^2 :=
    (r4_zero_aux_mem he).2.trans ((Nat.mul_le_mul h₂ hE).trans_eq (sq H).symm)
  exact r6_geo_reduced ht hH hsc.rpos hn hR hF hB hC he'' _ _ _

theorem r6_good_main (T : ℕ) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/1000) :
    ∀ᶠ k : ℕ in atTop,
    let H : ℕ := 2^k
    ∀ (J P M N Q D R : ℕ) (A₀ A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
    R4Physical H P M N A₀ A → R4Scale H (r4X H N) Q D R → R4Lambda J D R H ell →
    ∀ L : ℕ → ℕ → ℝ, (∀ e C, 0 ≤ L e C) → R6LocalBoxes k M N Q D R ((H:ℝ)^η) L →
    r5GoodCost H M N Q D R A ell ≤ r6DispCost H M N Q D R J k T ((H:ℝ)^η) L := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨j,hj⟩ := r6_rapid T hη
  filter_upwards [ht.eventually r6_disp_ranges,ht.eventually hj,ht.eventually_ge_atTop 64]
    with k hs htail hH
  intro H J P M N Q D R A₀ A ell hp hsc hv L hl hbox
  have h₁ : (1:ℝ) ≤ H := by exact_mod_cast (by positivity : 0 < (2^k:ℕ))
  have h₂ : 0 < (H:ℝ)^η := Real.rpow_pos_of_pos (zero_lt_one.trans_le h₁) _
  have h := hs P M N Q D R A₀ A hp hsc _ h₂ (Real.rpow_le_rpow_of_exponent_le h₁ hη')
  exact r6_good_remove T L hp hsc hv h₂ h hH htail hl hbox

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6CostSquare

-/
set_option maxHeartbeats 700000 in
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {H M N Q D R F B K T e C k J : ℕ} {s : Bool} {x : R6Axis}
  [hh : R6Large H]

theorem r6_sum_up {ι : Type*} {I : Finset ι} {f : ι → ℝ} {a b : ℝ}
    (hi : R6Up H I.card a) (hf : ∀ i ∈ I, R6Up H (f i) b) :
    R6Up H (∑ i ∈ I, f i) (a+b) := by
  refine (hi.times (r6_exact H b)).of_le (sum_nonneg fun i h => (hf i h).nn) ?_
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum fun i h => (hf i h).le)

theorem r6_color_cost (hk : H = 2^k) (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (e : ℕ) : R6Up H (r5ColorCost s H R e) (4*r6ι) := by
  have hR := r6_from_eq h.r
  have hT := r6_from_eq h.t
  have hτ := hl.tau (4*R*r5WSize (!s) R)
    (by push_cast; exact ((((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num))).times hR).times hT).raise (by unfold r6ι;linarith [x.r2,x.wt,x.w0]))
  have hr : 0 < R := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.r)
  have hr' : R ≤ H := Nat.cast_le.mp (by
    simpa only [Real.rpow_one] using (hR.raise (b := 1) (by linarith [x.r2])).le)
  have hp : (r5PhysP s H R e).card ≤ 2^(2*k) := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product,mul_comm 2 k,pow_mul,← hk,sq]
    exact Nat.mul_le_mul ((r6_W_card true H R hr).trans hr') ((r6_W_card (!s) H R hr).trans hr')
  have hi := Nat.log_mono_right (b := 2) hp
  rw [Nat.log_pow (by decide)] at hi
  have hi' := hl.index.of_le (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (r5PhysP s H R e).card+1))
    (by exact_mod_cast Nat.add_le_add_right hi 1)
  unfold r5ColorCost
  rw [Nat.cast_mul]
  exact ((hτ.times hi').power 2).raise (by norm_num;linarith)

theorem r6_centers (X : ℕ) : R6Up H (r5Centers X).card r6ι := by
  have h : (r5Centers X).card ≤ 3 := by
    unfold r5Centers
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans ?_) 1)
    simp
  exact r6_cst (by positivity) (by exact_mod_cast h.trans (by decide : 3 ≤ 64))

theorem r6_cost_square (hk : H = 2^k) (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (hn : 20 ≤ N*r5WSize s R) (he : e ∈ r4Aux H N) :
    R6Up H (r5SquareBound s H N R e (fun C =>
      r6GeoCost s N R e F B C k
      (r6DispM N e C (r5WSize (!s) R) ((H:ℝ)^r6η)) (1/(H:ℝ)^2) (2*r6BoxL H R C)))
      (x.z-1591*r6ι) := by
  unfold r5SquareBound
  rw [show x.z-1591*r6ι = r6ι+(4*r6ι+(x.z-1596*r6ι)) by ring]
  exact r6_sum_up (r6_centers _) fun C hc => (r6_color_cost hk hl h e).times
    (r6_cost_geo hk hl h hf hb he (r5_centers_range hn hc).2.2)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6CostPhys

-/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {H M N Q D R F B K T e C k J : ℕ} {s : Bool} {x : R6Axis}
  [hh : R6Large H]

variable {Z : ℝ} {d : ℕ}

theorem r6_disp_uv (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x) :
    R6Up H ((r5DispU H N)^2*(r5DispV J D R)^2) (24*r6ι) := by
  have hn := hl.tau (2*N) (by push_cast; exact (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r6_from_eq h.n)).raise (by unfold r6ι; linarith [x.nr.2]))
  have hd := hl.tauJ (2*D) (by push_cast; exact (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r6_from_eq h.d)).raise (by have := x.d1;unfold r6η at this;unfold r6ι;linarith))
  have hr := hl.tauJ (2*R) (by push_cast; exact (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r6_from_eq h.r)).raise (by unfold r6ι;linarith [x.r2]))
  have hu := (r6_unit H).plus ((hl.log.times hn).power 4)
    (by norm_num;linarith [r6_ιpos]) le_rfl
  have hv := (r6_unit H).plus (hd.times hr) (by linarith [r6_ιpos]) le_rfl
  exact ((hu.power 2).times (hv.power 2)).raise (by norm_num;linarith)

theorem r6_band_card (W : ℕ) : (r4Band W).card ≤ W :=
  (card_filter_le _ _).trans (by rw [Nat.card_Ico];omega)

theorem r6_slot_card (s : Bool) (H R : ℕ) : (r5W s H R).card ≤ r5WSize s R := by
  cases s
  · simp [r5W,r5WSize]
  · exact (card_filter_le _ _).trans (r6_band_card R)

theorem r6_cost_cs (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hf : R6Up H F x.f) (hd : d ∈ r4Ds H D) (hz : R6Up H Z (x.z-1591*r6ι)) :
    R6Up H (r5CSCost (4*N*r5WSize s R) d M ((R:ℝ)*r5WSize (!s) R) ((Q:ℝ)*r5WSize s R)
      ((H:ℝ)/((M:ℝ)*N)) Z (Icc 1 F) (r4Band Q) (Ioc N (2*N)) (r5W s H R))
      (x.v-x.d-x.a-780*r6ι) := by
  have hN := r6_from_eq h.n
  have hW := r6_from_eq h.w
  have hτ := hl.tau (4*N*r5WSize s R)
    (by push_cast;exact ((((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num))).times hN).times hW).raise (by unfold r6ι;linarith [x.nr.2,x.wt,x.t0,x.r2]))
  have h₁ := hf.of_le (Nat.cast_nonneg (Icc 1 F).card)
    (Nat.cast_le.mpr (by rw [Nat.card_Icc];omega))
  have h₂ := (r6_from_eq h.q).of_le (Nat.cast_nonneg (r4Band Q).card)
    (Nat.cast_le.mpr (r6_band_card Q))
  have h₃ := hN.of_le (Nat.cast_nonneg (Ioc N (2*N)).card)
    (Nat.cast_le.mpr (by rw [Nat.card_Ioc];omega))
  have h₄ := hW.of_le (Nat.cast_nonneg (r5W s H R).card)
    (Nat.cast_le.mpr (r6_slot_card s H R))
  have h₅ := ((((h₁.times h₂).times h₃).times h₄).times (hτ.times hz)).root
  have hD : (H:ℝ)^x.d ≤ d :=
    h.d.le.trans (Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).1)
  have h₆ := h.mu.over (r6_lower_mul hD (r6_lower_mul h.r.le h.t.le))
  have hH : R6Up H H 1 := ⟨by positivity,by simp⟩
  have hY := (hH.over (r6_lower_mul h.ml h.n.le)).raise (b := r6ι) (by linarith)
  have h₇ := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 5) (by norm_num)).plus
    (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times hY) (by linarith [r6_ιpos]) le_rfl
  have h₈ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (h₇.over (r6_lower_mul h.q.le h.w.le))
  exact ((h₆.times h₈).times h₅).raise (by
    unfold R6Axis.v R6Axis.f R6Axis.z
    linarith only [x.wt,r6_ιpos])

theorem r6_cost_phys (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hf : R6Up H F x.f) (hd : d ∈ r4Ds H D) (hz : R6Up H Z (x.z-1591*r6ι)) :
    R6Up H (2*r6PhysCost s H M N Q R d F (r5DispU H N) (r5DispV J D R)
      (1/(H:ℝ)^2) Z) (x.v-x.d-x.a-750*r6ι) := by
  have h₁ := r6_cost_cs hl h hf hd hz
  have h₂ : R6Up H (1/(H:ℝ)^2) (0-2) :=
    (r6_unit H).over (by norm_num : (H:ℝ)^(2:ℝ) ≤ (H:ℝ)^2)
  have h₃ := h₁.plus h₂ le_rfl (by unfold r6ι;linarith [x.v0])
  exact (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times ((r6_disp_uv hl h).times h₃)).raise (by linarith only [r6_ιpos])

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispPacket

-/
section
open Finset MeasureTheory
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

def R6SpectralPacket (k ρ σ e z N C : ℕ) (t₀ τ : ℤ) (U V θ E : ℝ)
    (S T : Finset ℕ) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
    let _ := mΩ
    ∃ (μ : ℕ → Measure Ω) (B B' : Ω → ℕ → ℂ) (t s : Ω → ℝ) (D : ℝ)
      (K : ℂ → Ω → ℂ) (W : ℂ → ℝ),
    onRay B t ∧ onRay B' t ∧
    (∀ j, spectralSieve (μ j) B (2^j * D) (2^(2*j)) (ρ*(z*σ):ℕ) U) ∧
    (∀ j, spectralSieve (μ j) B' (2^j * D) (2^(2*j)) (ρ*(z*σ):ℕ) V) ∧
    0 ≤ D ∧ (∀ i, 0 ≤ s i ∧ s i ≤ θ) ∧
    (∀ i, |t i| ≤ (2:ℝ)^θ + ((2:ℝ)^θ)⁻¹) ∧
    (∀ ξ j, AEStronglyMeasurable (K ξ) (μ j)) ∧
    (∀ ξ, 0 ≤ W ξ) ∧ Integrable W volume ∧
    (∀ ξ j, ∀ᵐ i ∂μ j, ‖K ξ i‖ ≤ W ξ / (2^j)^6 *
      (max 1 (bessel (2^k*U*V) (ρ*(z*σ):ℕ) ((C:ℝ)/z) ρ))^(s i)) ∧
    (∀ ξ, ∀ m ∈ S, ∀ n ∈ T, geom ρ (z*σ) (τ*t₀)
       (fun w => 𝓕 (profile r6_CW_complex ((𝓕 r5DispersionSchwartzTest).smooth ⊤)
         (dualScale τ e σ C N U) (xScale ρ σ k C U V) w) ξ) m (2^k*n) =
       ∫ i, atom B B' (K ξ) m (2^k*n) i ∂Measure.sum μ) ∧
    D * (∫ ξ, W ξ) ≤ E

variable {k ρ σ e z N C : ℕ} {t₀ τ : ℤ} {U V θ E L : ℝ} {S T : Finset ℕ}

theorem r6_packet_apply (he : 0 < e) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hC : 0 < C) (hN : 0 < N) (hz : 0 < z) (hθ : 0 ≤ θ)
    (hS : freqBox S U) (hT : freqBox T V) (a b : ℕ → ℂ)
    (hF : ((ρ*(z*σ):ℕ):ℝ)^2 ≤ 2^k/4) (hU : U < (2:ℝ)^k) (hV : V < (2:ℝ)^k)
    (hpacket : R6SpectralPacket k ρ σ e z N C t₀ τ U V θ E S T)
    (hl : E * r6SpecFactor k (ρ*σ:ℕ) ρ C U V θ ≤ L) :
    ‖r6CompleteBox (2^k) ρ σ e N C z t₀ τ S T a b‖ ≤
      L * Real.sqrt (coeffSq S a) * Real.sqrt (coeffSq T b) := by
  obtain ⟨Ω,mΩ,μ,B,B',t,s,D,K,W,hB,hB',hL,hR,hD,hs,ht,hK,hW,hiW,hb,htrace,hbudget⟩ := hpacket
  have h := r6_box_spectral t₀ τ he hρ hσ hC hN hz hB hB' hL hR hD hθ hs ht hS hT a b
    hF hU hV K hK hW hiW hb htrace
  have hu : 0 ≤ U := (by norm_num : (0:ℝ) ≤ 1/2).trans hS.1
  have hv : 0 ≤ V := (by norm_num : (0:ℝ) ≤ 1/2).trans hT.1
  have h₀ : 0 ≤ r6SpecFactor k (ρ*σ:ℕ) ρ C U V θ := by
    unfold r6SpecFactor
    dsimp only
    positivity
  rw [mul_comm D] at hbudget
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hbudget h₀).trans hl) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

theorem r6_aux_odd {H : ℕ} (hH : 2 ≤ r4E H) (he : e ∈ r4Aux H N) : Odd e := by
  unfold r4Aux at he
  split at he
  · rw [mem_singleton] at he
    simp [he]
  · have hp := (mem_filter.mp he).2
    exact hp.odd_of_ne_two (ne_of_gt (hH.trans_lt (mem_Ioc.mp (mem_filter.mp he).1).1))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispTrace

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

abbrev R6EnvelopeBudget := ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ

def R6SpectralInput (k M N Q D R : ℕ) (δ θ : ℝ) (E : R6EnvelopeBudget) : Prop :=
  let H : ℕ := 2^k
  let s := r5DispShort H N
  let F := r6DispF N Q D (r4ZeroE H N)
  let B := r6DispB M Q D R δ
  ∀ e ∈ r4Aux H N, Odd e → ∀ C ∈ r5Centers (N*r5WSize s R), 0 < C →
    ∀ ρ ∈ Icc (R^2) (4*R^2), ∀ σ ∈ Icc (r5WSize (!s) R) (4*(r5WSize (!s) R)^2),
    Odd ρ → Odd σ → ρ.Coprime σ → ρ.Coprime e → σ.Coprime e →
    ∀ z : ℕ, z = 1 ∨ z = e → 0 < z → Odd (ρ*(z*σ)) → ρ.Coprime (z*σ) →
    ((ρ*(z*σ):ℕ):ℝ)^2 ≤ 2^k/4 →
    ∀ t τ : ℤ, (t = 1 ∨ t = -1) → (τ = 1 ∨ τ = -1) →
    ∀ U V : ℝ, U < (2:ℝ)^k → V < (2:ℝ)^k →
    U ≤ r6DispY N e C δ σ → V ≤ (↑(4*F*B*r5WSize s R*σ:ℕ):ℝ) →
    ∀ S T : Finset ℕ, freqBox S U → freqBox T V →
      R6SpectralPacket k ρ σ e z N C t τ U V θ (E e C ρ σ U V) S T

def R6FactorBudget (k M N Q D R : ℕ) (δ θ : ℝ) (E : R6EnvelopeBudget)
    (L : ℕ → ℕ → ℝ) : Prop :=
  let H : ℕ := 2^k
  let s := r5DispShort H N
  let F := r6DispF N Q D (r4ZeroE H N)
  let B := r6DispB M Q D R δ
  ∀ e ∈ r4Aux H N, ∀ C ∈ r5Centers (N*r5WSize s R),
    ∀ ρ ∈ Icc (R^2) (4*R^2), ∀ σ ∈ Icc (r5WSize (!s) R) (4*(r5WSize (!s) R)^2),
    ∀ U V : ℝ, 0 < U → 0 < V → U < (2:ℝ)^k → V < (2:ℝ)^k →
    U ≤ r6DispY N e C δ σ → V ≤ (↑(4*F*B*r5WSize s R*σ:ℕ):ℝ) →
    E e C ρ σ U V * r6SpecFactor k (ρ*σ:ℕ) ρ C U V θ ≤ L e C

set_option maxHeartbeats 850000 in
theorem r6_boxes_of_spectral {k M N Q D R : ℕ} {δ θ : ℝ}
    {E : R6EnvelopeBudget} {L : ℕ → ℕ → ℝ}
    (hH : 2 ≤ r4E (2^k)) (hr : 0 < R) (hn : 0 < N)
    (h : R6DispRanges (2^k) M N Q D R δ) (hθ : 0 ≤ θ)
    (hbudget : R6FactorBudget k M N Q D R δ θ E L)
    (hspec : R6SpectralInput k M N Q D R δ θ E) :
    R6LocalBoxes k M N Q D R δ L := by
  intro e he inst C hc P hp hx ξ hξ t ht p hp' τ hτ u hu v hv hu' hv' S T b z hz hz' hcop hlevel hU hV hS hT
  have ho := r6_aux_odd hH he
  have hC := (r5_centers_range h.nlarge hc).1
  obtain ⟨hρ,hσ,hc'⟩ := r6_rows_ranges hr hp hx hp'
  obtain ⟨ho₁,ho₂,he₁,he₂⟩ := r6_rows_arith hp hp'
  have hoz : Odd z := by rcases hz with rfl|rfl; simp; exact ho
  have hpac := hspec e he ho C hc hC p.1 hρ p.2 hσ ho₁ ho₂ hc' he₁ he₂ z hz hz'
    (ho₁.mul (hoz.mul ho₂)) hcop hlevel t τ ht hτ _ _ hU hV hu' hv' S T hS hT
  have hcost := hbudget e he C hc _ hρ _ hσ _ _ ((by norm_num : (0:ℝ)<1/2).trans_le hS.1)
    ((by norm_num : (0:ℝ)<1/2).trans_le hT.1) hU hV hu' hv'
  exact r6_packet_apply (r4_aux_pos he) ho₁.pos ho₂.pos hC hn hz' hθ hS hT _ _ hlevel
    hU hV hpac hcost

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispProjected

-/
section
open Finset MeasureTheory
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

def r6ProjectionCost (M : ℝ) := discreteCost M + continuousCore * (1+M)

def R6ProjectedPacket (k ρ σ e z N C : ℕ) (t₀ τ : ℤ) (U V θ E : ℝ)
    (S T : Finset ℕ) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
    let _ := mΩ
    ∃ (_ : MeasurableSingletonClass Ω) (μd μc : ℕ → Measure Ω) (ν : Measure Ω)
      (B B' : Ω → ℕ → ℂ) (t s u : Ω → ℝ) (εL εR : ℤ)
      (K : ℂ → Ω → ℂ) (W : ℂ → ℝ),
    let μ := fun j => μd j + μc j
    onRay B t ∧ onRay B' t ∧
    (∀ j, discreteBand (ρ*(z*σ)) j B (μd j)) ∧
    (∀ j, discreteBand (ρ*(z*σ)) j B' (μd j)) ∧
    (∀ j, μc j ≤ ν) ∧
    (∀ j, ∀ᵐ i ∂μc j, |u i| ≤ 4 * (2:ℝ)^(2*j)) ∧
    εL ≠ 0 ∧ εR ≠ 0 ∧
    Nonempty (waveAnalysis (ρ*(z*σ)) εL ν u B) ∧
    Nonempty (waveAnalysis (ρ*(z*σ)) εR ν u B') ∧
    (∀ i, 0 ≤ s i ∧ s i ≤ θ) ∧
    (∀ i, |t i| ≤ (2:ℝ)^θ + ((2:ℝ)^θ)⁻¹) ∧
    (∀ ξ j, AEStronglyMeasurable (K ξ) (μ j)) ∧
    (∀ ξ, 0 ≤ W ξ) ∧ Integrable W volume ∧
    (∀ ξ j, ∀ᵐ i ∂μ j, ‖K ξ i‖ ≤ W ξ / (2^j)^6 *
      (max 1 (bessel (2^k*U*V) (ρ*(z*σ):ℕ) ((C:ℝ)/z) ρ))^(s i)) ∧
    (∀ ξ, ∀ m ∈ S, ∀ n ∈ T, geom ρ (z*σ) (τ*t₀)
       (fun w => 𝓕 (profile r6_CW_complex ((𝓕 r5DispersionSchwartzTest).smooth ⊤)
         (dualScale τ e σ C N U) (xScale ρ σ k C U V) w) ξ) m (2^k*n) =
       ∫ i, atom B B' (K ξ) m (2^k*n) i ∂Measure.sum μ) ∧
    (∫ ξ, W ξ) ≤ E

theorem r6_projection_pos {M : ℝ} (hM : 1 ≤ M) : 0 < r6ProjectionCost M := by
  have hm := zero_lt_one.trans_le hM
  have := discreteCost_pos hM
  have := continuousCore_pos
  unfold r6ProjectionCost
  positivity

set_option maxHeartbeats 900000 in
theorem r6_packet_of_projected {k ρ σ e z N C : ℕ} {t₀ τ : ℤ} {U V θ E M : ℝ}
    {S T : Finset ℕ} (hp : 0 < ρ*(z*σ)) (hM : 1 ≤ M)
    (hU : U ≤ M * (ρ*(z*σ):ℕ)) (hV : V ≤ M * (ρ*(z*σ):ℕ))
    (h : R6ProjectedPacket k ρ σ e z N C t₀ τ U V θ E S T) :
    R6SpectralPacket k ρ σ e z N C t₀ τ U V θ (r6ProjectionCost M * E) S T := by
  obtain ⟨Ω,mΩ,inst,μd,μc,ν,B,B',t,s,u,εL,εR,K,W,hB,hB',dL,dR,hμ,hu,hL,hR,
    ⟨anaL⟩,⟨anaR⟩,hs,ht,hK,hW,hiW,hb,htrace,hcost⟩ := h
  let : NeZero (ρ*(z*σ)) := ⟨hp.ne'⟩
  have hD := (r6_projection_pos hM).le
  refine ⟨Ω,mΩ,(fun j => μd j+μc j),B,B',t,s,r6ProjectionCost M,K,W,hB,hB',
    ?_,?_,hD,hs,ht,hK,hW,hiW,hb,htrace,mul_le_mul_of_nonneg_left hcost hD⟩
  · intro j
    rw [r6ProjectionCost,mul_add]
    exact ((dL j).sieve hM hU).add ((anaL.cut (hμ j)).sieve hL (hu j) hM hU)
  · intro j
    rw [r6ProjectionCost,mul_add]
    exact ((dR j).sieve hM hV).add ((anaR.cut (hμ j)).sieve hR (hu j) hM hV)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6BoxScale

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r6BoxU (H : ℕ) := (H:ℝ)^(1/1000000:ℝ)

theorem r6_box_pow (H j : ℕ) :
    r6BoxU H ^ j = (H:ℝ)^((1/1000000:ℝ)*(j:ℝ)) := by
  rw [r6BoxU,Real.rpow_mul_natCast (by positivity)]

theorem r6_box_pow13 (H : ℕ) : r6BoxU H ^ 13 = (H:ℝ)^(13/1000000:ℝ) := by
  rw [r6_box_pow]; norm_num

theorem r6_box_pow50 (H : ℕ) : r6BoxU H ^ 50 = (H:ℝ)^(1/20000:ℝ) := by
  rw [r6_box_pow]; norm_num

theorem r6_box_pow100 (H : ℕ) : r6BoxU H ^ 100 = (H:ℝ)^(1/10000:ℝ) := by
  rw [r6_box_pow]; norm_num

def r6BoxPoly (k : ℕ) : ℝ :=
  let m := k+1
  8 * (m:ℝ)^3 * (m+1:ℝ) * ((m:ℝ) + (k+(m:ℝ)) + 1)

theorem r6_box_poly_large :
    ∀ᶠ k : ℕ in atTop, r6BoxPoly k ≤ r6BoxU (2^k) := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  let c := 1/Real.log 2 + 1
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [(Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 1,
    hn.eventually (abl_eventually_logPower_mul_le_rpow 5 (C := 48*c^5)
      (η := 1/1000000) (by positivity) (by norm_num))] with k hL hu
  let L := Real.log ((2^k:ℕ):ℝ)
  change 1 ≤ L at hL
  have h₁ : (k:ℝ) + 1 ≤ c*L := by
    have h : L = (k:ℝ)*Real.log 2 := by unfold L; rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    unfold c
    rw [add_mul,one_mul,one_div,← div_eq_inv_mul,show L/Real.log 2 = k by rw [h]; field_simp]
    linarith
  unfold r6BoxPoly
  dsimp only
  push_cast
  refine le_trans ?_ hu
  calc
    _ ≤ 8 * (c*L)^3 * (2*(c*L)) * (3*(c*L)) := by gcongr <;> linarith
    _ = 48*c^5*L^5 := by ring

variable {P H M N Q D R : ℕ} {A₀ A : ℕ → ℝ}

theorem r6_box_qd {H N Q D R : ℕ} (hH : 1 < (H:ℝ)) (hn : 0 < N)
    (hs : R4Scale H (r4X H N) Q D R) :
    (Q:ℝ)*D*(r6BoxU H)^9 ≤ (N:ℝ) := by
  let ν := Real.log N / Real.log H
  have h₀ := zero_lt_one.trans hH
  have hn' : (H:ℝ)^ν = N := Real.rpow_logb h₀ hH.ne' (by positivity)
  have hd : (D:ℝ) ≤ (H:ℝ)^(1/1000000:ℝ) := hs.dmax
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hs.qmax hd (Nat.cast_nonneg D) (by positivity)) (by unfold r6BoxU; positivity : 0 ≤ r6BoxU H ^ 9)).trans ?_
  rw [r6_box_pow,← Real.rpow_add h₀,← Real.rpow_add h₀]
  refine (Real.rpow_le_rpow_of_exponent_le hH.le ?_).trans_eq hn'
  change hbSplit ν + _ + _ ≤ ν
  unfold hbSplit
  split <;> norm_num <;> linarith

theorem r6_box_round (hH : 1 < (H:ℝ)) (hn : 0 < N) (hs : R4Scale H (r4X H N) Q D R) :
    (H:ℝ) ≤ 64 * r6BoxU H ^ 11 * N * ((Q:ℝ)*D) * (R:ℝ)^2 := by
  have h₀ := zero_lt_one.trans hH
  have hu : 0 < r6BoxU H := by unfold r6BoxU; positivity
  calc
    _ = r6BoxU H ^ 11 * (((H:ℝ)^(49999/100000:ℝ))^2 * r6BoxU H ^ 9) := by
      rw [r6_box_pow,r6_box_pow,← Real.rpow_mul_natCast h₀.le,
        ← Real.rpow_add h₀,← Real.rpow_add h₀]
      norm_num
    _ ≤ r6BoxU H ^ 11 * ((8*(Q:ℝ)*D*R)^2 * r6BoxU H ^ 9) := by
      have := hs.lower.le
      gcongr
    _ = 64 * r6BoxU H ^ 11 * ((Q:ℝ)*D*r6BoxU H^9) * ((Q:ℝ)*D) * (R:ℝ)^2 := by ring
    _ ≤ _ := by have := r6_box_qd hH hn hs; gcongr

theorem r6_box_NK (hH : 1 < (H:ℝ)) (hp : R4Physical H P M N A₀ A)
    (hs : R4Scale H (r4X H N) Q D R) :
    (N:ℝ)^2*r5WSize (r5DispShort H N) R ≤ (H:ℝ) := by
  have h₀ := zero_lt_one.trans hH
  have hn : 0 < N := by have := hp.short; omega
  let ν := Real.log N / Real.log H
  have hn' : (H:ℝ)^ν = N := Real.rpow_logb h₀ hH.ne' (by positivity)
  by_cases h : Real.log N / Real.log H < 4399/10000
  · simp only [r5DispShort,decide_eq_true h,r5WSize,ite_true]
    refine (mul_le_mul_of_nonneg_left hs.rmax (sq_nonneg _)).trans ?_
    rw [← hn',← Real.rpow_mul_natCast h₀.le,← Real.rpow_add h₀]
    apply Real.rpow_le_self_of_one_le hH.le
    change ν * _ + (14/25-hbSplit ν) ≤ 1
    change ν < 4399/10000 at h
    rw [hbSplit,ite_eq_left h]
    norm_num
    linarith
  · simp only [r5DispShort,decide_eq_false h,r5WSize,Bool.false_eq_true,ite_false,
      Nat.cast_one,mul_one]
    exact_mod_cast (show N^2 ≤ H from by rw [sq]; exact (Nat.mul_le_mul_right _ hp.order).trans hp.upper)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispBudget

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

def r6ProjWidth (H : ℕ) := (H:ℝ)^(12/1000000:ℝ)
def r6EnvelopeLimit (H : ℕ) := (H:ℝ)^(37/1000000:ℝ)
def r6SpectralFee (H : ℕ) := r6ProjectionCost (r6ProjWidth H) * r6EnvelopeLimit H

theorem r6_projection_linear {M : ℝ} (hM : 1 ≤ M) :
    r6ProjectionCost M ≤ r6ProjectionCost 1 * M := by
  have h1 := ordinaryCore_pos
  have h2 := continuousCore_pos
  have h3 : 0 ≤ probeCost (1/2) exceptionalMinimum := by unfold probeCost; positivity
  unfold r6ProjectionCost discreteCost
  linear_combination (ordinaryCore+continuousCore+probeCost (1/2) exceptionalMinimum) * hM

theorem r6_spectral_fee :
    ∀ᶠ H : ℕ in atTop, 1 ≤ r6ProjWidth H ∧ r6SpectralFee H ≤ (H:ℝ)^(1/20000:ℝ) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_ge_atTop 1,ht.eventually ((tendsto_rpow_atTop
    (show 0 < (1/1000000:ℝ) by norm_num)).eventually_ge_atTop (r6ProjectionCost 1))]
    with H hH hx
  change (1:ℝ) ≤ H at hH
  change r6ProjectionCost 1 ≤ (H:ℝ)^(1/1000000:ℝ) at hx
  have hm : 1 ≤ r6ProjWidth H := Real.one_le_rpow hH (by norm_num)
  have hh := zero_lt_one.trans_le hH
  refine ⟨hm,?_⟩
  unfold r6SpectralFee r6EnvelopeLimit
  refine (mul_le_mul_of_nonneg_right ((r6_projection_linear hm).trans
    (mul_le_mul_of_nonneg_right hx (zero_le_one.trans hm))) (by positivity)).trans_eq ?_
  unfold r6ProjWidth
  rw [← Real.rpow_add hh,← Real.rpow_add hh]
  norm_num

theorem r6_proj_width_reindex {H ρ σ z : ℕ} {U : ℝ} (hz : 0 < z)
    (hu : U ≤ r6ProjWidth H * (ρ*σ:ℕ)) :
    U ≤ r6ProjWidth H * (ρ*(z*σ):ℕ) := by
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (by unfold r6ProjWidth; positivity))
  exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hz))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispInput

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

def R6ProjectedInput (k : ℕ) : Prop :=
  let H : ℕ := 2^k
  ∀ (N C e ρ σ z : ℕ), 0 < N → N ≤ H → 0 < C → C ≤ H^3 →
    (e = 1 ∨ Nat.Prime e) → (e:ℝ) ≤ 4*(r6BoxU H)^4 →
    Odd e → Odd ρ → Odd σ → ρ.Coprime σ → ρ.Coprime e → σ.Coprime e →
    (z = 1 ∨ z = e) → 0 < z → Odd (ρ*(z*σ)) → ρ.Coprime (z*σ) →
    ((ρ*(z*σ):ℕ):ℝ)^2 ≤ 2^k/4 →
    ∀ t τ : ℤ, (t = 1 ∨ t = -1) → (τ = 1 ∨ τ = -1) →
    ∀ U V : ℝ, U < (2:ℝ)^k → V < (2:ℝ)^k →
    U ≤ r6DispY N e C (r6BoxU H) σ →
    U ≤ r6ProjWidth H * (ρ*σ:ℕ) → V ≤ r6ProjWidth H * (ρ*σ:ℕ) →
    (H:ℝ)*U*V/((σ:ℝ)^2*(C:ℝ)^2*ρ) ≤ (H:ℝ)^(13/1000000:ℝ) →
    ∀ S T : Finset ℕ, freqBox S U → freqBox T V →
      R6ProjectedPacket k ρ σ e z N C t τ U V (1/9) (r6EnvelopeLimit H) S T

theorem r6_input_packet {k N C e ρ σ z : ℕ} {U V : ℝ} {t τ : ℤ} {S T : Finset ℕ}
    (h : R6ProjectedInput k) (hm : 1 ≤ r6ProjWidth (2^k))
    (hn : 0 < N) (hN : N ≤ 2^k) (hc : 0 < C) (hC : C ≤ (2^k)^3)
    (he : e = 1 ∨ Nat.Prime e) (he' : (e:ℝ) ≤ 4*(r6BoxU (2^k))^4)
    (ho : Odd e) (hρ : Odd ρ) (hσ : Odd σ) (hr : ρ.Coprime σ) (hr' : ρ.Coprime e)
    (hs : σ.Coprime e) (hz : z = 1 ∨ z = e) (hz' : 0 < z)
    (hodd : Odd (ρ*(z*σ))) (hcop : ρ.Coprime (z*σ))
    (hlevel : ((ρ*(z*σ):ℕ):ℝ)^2 ≤ 2^k/4)
    (ht : t = 1 ∨ t = -1) (hτ : τ = 1 ∨ τ = -1)
    (hU : U < (2:ℝ)^k) (hV : V < (2:ℝ)^k)
    (hu : U ≤ r6DispY N e C (r6BoxU (2^k)) σ)
    (hur : U ≤ r6ProjWidth (2^k) * (ρ*σ:ℕ)) (hvr : V ≤ r6ProjWidth (2^k) * (ρ*σ:ℕ))
    (hb : ((2^k:ℕ):ℝ)*U*V/((σ:ℝ)^2*(C:ℝ)^2*ρ) ≤ ((2^k:ℕ):ℝ)^(13/1000000:ℝ))
    (hS : freqBox S U) (hT : freqBox T V) :
    R6SpectralPacket k ρ σ e z N C t τ U V (1/9) (r6SpectralFee (2^k)) S T := by
  exact r6_packet_of_projected hodd.pos hm (r6_proj_width_reindex hz' hur)
    (r6_proj_width_reindex hz' hvr)
    (h N C e ρ σ z hn hN hc hC he he' ho hρ hσ hr hr' hs hz hz' hodd hcop hlevel
      t τ ht hτ U V hU hV hu hur hvr hb S T hS hT)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6BoxFB

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r6_box_fb_core {H M N W E R B F u : ℝ} (hH : 0 < H)
    (hu : 1 ≤ u) (hm : 0 < M) (hn : 0 < N) (hw : 0 < W)
    (he : 0 < E) (hb₀ : 0 ≤ B) (hf : F ≤ 3*N/(W*E))
    (hb : B ≤ 32*u*W*R^2/M + 1)
    (hmn : H ≤ u * M * N) (hround : H ≤ 64 * u^11 * N * W * R^2) :
    H*F*B*E ≤ 288*u^11*N^2*R^2 := by
  have hu₀ := zero_lt_one.trans_le hu
  have hh₁ : 96*u*N*R^2/M*H ≤ 96*u^11*N^2*R^2 := calc
    _ ≤ 96*u*N*R^2/M*(u*M*N) := mul_le_mul_of_nonneg_left hmn (by positivity)
    _ = 96*u^2*N^2*R^2 := by field_simp
    _ ≤ _ := by gcongr; decide
  have hh₂ : 3*N/W*H ≤ 192*u^11*N^2*R^2 := calc
    _ ≤ 3*N/W*(64*u^11*N*W*R^2) := mul_le_mul_of_nonneg_left hround (by positivity)
    _ = _ := by field_simp; ring
  calc
    _ ≤ H * (3*N/(W*E)) * (32*u*W*R^2/M + 1) * E := by gcongr
    _ = 96*u*N*R^2/M*H + 3*N/W*H := by field_simp; ring
    _ ≤ _ := (add_le_add hh₁ hh₂).trans_eq (by ring)

variable {P H M N Q D R E : ℕ} {A₀ A : ℕ → ℝ}

theorem r6_box_fb (hH : 1 < (H:ℝ)) (hu : 1 ≤ r6BoxU H)
    (hmn : (H:ℝ) ≤ r6BoxU H * M * N)
    (hp : R4Physical H P M N A₀ A) (hs : R4Scale H (r4X H N) Q D R)
    (he : 0 < E) (h₀ : Q*D*E ≤ N) :
    (H:ℝ)*r6DispF N Q D E*r6DispB M Q D R (r6BoxU H)*E ≤
      288*(r6BoxU H)^11*(N:ℝ)^2*(R:ℝ)^2 := by
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hm := hn.trans_le hp.order
  have hq := hs.qpos
  have hd := hs.dpos
  have hu₀ := zero_lt_one.trans_le hu
  refine r6_box_fb_core (zero_lt_one.trans hH) hu (by positivity) (by positivity)
    (by positivity) (by positivity) (Nat.cast_nonneg _) (r6_f_upper hq hd he h₀)
    ?_ hmn (r6_box_round hH hn hs)
  refine (Nat.ceil_lt_add_one (by unfold r5LengthCap; positivity)).le.trans_eq ?_
  unfold r5LengthCap
  ring

theorem r6_box_mn_large (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (M N : ℕ) (A₀ A : ℕ → ℝ), R4Physical H P M N A₀ A →
    (H:ℝ) ≤ r6BoxU H * M * N := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (abl_eventually_logPower_mul_le_rpow P (C := 4) (η := 1/1000000)
      (by norm_num) (by norm_num))] with H hu M N A₀ A hp
  refine hp.lower.trans ?_
  exact (le_of_eq (show 4*(M:ℝ)*N*(Real.log H)^P =
    4*(Real.log H)^P*M*N by ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))
        (Nat.cast_nonneg _))

theorem r6_box_E (H N : ℕ) (hu : 1 ≤ r6BoxU H) :
    (r4ZeroE H N:ℝ) ≤ 2*r6BoxU H^4 := by
  have hm := one_le_pow₀ hu (n := 4)
  have h : (H:ℝ)^(4/1000000:ℝ) = r6BoxU H ^ 4 := by rw [r6_box_pow]; norm_num
  unfold r4ZeroE r4E
  split
  · rw [Nat.cast_one]; linarith
  · rw [h]
    exact (Nat.ceil_lt_add_one (zero_le_one.trans hm)).le.trans (by linarith)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6BoxFreq

-/
section
open Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {H N R K C ρ σ U V B F e E u : ℝ}

theorem r6_box_zsq (hH : 0 < H) (hn : 0 < N) (hK : 0 < K) (hc : 0 < C)
    (hρ : 0 < ρ) (hσ : 0 < σ) (hu : 20000 ≤ u) (he : 0 < E)
    (hv : 0 ≤ V) (hU : U ≤ u*((e*(σ*(2*C)))/N)) (hV : V ≤ 4*F*B*K*σ)
    (he' : e ≤ 2*E) (hR : R^2 ≤ ρ) (hc' : N*K ≤ 4*C)
    (hfb : H*F*B*E ≤ 288*u^11*N^2*R^2) :
    H*U*V / (σ^2*C^2*ρ) ≤ u^13 := by
  have hu₀ : 0 < u := by linarith
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ H*(u*((2*E*(σ*(2*C)))/N))*(4*F*B*K*σ) := by
      apply mul_le_mul _ hV hv (by positivity)
      exact mul_le_mul_of_nonneg_left (hU.trans (by gcongr)) hH.le
    _ = 16*u*σ^2*C/N*(H*F*B*E)*K := by field_simp; ring
    _ ≤ 16*u*σ^2*C/N*(288*u^11*N^2*R^2)*K := by gcongr
    _ = 4608*u^12*σ^2*C*R^2*(N*K) := by field_simp; ring
    _ ≤ 4608*u^12*σ^2*C*ρ*(4*C) := by gcongr
    _ = 18432*u^12*(σ^2*C^2*ρ) := by ring
    _ ≤ _ := by rw [pow_succ' u 12]; gcongr; linarith

theorem r6_box_left (hn : 0 < N) (hK : 0 < K) (hc : 0 < C)
    (hρ : 0 < ρ) (hσ : 0 < σ) (hu : 20000 ≤ u) (he : 0 < E)
    (hU : U ≤ u*((e*(σ*(2*C)))/N)) (he' : e ≤ 2*E)
    (he'' : E ≤ 2*u^4) (hc' : C ≤ 3*(N*K)) (hK' : K ≤ ρ) :
    U ≤ u^12*(ρ*σ) := by
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ := zero_lt_one.trans_le hu₁
  calc
    _ ≤ u*((e*(σ*(2*C)))/N) := hU
    _ ≤ u*((2*(2*u^4)*(σ*(2*(3*(N*K)))))/N) := by
      have he''' : e ≤ 2*(2*u^4) := he'.trans (by gcongr)
      gcongr
    _ = 24*u^5*(K*σ) := by field_simp; ring
    _ ≤ u*u^5*(ρ*σ) := by gcongr; linarith
    _ = u^6*(ρ*σ) := by ring
    _ ≤ _ := by gcongr; decide

theorem r6_box_right (hH : 0 < H) (hK : 0 < K) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hu : 20000 ≤ u) (he : 1 ≤ E) (hF : 0 ≤ F) (hB : 0 ≤ B)
    (hV : V ≤ 4*F*B*K*σ) (hR : R^2 ≤ ρ)
    (hfb : H*F*B*E ≤ 288*u^11*N^2*R^2) (hn : N^2*K ≤ H) :
    V ≤ u^12*(ρ*σ) := by
  have hu₀ : 0 < u := by linarith
  have hfb' := (le_mul_of_one_le_right (by positivity) he).trans hfb
  apply le_of_mul_le_mul_left _ hH
  calc
    _ ≤ H*(4*F*B*K*σ) := by gcongr
    _ = 4*(H*F*B)*K*σ := by ring
    _ ≤ 4*(288*u^11*N^2*R^2)*K*σ := by gcongr
    _ = 1152*u^11*R^2*σ*(N^2*K) := by ring
    _ ≤ u*u^11*ρ*σ*H := by gcongr; linarith
    _ = _ := by ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6BoxFactor

-/
section
open Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {H R C ρ σ U V P D' u : ℝ}

theorem r6_box_price (hH : 0 < H) (hR : 0 < R) (hc : 0 < C)
    (hρ : R^2 ≤ ρ) (hσ : 0 < σ) (hu : 20000 ≤ u) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hz : H*U*V/(σ^2*C^2*ρ) ≤ u^13) :
    (4 * max (H*U*V/(ρ*σ)^2) (C^2/ρ))^(1/9:ℝ) ≤ u^2*(C^2/R^2)^(1/9:ℝ) := by
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ := zero_lt_one.trans_le hu₁
  have hρ₀ := (sq_pos_of_pos hR).trans_le hρ
  have hmax : max (H*U*V/(ρ*σ)^2) (C^2/ρ) ≤ u^13*(C^2/ρ) := by
    refine max_le ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hu₁))
    calc
      _ = (H*U*V/(σ^2*C^2*ρ))*(C^2/ρ) := by field_simp
      _ ≤ _ := by gcongr
  have hm : 4 * max (H*U*V/(ρ*σ)^2) (C^2/ρ) ≤ u^14*(C^2/R^2) := calc
    _ ≤ 4 * (u^13*(C^2/ρ)) := by gcongr
    _ ≤ u * (u^13*(C^2/R^2)) := by gcongr; linarith
    _ = _ := by ring
  refine (Real.rpow_le_rpow (by positivity) hm (by norm_num : 0 ≤ (1/9:ℝ))).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul hu₀.le]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le hu₁
    (by norm_num : (↑(14:ℕ):ℝ)*(1/9) ≤ (↑(2:ℕ):ℝ))).trans_eq (Real.rpow_natCast _ _)

theorem r6_box_sqrt (hu : 20000 ≤ u) (hp : 0 < P) (h : U ≤ u^12*P) :
    Real.sqrt (1 + max P U / P) ≤ u^7 := by
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ := zero_lt_one.trans_le hu₁
  have h₁ : max P U / P ≤ u^12 := (div_le_iff₀ hp).mpr
    (max_le (le_mul_of_one_le_left hp.le (one_le_pow₀ hu₁)) h)
  calc
    _ ≤ Real.sqrt ((u^7)^2) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ 2*u^12 := by linarith [one_le_pow₀ hu₁ (n := 12)]
        _ ≤ u^2*u^12 := by gcongr; nlinarith
        _ = _ := by ring
    _ = _ := Real.sqrt_sq (by positivity)

theorem r6_box_factor (k : ℕ) (hk : (2:ℝ)^k = H) (hH : 0 < H)
    (hR : 0 < R) (hc : 0 < C) (hρ : R^2 ≤ ρ) (hσ : 0 < σ)
    (hu : 20000 ≤ u) (hpoly : r6BoxPoly k ≤ u)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hz : H*U*V/(σ^2*C^2*ρ) ≤ u^13)
    (h₁ : U ≤ u^12*(ρ*σ)) (h₂ : V ≤ u^12*(ρ*σ))
    (hd : D' ≤ u^50) :
    D' * r6SpecFactor k (ρ*σ) ρ C U V (1/9) ≤ u^100*(C^2/R^2)^(1/9:ℝ) := by
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ := zero_lt_one.trans_le hu₁
  have hρ₀ := (sq_pos_of_pos hR).trans_le hρ
  have hprice := r6_box_price hH hR hc hρ hσ hu hU hV hz
  have hleft := r6_box_sqrt hu (by positivity) h₁
  have hright := r6_box_sqrt hu (by positivity) h₂
  have hpoly₀ : 0 ≤ r6BoxPoly k := by unfold r6BoxPoly; positivity
  change D' * (r6BoxPoly k * (4 * max (2^k*U*V/(ρ*σ)^2) (C^2/ρ))^(1/9:ℝ) *
    (Real.sqrt (1 + max (ρ*σ) U / (ρ*σ)) * Real.sqrt (1 + max (ρ*σ) V / (ρ*σ)))) ≤ _
  rw [hk]
  calc
    _ ≤ u^50 * (u * (u^2*(C^2/R^2)^(1/9:ℝ)) * (u^7 * u^7)) := by
      exact mul_le_mul hd (mul_le_mul (mul_le_mul hpoly hprice (by positivity)
        (by positivity)) (mul_le_mul hleft hright (by positivity) (by positivity))
        (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = u^67*(C^2/R^2)^(1/9:ℝ) := by ring
    _ ≤ _ := by gcongr; decide

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6Box

-/
section
open Filter Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r6_box_pow12 (H : ℕ) : r6BoxU H ^ 12 = (H:ℝ)^(12/1000000:ℝ) := by
  rw [r6_box_pow]; norm_num

set_option maxHeartbeats 700000 in
theorem r6_box_all (P : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2:ℕ)^k
    ∀ (M N Q D R : ℕ) (A₀ A : ℕ → ℝ), R4Physical H P M N A₀ A →
    R4Scale H (r4X H N) Q D R → ∀ e ∈ r4Aux H N,
    ∀ C ∈ r5Centers (N*r5WSize (r5DispShort H N) R), ∀ ρ σ : ℕ, R^2 ≤ ρ → 0 < σ →
    ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → U ≤ r6DispY N e C ((H:ℝ)^(1/1000000:ℝ)) σ →
    V ≤ ((4*r6DispF N Q D (r4ZeroE H N)*r6DispB M Q D R ((H:ℝ)^(1/1000000:ℝ))*
      r5WSize (r5DispShort H N) R*σ:ℕ):ℝ) →
    (U ≤ (H:ℝ)^(12/1000000:ℝ) * ((ρ*σ:ℕ):ℝ) ∧ V ≤ (H:ℝ)^(12/1000000:ℝ) * ((ρ*σ:ℕ):ℝ)) ∧
    (H:ℝ)*U*V / ((σ:ℝ)^2*(C:ℝ)^2*ρ) ≤ (H:ℝ)^(13/1000000:ℝ) ∧
    ∀ D' : ℝ, D' ≤ (H:ℝ)^(1/20000:ℝ) →
      D' * r6SpecFactor k ((ρ*σ:ℕ):ℝ) ρ C U V (1/9) ≤ r6BoxL H R C := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hu : Tendsto r6BoxU atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1000000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually r6_disp_ranges,ht.eventually (r6_box_mn_large P),
    ht.eventually_gt_atTop 1,(hu.comp ht).eventually_ge_atTop 20000,r6_box_poly_large]
    with k hr hmn hH hu' hpoly H M N Q D R A₀ A hp hs e he C hc ρ σ hρ hσ U V hU₀ hV₀ hU hV
  change 1 < H at hH
  change 20000 ≤ r6BoxU H at hu'
  have hH' : 1 < (H:ℝ) := by exact_mod_cast hH
  have hH₀ := zero_lt_one.trans hH'
  have hu₁ : 1 ≤ r6BoxU H := by linarith
  have h := hr P M N Q D R A₀ A hp hs (r6BoxU H) (zero_lt_one.trans_le hu₁)
    (Real.rpow_le_rpow_of_exponent_le hH'.le (by norm_num))
  have he₀ := r4_zero_e_pos (zero_lt_one.trans hH) N
  have he₁ : 1 ≤ (r4ZeroE H N : ℝ) := by exact_mod_cast he₀
  have he₂ : (e:ℝ) ≤ 2*r4ZeroE H N := by exact_mod_cast (r4_zero_aux_mem he).2
  have hfb := r6_box_fb hH' hu₁ (hmn M N A₀ A hp) hp hs he₀ h.qde
  let K := r5WSize (r5DispShort H N) R
  have hK : 0 < K := r5_wsize_pos _ hs.rpos
  have hn : 0 < N := by have := hp.short; omega
  have hR := hs.rpos
  have hρ₀ : 0 < ρ := (pow_pos hR 2).trans_le hρ
  have hρ' : (R:ℝ)^2 ≤ ρ := by exact_mod_cast hρ
  have hKR : (K:ℝ) ≤ ρ := by
    exact_mod_cast (r6_T_size (r5DispShort H N) hs.rpos).1.trans
      ((Nat.le_self_pow (by decide : 2 ≠ 0) R).trans hρ)
  obtain ⟨hc₀,hc₁,hc₂⟩ := r5_centers_range h.nlarge hc
  have hc₃ : (N:ℝ)*K ≤ 4*C := by
    change N*K/2 ≤ C at hc₁
    exact_mod_cast (show N*K ≤ 4*C by omega)
  have hc₄ : (C:ℝ) ≤ 3*((N:ℝ)*K) := by exact_mod_cast hc₂
  simp only [r6DispY,Nat.cast_mul,Nat.cast_ofNat] at hU hV
  have hz := r6_box_zsq hH₀ (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hu' (by positivity) hV₀ hU hV he₂ hρ' hc₃ hfb
  have h₁ := r6_box_left (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hu' (by positivity) hU he₂ (r6_box_E H N hu₁) hc₄ hKR
  have h₂ := r6_box_right hH₀ (by positivity) (by positivity) (by positivity)
    hu' he₁ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hV hρ' hfb (r6_box_NK hH' hp hs)
  rw [Nat.cast_mul,← r6_box_pow12,← r6_box_pow13,← r6_box_pow50]
  refine ⟨⟨h₁,h₂⟩,hz,?_⟩
  intro D' hd
  rw [r6BoxL,← r6_box_pow100]
  exact r6_box_factor k (by unfold H; norm_cast) hH₀ (by positivity) (by positivity)
    hρ' (by positivity) hu' hpoly hU₀ hV₀ hz h₁ h₂ hd

theorem r6_box_bound (P : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2:ℕ)^k
    ∀ (M N Q D R : ℕ) (A₀ A : ℕ → ℝ), R4Physical H P M N A₀ A →
    R4Scale H (r4X H N) Q D R → ∀ e ∈ r4Aux H N,
    ∀ C ∈ r5Centers (N*r5WSize (r5DispShort H N) R), ∀ ρ σ : ℕ, R^2 ≤ ρ → 0 < σ →
    ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → U ≤ r6DispY N e C ((H:ℝ)^(1/1000000:ℝ)) σ →
    V ≤ ((4*r6DispF N Q D (r4ZeroE H N)*r6DispB M Q D R ((H:ℝ)^(1/1000000:ℝ))*
      r5WSize (r5DispShort H N) R*σ:ℕ):ℝ) →
    (H:ℝ)*U*V / ((σ:ℝ)^2*(C:ℝ)^2*ρ) ≤ (H:ℝ)^(13/1000000:ℝ) ∧
    ∀ D' : ℝ, D' ≤ (H:ℝ)^(1/20000:ℝ) →
      D' * r6SpecFactor k ((ρ*σ:ℕ):ℝ) ρ C U V (1/9) ≤ r6BoxL H R C := by
  filter_upwards [r6_box_all P] with k h H M N Q D R A₀ A hp hs e he C hc ρ σ hρ hσ U V hU₀ hV₀ hU hV
  exact (h M N Q D R A₀ A hp hs e he C hc ρ σ hρ hσ U V hU₀ hV₀ hU hV).2

theorem r6_box_ratios (P : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2:ℕ)^k
    ∀ (M N Q D R : ℕ) (A₀ A : ℕ → ℝ), R4Physical H P M N A₀ A →
    R4Scale H (r4X H N) Q D R → ∀ e ∈ r4Aux H N,
    ∀ C ∈ r5Centers (N*r5WSize (r5DispShort H N) R), ∀ ρ σ : ℕ, R^2 ≤ ρ → 0 < σ →
    ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → U ≤ r6DispY N e C ((H:ℝ)^(1/1000000:ℝ)) σ →
    V ≤ ((4*r6DispF N Q D (r4ZeroE H N)*r6DispB M Q D R ((H:ℝ)^(1/1000000:ℝ))*
      r5WSize (r5DispShort H N) R*σ:ℕ):ℝ) →
    U ≤ (H:ℝ)^(12/1000000:ℝ) * ((ρ*σ:ℕ):ℝ) ∧ V ≤ (H:ℝ)^(12/1000000:ℝ) * ((ρ*σ:ℕ):ℝ) := by
  filter_upwards [r6_box_all P] with k h H M N Q D R A₀ A hp hs e he C hc ρ σ hρ hσ U V hU₀ hV₀ hU hV
  exact (h M N Q D R A₀ A hp hs e he C hc ρ σ hρ hσ U V hU₀ hV₀ hU hV).1

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6DispRay

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

set_option maxHeartbeats 1200000 in
theorem r6_local_from_projected (P : ℕ) :
    ∀ᶠ k : ℕ in atTop,
    let H : ℕ := 2^k
    ∀ (M N Q D R : ℕ) (A₀ A : ℕ → ℝ),
      R4Physical H P M N A₀ A → R4Scale H (r4X H N) Q D R →
      R6ProjectedInput k →
      R6LocalBoxes k M N Q D R (r6BoxU H) (fun _ C => r6BoxL H R C) := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [r6_box_all P, ht.eventually r6_disp_ranges, ht.eventually r6_spectral_fee,
    ht.eventually (r4_E_large.eventually_ge_atTop 2), ht.eventually_ge_atTop 3]
    with k hbox hrange hfee hE hh H M N Q D R A₀ A hp hs hi
  change 3 ≤ H at hh
  have hH : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hu₀ : 1 ≤ r6BoxU H := Real.one_le_rpow hH (by norm_num)
  have h := hrange P M N Q D R A₀ A hp hs (r6BoxU H) (zero_lt_one.trans_le hu₀)
    (Real.rpow_le_rpow_of_exponent_le hH (by norm_num))
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N (hn.trans_le hp.order)).trans hp.upper
  have hR : R ≤ H := (Nat.le_mul_of_pos_left R (by decide : 0 < 2)).trans h.rmax
  have hb := hbox M N Q D R A₀ A hp hs
  refine r6_boxes_of_spectral (E := fun _ _ _ _ _ _ => r6SpectralFee H)
    (θ := 1/9) hE hs.rpos hn h (by norm_num) ?_ ?_
  · intro e he C hc ρ hρ σ hσ U V hu hv _ _ hU hV
    have hσ' := (r5_wsize_pos _ hs.rpos).trans_le (mem_Icc.mp hσ).1
    exact (hb e he C hc ρ σ (mem_Icc.mp hρ).1 hσ' U V hu.le hv.le hU hV).2.2 _ hfee.2
  · intro e he ho C hc hc' ρ hρ σ hσ ho₁ ho₂ hcop hρe hσe z hz hz' hodd hcop' hlev
      t τ htt hτ U V hU hV hu hv S T hS hT
    have hu' : 0 ≤ U := (by norm_num : (0:ℝ) ≤ 1/2).trans hS.1
    have hv' : 0 ≤ V := (by norm_num : (0:ℝ) ≤ 1/2).trans hT.1
    obtain ⟨⟨hur,hvr⟩,hzsq,_⟩ := hb e he C hc ρ σ (mem_Icc.mp hρ).1 ho₂.pos U V hu' hv' hu hv
    have hC : C ≤ H^3 :=
      (r5_centers_range h.nlarge hc).2.2.trans ((Nat.mul_le_mul hh
        (Nat.mul_le_mul hN ((r6_T_size _ hs.rpos).1.trans hR))).trans_eq (by ring))
    have he' : (e:ℝ) ≤ 4*(r6BoxU H)^4 := by
      have h₁ : (e:ℝ) ≤ 2*r4ZeroE H N := by exact_mod_cast (r4_zero_aux_mem he).2
      linarith only [h₁,r6_box_E H N hu₀]
    exact r6_input_packet hi hfee.1 hn hN hc' hC (r6_aux_prime he) he' ho ho₁ ho₂ hcop hρe
      hσe hz hz' hodd hcop' hlev htt hτ hU hV hu hur hvr hzsq hS hT

theorem r6_good_projected (P T : ℕ) :
    ∀ᶠ k : ℕ in atTop,
    let H : ℕ := 2^k
    ∀ (J M N Q D R : ℕ) (A₀ A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
      R4Physical H P M N A₀ A → R4Scale H (r4X H N) Q D R → R4Lambda J D R H ell →
      R6ProjectedInput k →
      r5GoodCost H M N Q D R A ell ≤
        r6DispCost H M N Q D R J k T (r6BoxU H) (fun _ C => r6BoxL H R C) := by
  filter_upwards [r6_local_from_projected P,
    r6_good_main T (η := 1/1000000) (by norm_num) (by norm_num)]
    with k hloc h H J M N Q D R A₀ A ell hp hs hv hi
  exact h J P M N Q D R A₀ A ell hp hs hv (fun _ C => r6BoxL H R C)
    (fun _ _ => r6_box_l_nonneg _ _ _) (hloc M N Q D R A₀ A hp hs hi)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6CostTotal

-/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {H M N Q D R F B K T e C k J : ℕ} {s : Bool} {x : R6Axis}
  [hh : R6Large H]

variable {P a : ℕ} {A₀ A : ℕ → ℝ}

theorem r6_cost_total (hk : H = 2^k) (hl : R6Slow H k J)
    (h : R6Fit H M N Q D R (r5DispShort H N) x)
    (hg : R6DispRanges H M N Q D R (r6BoxU H)) :
    R6Up H (r6DispCost H M N Q D R J k 2 (r6BoxU H) (fun _ C => r6BoxL H R C))
      (x.v-740*r6ι) := by
  have hD := (r6_from_eq h.d).of_le (Nat.cast_nonneg (α := ℝ) (r4Ds H D).card)
    (Nat.cast_le.mpr ((card_filter_le _ _).trans (r6_band_card D)))
  have hE := (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times h.e').of_le (Nat.cast_nonneg (α := ℝ) (r4Aux H N).card)
    (by exact_mod_cast r5_bad_aux_card H N)
  have hf := r6_fit_F h hg
  have hb := r6_fit_B h
  unfold r6DispCost
  dsimp only
  apply R6Up.raise (a := x.d+((r6ι+(x.a+r6ι))+(x.v-x.d-x.a-750*r6ι)))
  · exact r6_sum_up hD fun d hd => r6_sum_up hE fun e he =>
      r6_cost_phys hl h hf hd (r6_cost_square hk hl h hf hb hg.nlarge he)
  · linarith only [r6_ιpos]

theorem r6_cost_pay (h : R6Fit H M N Q D R s x)
    (ha : (Real.log H)^a ≤ (H:ℝ)^r6ι) : (H:ℝ)^(x.v-740*r6ι) ≤ r4V0 H M N Q D a := by
  have hQ := r6_from_eq h.q
  have hD := r6_from_eq h.d
  have hL : R6Up H ((Real.log H)^a) r6ι := ⟨pow_nonneg (Real.log_pos hh.large).le _,ha⟩
  have hv := (r6_exact H (x.v-740*r6ι)).times ((hQ.times hD).times hL)
  have hN := r6_lower_mul h.n.le h.n.le
  have hQ' := (Real.rpow_pos_of_pos r6_pos _).trans_eq h.q
  have hD' := (Real.rpow_pos_of_pos r6_pos _).trans_eq h.d
  have hL' := Real.log_pos hh.large
  unfold r4V0
  apply (le_div_iff₀ (by positivity : 0 < (Q:ℝ)*D*(Real.log H)^a)).mpr
  rw [sq]
  exact hv.le.trans ((r6_mono (by unfold R6Axis.v;linarith only [r6_ιpos])).trans
    (r6_lower_mul h.ml hN))

omit hh in
theorem r6_disp_pay (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ (M N Q D R : ℕ) (A₀ A : ℕ → ℝ),
      R4Physical H P M N A₀ A → R4Scale H (r4X H N) Q D R →
      r6DispCost H M N Q D R J k 2 (r6BoxU H) (fun _ C => r6BoxL H R C) ≤
        r4V0 H M N Q D a := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually r6_large,ht.eventually r6_disp_ranges,r6_slow J,
    hu.eventually (abl_eventually_logPower_mul_le_rpow P (C := 4) (by norm_num) r6_ιpos),
    hu.eventually (abl_eventually_logPower_mul_le_rpow a (C := 1) one_pos r6_ιpos)]
    with k hh' hr hl hP ha H M N Q D R A₀ A hp hs
  have : R6Large H := hh'
  obtain ⟨x,hx⟩ := r6_fit hp hs hP
  have hg := hr P M N Q D R A₀ A hp hs (r6BoxU H)
    (Real.rpow_pos_of_pos r6_pos _) (r6_mono (by norm_num : (1/1000000:ℝ) ≤ 1/1000))
  exact (r6_cost_total rfl hl hx hg).le.trans (r6_cost_pay hx
    (by simpa only [Function.comp_apply,one_mul] using ha))

theorem r6_good_of_projected (h : ∀ᶠ k : ℕ in atTop, R6ProjectedInput k) :
    R5Bound r5GoodCost := by
  intro J P a
  filter_upwards [h,r6_good_projected P 2,r6_disp_pay J P a] with k hi hg hc H M N A₀ A hp Q D R hs ell hv
  exact (hg J M N Q D R A₀ A ell hp hs hv hi).trans (hc M N Q D R A₀ A hp hs)

theorem frozen_of_projected (h : ∀ᶠ k : ℕ in atTop, R6ProjectedInput k) : Frozen :=
  frozen_of_good_pairs (r6_good_of_projected h)

end
end Goldbach.Dyadic2k.HighModulus
end

