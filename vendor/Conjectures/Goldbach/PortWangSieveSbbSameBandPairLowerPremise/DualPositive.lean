import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondSample

/- DualPositiveDefs -/
section

/-! Positive frequencies after grouping two labels by their product. -/

open Finset Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section
namespace BB.Second

def dualSigns : Finset ℤ := {1,-1}

theorem mem_dualSigns {u : ℤ} : u ∈ dualSigns ↔ |u| = 1 := by
  simp only [dualSigns, mem_insert, mem_singleton]
  rw [abs_eq (by norm_num : (0:ℤ) ≤ 1)]

def factorPairs (F M n : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 F) ×ˢ (Icc 1 M)).filter fun a => a.1 * a.2 = n

theorem mem_factorPairs {F M n : ℕ} {a : ℕ × ℕ} :
    a ∈ factorPairs F M n ↔ a.1 ∈ Icc 1 F ∧ a.2 ∈ Icc 1 M ∧ a.1 * a.2 = n := by
  rw [factorPairs, mem_filter, mem_product, and_assoc]

theorem factorPairs_card (F M n : ℕ) : (factorPairs F M n).card ≤ n.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro a ha
    obtain ⟨hf,hm,he⟩ := mem_factorPairs.mp ha
    have hf' := (mem_Icc.mp hf).1
    have hm' := (mem_Icc.mp hm).1
    exact Nat.mem_divisors.mpr ⟨⟨a.2,he.symm⟩, he ▸ (Nat.mul_pos hf' hm').ne'⟩
  · intro a ha b hb h
    obtain ⟨hf,_,he⟩ := mem_factorPairs.mp ha
    have he' := (mem_factorPairs.mp hb).2.2
    apply Prod.ext h
    apply Nat.eq_of_mul_eq_mul_left (mem_Icc.mp hf).1
    rw [he, h, he']

def posPacket (r s L Y : ℕ) (d τ ε : ℤ) (S T : Finset ℕ) (I : ℕ → Finset (ℕ × ℕ)) (J : Finset ℤ)
    (W : ℕ → (ℕ × ℕ) → ℤ → ℕ → ℂ) : ℂ :=
  ∑ k ∈ S, ∑ n ∈ T, ∑ a ∈ I n, ∑ j ∈ J, phase r (τ*k) (d*j) *
    ∑ y ∈ Icc 1 Y, W k a j y * geomTerm r s y ε (fun _ => 1) k (L*n)

end BB.Second
end

end

/- DualPositive -/
section

/-! Removing signs from the last complete sum. The three signs are
independent and the remaining product is summed over its factorizations. -/

open Finset Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section
namespace BB.Second

private theorem sign_abs {u : ℤ} (hu : |u| = 1) : u.natAbs = 1 := by
  rw [← Nat.cast_inj (R := ℤ), Int.natCast_natAbs, Nat.cast_one, hu]

private theorem sign_nat {u : ℤ} {x : ℕ} (hu : |u| = 1) (hx : 0 < x) :
    Int.sign (u*x) = u := by
  rw [Int.sign_mul, Int.sign_eq_one_of_pos (show (0:ℤ) < x by positivity), mul_one]
  simpa only [sign_abs hu, Nat.cast_one, mul_one] using Int.sign_mul_natAbs u

private theorem kl_sign {q : ℕ} [NeZero q] {sk : ℤ} (hsk : |sk| = 1) (m n : ZMod q) :
    kloostermanSum q ((sk:ZMod q)*m) n = kloostermanSum q m ((sk:ZMod q)*n) := by
  have hu : IsUnit (sk:ZMod q) :=
    (dual_unit sk q).2 (by rw [sign_abs hsk]; exact Nat.coprime_one_left _)
  simpa only [IsUnit.unit_spec] using (kloostermanSum_transfer_unit q m n hu.unit).symm

private def signedK (r s y : ℕ) (n k : ℤ) : ℂ :=
  if h : r.Coprime (s*y) ∧ s*y ≠ 0 then
    letI : NeZero (s*y) := ⟨h.2⟩
    kloostermanSum (s*y) k ((↑(ZMod.unitOfCoprime r h.1)⁻¹ : ZMod (s*y)) * (n:ZMod (s*y))) /
      (((r*s:ℕ):ℂ)*y)
  else 0

theorem dualKernel_pos {r s L f m y k : ℕ} {σ sm sy sk : ℤ}
    (hy : 0 < y) (hsy : |sy| = 1) (hsk : |sk| = 1) :
    dualKernel r s (sy*y) (σ*L*f*(sm*m)) (sk*k) =
      (Real.sqrt r : ℂ)⁻¹ *
        geomTerm r s y (-sy*sk*σ*sm) (fun _ => 1) k (L*(f*m)) := by
  have ha : (sy*y).natAbs = y := by rw [Int.natAbs_mul, sign_abs hsy, one_mul, Int.natAbs_natCast]
  change signedK r s (sy*y).natAbs (-Int.sign (sy*y)*(σ*L*f*(sm*m))) (sk*k) = _
  rw [ha, sign_nat hsy hy, signedK, geomTerm]
  split
  next h =>
    let : NeZero (s*y) := ⟨h.2⟩
    dsimp only
    rw [one_mul, Int.cast_mul, Int.cast_natCast, kl_sign hsk, inv_mul_eq_div, div_div]
    refine congrArg₂ (fun a b : ℂ => a / b) ?_ ?_
    · refine congrArg (kloostermanSum (s*y) k) ?_
      push_cast
      ring
    · have hh : (Real.sqrt r : ℂ)*(Real.sqrt r : ℂ) = r := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
      push_cast
      linear_combination -(s:ℂ)*y*hh
  next h => simp

theorem signed_split (M : ℕ) (f : ℤ → ℂ) :
    (∑ i ∈ nz M, f i) = ∑ s ∈ dualSigns, ∑ i ∈ Icc 1 M, f (s*i) := by
  let pos : ℕ → ℤ := fun n => n
  let neg : ℕ → ℤ := fun n => -(n:ℤ)
  have he : nz M = (Icc 1 M).image pos ∪ (Icc 1 M).image neg := by
    ext z
    simp only [nz, mem_erase, mem_Icc, mem_union, mem_image, pos, neg]
    constructor
    · rintro ⟨hz,hl,hu⟩
      by_cases h : 0 < z
      · exact Or.inl ⟨z.toNat, by omega, by omega⟩
      · exact Or.inr ⟨(-z).toNat, by omega, by omega⟩
    · rintro (⟨i,⟨hi,hi'⟩,rfl⟩ | ⟨i,⟨hi,hi'⟩,rfl⟩) <;> omega
  have hd : Disjoint ((Icc 1 M).image pos) ((Icc 1 M).image neg) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,h⟩ := mem_image.mp hz'
    dsimp [pos, neg] at h
    have := (mem_Icc.mp hi).1
    omega
  rw [he, sum_union hd, sum_image, sum_image]
  · norm_num [dualSigns, pos, neg]
  · intro i _ j _ h
    dsimp [neg] at h
    omega
  · intro i _ j _ h
    dsimp [pos] at h
    omega

theorem factorPairs_sum (F M : ℕ) (W : ℕ → ℕ → ℂ) :
    (∑ f ∈ Icc 1 F, ∑ m ∈ Icc 1 M, W f m) =
      ∑ n ∈ Icc 1 (F*M), ∑ a ∈ factorPairs F M n, W a.1 a.2 := by
  rw [← sum_product']
  symm
  apply sum_fiberwise_of_maps_to (g := fun a : ℕ × ℕ => a.1 * a.2)
  intro a ha
  obtain ⟨hf,hm⟩ := mem_product.mp ha
  obtain ⟨hf₀,hf₁⟩ := mem_Icc.mp hf
  obtain ⟨hm₀,hm₁⟩ := mem_Icc.mp hm
  exact mem_Icc.mpr ⟨Nat.mul_pos hf₀ hm₀, Nat.mul_le_mul hf₁ hm₁⟩

private theorem front_three {A B C D : Type} {s : Finset A} {t : Finset B} {u : Finset C}
    {v : Finset D} (f : A → B → C → D → ℂ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d) =
      ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c d := by
  calc
    _ = ∑ a ∈ s, ∑ b ∈ t, ∑ d ∈ v, ∑ c ∈ u, f a b c d :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a ∈ s, ∑ d ∈ v, ∑ b ∈ t, ∑ c ∈ u, f a b c d :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

private theorem front_four {A B C D E : Type} {s : Finset A} {t : Finset B} {u : Finset C}
    {v : Finset D} {w : Finset E} (f : A → B → C → D → E → ℂ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, ∑ e ∈ w, f a b c d e) =
      ∑ e ∈ w, ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d e := by
  calc
    _ = ∑ a ∈ s, ∑ e ∈ w, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d e :=
      sum_congr rfl fun a _ => front_three (f a)
    _ = _ := sum_comm

private theorem split_packet (F M Y K : ℕ) (J : Finset ℤ)
    (f : ℕ → ℤ → ℤ → ℤ → ℤ → ℂ) :
    (∑ l ∈ Icc 1 F, ∑ m ∈ nz M, ∑ j ∈ J, ∑ y ∈ nz Y, ∑ k ∈ nz K, f l m j y k) =
      ∑ sm ∈ dualSigns, ∑ sy ∈ dualSigns, ∑ sk ∈ dualSigns,
        ∑ k ∈ Icc 1 K, ∑ n ∈ Icc 1 (F*M), ∑ a ∈ factorPairs F M n, ∑ j ∈ J, ∑ y ∈ Icc 1 Y,
          f a.1 (sm*a.2) j (sy*y) (sk*k) := by
  simp_rw [signed_split]
  rw [sum_comm]
  refine sum_congr rfl fun sm _ => ?_
  rw [front_three]
  refine sum_congr rfl fun sy _ => ?_
  rw [front_four]
  refine sum_congr rfl fun sk _ => ?_
  rw [front_four]
  refine sum_congr rfl fun k _ => ?_
  rw [factorPairs_sum]

private theorem packet_all (r s d e L F M Y K : ℕ) (σ : ℤ) (J : Finset ℤ)
    (W : ℕ → ℤ → ℤ → ℤ → ℤ → ℂ) :
    packetFin r s d e L F M Y K σ J W =
      ∑ f ∈ Icc 1 F, ∑ m ∈ nz M, ∑ j ∈ J, ∑ y ∈ nz Y, ∑ k ∈ nz K,
        phase r (Int.sign y*k) ((d:ℤ)*j*e) * dualKernel r s y (σ*L*f*m) k * W f m j y k := by
  refine sum_congr rfl fun f _ => sum_congr rfl fun m _ => sum_congr rfl fun j _ => ?_
  apply sum_subset (filter_subset _ _)
  intro y hy hny
  have hn : ¬r.Coprime (s*y.natAbs) := fun h => hny (mem_filter.mpr ⟨hy,h⟩)
  simp [dualKernel, hn]

theorem packetFin_eq (r s d e L F M Y K : ℕ) (σ : ℤ) (J : Finset ℤ)
    (W : ℕ → ℤ → ℤ → ℤ → ℤ → ℂ) :
    packetFin r s d e L F M Y K σ J W = (Real.sqrt r : ℂ)⁻¹ *
      ∑ sm ∈ dualSigns, ∑ sy ∈ dualSigns, ∑ sk ∈ dualSigns,
        posPacket r s L Y ((d:ℤ)*e) (sy*sk) (-sy*sk*σ*sm)
          (Icc 1 K) (Icc 1 (F*M)) (factorPairs F M) J
          (fun k a j y => W a.1 (sm*a.2) j (sy*y) (sk*k)) := by
  rw [packet_all, split_packet]
  simp only [posPacket, mul_sum]
  refine sum_congr rfl fun sm _ => sum_congr rfl fun sy hsy =>
    sum_congr rfl fun sk hsk => sum_congr rfl fun k _ => sum_congr rfl fun n _ =>
    sum_congr rfl fun a ha => sum_congr rfl fun j _ => sum_congr rfl fun y hy => ?_
  have hy' := (mem_Icc.mp hy).1
  have hsy' := mem_dualSigns.mp hsy
  have hsk' := mem_dualSigns.mp hsk
  rw [sign_nat hsy' hy', dualKernel_pos hy' hsy' hsk', (mem_factorPairs.mp ha).2.2,
    mul_assoc sy sk, mul_right_comm (d:ℤ) j]
  ring

private theorem signs_bound {f : ℤ → ℂ} {B : ℝ}
    (h : ∀ u : ℤ, |u| = 1 → ‖f u‖ ≤ B) : ‖∑ u ∈ dualSigns, f u‖ ≤ 2 * B := by
  rw [dualSigns, sum_insert (by norm_num), sum_singleton, two_mul]
  exact (norm_add_le _ _).trans (add_le_add (h 1 (by norm_num)) (h (-1) (by norm_num)))

theorem packetFin_bound {r s d e L F M Y K : ℕ} {σ : ℤ} {J : Finset ℤ}
    {W : ℕ → ℤ → ℤ → ℤ → ℤ → ℂ} {B : ℝ}
    (h : ∀ sm sy sk : ℤ, |sm| = 1 → |sy| = 1 → |sk| = 1 →
      ‖posPacket r s L Y ((d:ℤ)*e) (sy*sk) (-sy*sk*σ*sm)
          (Icc 1 K) (Icc 1 (F*M)) (factorPairs F M) J
          (fun k a j y => W a.1 (sm*a.2) j (sy*y) (sk*k))‖ ≤ B) :
    ‖packetFin r s d e L F M Y K σ J W‖ ≤ 8 * B / Real.sqrt r := by
  rw [packetFin_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_eq_div, show 8 * B = 2 * (2 * (2 * B)) by ring]
  exact div_le_div_of_nonneg_right (signs_bound fun sm hm => signs_bound fun sy hy =>
    signs_bound fun sk hk => h sm sy sk hm hy hk) (Real.sqrt_nonneg _)

end BB.Second
end

end
