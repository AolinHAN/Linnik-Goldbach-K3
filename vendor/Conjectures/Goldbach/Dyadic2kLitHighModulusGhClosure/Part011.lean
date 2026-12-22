import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part010


/- Source module R3GroupTiles

-/
section
open Finset Filter ArithmeticFunction

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r3TwoKeys (p : (ℕ × ℕ) × (ℕ × ℕ)) : Fin 2 → ℕ × ℕ :=
  ![p.1,p.2]

def r3FourKeys (p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) : Fin 4 → ℕ × ℕ :=
  ![p.1.1,p.1.2,p.2.1,p.2.2]

theorem r3_slot_base_bounds {H W C n : ℕ} (hH : 1 < H)
    (hc : C = r3Cut H ∨ C = Nat.sqrt H) {A : ArithmeticFunction ℝ} {p : ℕ × ℕ}
    (hp : p ∈ (r3Slot H W C A).cells) (hn : (r3Slot H W C A).wt p n ≠ 0) :
    r3Base H W p.1 ≤ r3Y H ∧ r3Base H W p.2 ≤ (H:ℝ)^(561/1000:ℝ) := by
  have hn₀ : 0 < n := Nat.pos_of_ne_zero (by intro he; simp [he] at hn)
  change (if n ≤ H ∧ r3Key H W n = p then A n * ablSmallSmoothFactorMass
    (r3Primes H : Set ℕ) (r3Y H) n else 0) ≠ 0 at hn
  rw [r3_small_mass _ hn₀] at hn
  have hkey : n ≤ H ∧ r3Key H W n = p := by
    by_contra h
    simp [h] at hn
  have hs : (r3S H n:ℝ) ≤ r3Y H := by
    by_contra h
    simp [h] at hn
  constructor
  · obtain ⟨hd,h₀,_⟩ := r3_factors H hn₀
    have hh := mem_Ioc.mpr ⟨h₀,(Nat.le_of_dvd hn₀ hd).trans hkey.1⟩
    rw [← hkey.2]
    exact (r3_grid_point hH W _ hh).2.2.1.trans hs
  · have h₁ := r3_base_ge H W p.1
    have h₂ := zero_le_one.trans (r3_base_ge H W p.2)
    have h₃ : r3Base H W p.2 ≤ r3Size H W p := le_mul_of_one_le_left h₂ h₁
    have hρ := one_le_pow₀ (le_add_of_nonneg_right (r3_rho_nonneg H W)) (n := 2)
    have hu : r3Base H W p.2 ≤ (C:ℝ) :=
      h₃.trans ((le_mul_of_one_le_left (h₂.trans h₃) hρ).trans (mem_filter.mp hp).2)
    refine hu.trans ?_
    rcases hc with rfl|rfl
    · exact Nat.floor_le (by positivity)
    · refine Real.nat_sqrt_le_real_sqrt.trans ?_
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH.le) (by norm_num)

theorem r3_two_grouping (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ i ∈ r3Keep H P 4 (r3TwoTiles H (P+2)),
      (∃ n ∈ (Ico 1 H).filter Odd, (r3TwoTiles H (P+2)).wt i n ≠ 0) →
      ∃ t j, R3Grouping H P univ (r3TwoKeys i) t j := by
  filter_upwards [eventually_gt_atTop 1,r3_grouping (ι := Fin 2) P] with H hH hg i hi hn
  obtain ⟨n,_,hne⟩ := hn
  obtain ⟨hi,hl,hu⟩ := mem_filter.mp hi
  obtain ⟨h₁,h₂⟩ := mem_product.mp hi
  change ((r3LogTiles H (P+2)).wt i.1 * (r3MobTiles H (P+2)).wt i.2) n ≠ 0 at hne
  obtain ⟨a,b,_,ha,hb⟩ := r3_mul_ne hne
  have he : (∏ k, r3Size H (P+2) (r3TwoKeys i k)) = (r3TwoTiles H (P+2)).base i := by
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
    rfl
  refine hg _ _ (by simp) ?_ (by rw [he]; exact hl) ?_
  · intro k _
    fin_cases k
    · exact r3_slot_base_bounds hH (.inl rfl) h₁ ha
    · exact r3_slot_base_bounds hH (.inr rfl) h₂ hb
  · rw [he,card_univ,Fintype.card_fin]
    exact hu

theorem r3_four_grouping (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ i ∈ r3Keep H P 8 (r3FourTiles H (P+2)),
      (∃ n ∈ (Ico 1 H).filter Odd, (r3FourTiles H (P+2)).wt i n ≠ 0) →
      ∃ t j, R3Grouping H P univ (r3FourKeys i) t j := by
  filter_upwards [eventually_gt_atTop 1,r3_grouping (ι := Fin 4) P] with H hH hg i hi hn
  obtain ⟨n,_,hne⟩ := hn
  obtain ⟨hi,hl,hu⟩ := mem_filter.mp hi
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
  obtain ⟨h₁,h₂⟩ := mem_product.mp hi₁
  obtain ⟨h₃,h₄⟩ := mem_product.mp hi₂
  let W := P+2
  change (((r3LogTiles H W).wt i.1.1 * (r3MobTiles H W).wt i.1.2) *
    ((r3OneTiles H W).wt i.2.1 * (r3MobTiles H W).wt i.2.2)) n ≠ 0 at hne
  obtain ⟨a,b,_,ha,hb⟩ := r3_mul_ne hne
  obtain ⟨x,y,_,hx,hy⟩ := r3_mul_ne ha
  obtain ⟨z,w,_,hz,hw⟩ := r3_mul_ne hb
  have he : (∏ k, r3Size H (P+2) (r3FourKeys i k)) = (r3FourTiles H (P+2)).base i := by
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
    rw [← mul_assoc]
    rfl
  refine hg _ _ (by simp) ?_ (by rw [he]; exact hl) ?_
  · intro k _
    fin_cases k
    · exact r3_slot_base_bounds hH (.inl rfl) h₁ hx
    · exact r3_slot_base_bounds hH (.inr rfl) h₂ hy
    · exact r3_slot_base_bounds hH (.inl rfl) h₃ hz
    · exact r3_slot_base_bounds hH (.inr rfl) h₄ hw
  · rw [he,card_univ,Fintype.card_fin]
    exact hu

theorem r3_band_fiber {H W i : ℕ} (hH : 1 < H) {A : ArithmeticFunction ℝ}
    (hf : ∀ n, A n ≠ 0 → n ∈ r3Fiber H W i) :
    R3Band H W 1 (r3Base H W i) A := by
  refine ⟨r3_base_ge _ _ _,fun n hn => ?_⟩
  obtain ⟨hm,hi⟩ := mem_filter.mp (hf n hn)
  rw [← hi,pow_one]
  exact (r3_grid_point hH W _ hm).2.2

theorem r3_smooth_band {H : ℕ} (hH : 1 < H) (W i : ℕ) (f : ℕ → ℝ) :
    R3Band H W 1 (r3Base H W i) (r3Smooth H W i f) := by
  refine r3_band_fiber hH fun n hn => ?_
  by_contra h
  simp [r3Smooth_eval,h] at hn

theorem r3_rough_band {H : ℕ} (hH : 1 < H) (W i : ℕ) (f : ℕ → ℝ) :
    R3Band H W 1 (r3Base H W i) (r3Rough H W i f) := by
  refine r3_band_fiber hH fun n hn => ?_
  by_contra h
  simp [r3Rough_eval,h] at hn

variable {ι : Type*} [DecidableEq ι]

def r3ShortSide (H W : ℕ) (p : ι → ℕ × ℕ) (t : Finset ι) (g : ι → ℕ → ℝ) :=
  ∏ i ∈ t, r3Rough H W (p i).2 (g i)

def r3LongSide (H W : ℕ) (p : ι → ℕ × ℕ) (s t : Finset ι) (f g : ι → ℕ → ℝ) :=
  (∏ i ∈ s, r3Smooth H W (p i).1 (f i)) * (∏ i ∈ s \ t, r3Rough H W (p i).2 (g i))

theorem r3_group_eq {H W : ℕ} {s t : Finset ι} (ht : t ⊆ s)
    (p : ι → ℕ × ℕ) (f g : ι → ℕ → ℝ) :
    (∏ i ∈ s, r3Sep H W (p i) (f i) (g i)) =
      r3LongSide H W p s t f g * r3ShortSide H W p t g := by
  unfold r3LongSide r3ShortSide r3Sep
  rw [prod_mul_distrib,mul_assoc,prod_sdiff ht]

theorem R3Grouping.realized {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
    (hg : R3Grouping H P s p t j) (hH : 1 < H) (f g : ι → ℕ → ℝ) :
    let F := r3ShortSide H (P+2) p t g
    let G := r3LongSide H (P+2) p s t f g
    (∀ n, F n ≠ 0 → n ∈ Ioc (r3N H P p t) (2*r3N H P p t)) ∧
    (∀ m, G m ≠ 0 → m ∈ Ioc (r3MSize H P p s t) (2*r3MSize H P p s t)) ∧
    (∀ n m, F n ≠ 0 → G m ≠ 0 → m*n < H) :=
  hg.support (A := fun i => r3Smooth H (P+2) (p i).1 (f i))
    (B := fun i => r3Rough H (P+2) (p i).2 (g i))
    (fun i _ => r3_smooth_band hH _ _ _) (fun i _ => r3_rough_band hH _ _ _)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4Slots

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def R4Eq (H : ℕ) (A B : ArithmeticFunction ℝ) : Prop := ∀ n ∈ Ioc 0 H, A n = B n

theorem R4Eq.mul {H : ℕ} {A B C D : ArithmeticFunction ℝ} (h : R4Eq H A B) (g : R4Eq H C D) :
    R4Eq H (A*C) (B*D) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun p hp => ?_
  have hn' : n ∈ Ico 1 (H+1) := mem_Ico.mpr ⟨(mem_Ioc.mp hn).1,Nat.lt_succ_of_le (mem_Ioc.mp hn).2⟩
  obtain ⟨_,_,hu,hv⟩ := r3_tile_factors hn' hp
  exact congrArg₂ (· * ·) (h _ (mem_Ioc.mpr ⟨(mem_Ico.mp hu).1,Nat.le_of_lt_succ (mem_Ico.mp hu).2⟩))
    (g _ (mem_Ioc.mpr ⟨(mem_Ico.mp hv).1,Nat.le_of_lt_succ (mem_Ico.mp hv).2⟩))

def r4w₂ (l : ℕ → ℝ) : Fin 2 → ℕ → ℝ := ![l,r3Mu]
def r4w₄ (l : ℕ → ℝ) : Fin 4 → ℕ → ℝ := ![l,r3Mu,r3U,r3Mu]

theorem r4_kind₂ {f : ℕ → ℝ} (h : R4Kind f) : ∀ i, R4Kind (r4w₂ f i) := by
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact h
  · exact Or.inr (Or.inl rfl)

theorem r4_kind₄ {f : ℕ → ℝ} (h : R4Kind f) : ∀ i, R4Kind (r4w₄ f i) := by
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl|rfl|rfl|rfl
  · exact h
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

def r4Terms {d : ℕ} (H W : ℕ) (p : Fin d → ℕ × ℕ)
    (f g : Fin d → ℕ → ℝ) :=
  ∏ i, r3Sep H W (p i) (f i) (g i)

theorem r4_two_sep {H W : ℕ} (hH : 1 < H)
    {i : (ℕ × ℕ) × (ℕ × ℕ)} (hi : i ∈ (r3TwoTiles H W).cells) :
    R4Eq H ((r3TwoTiles H W).wt i)
      (r4Terms H W (r3TwoKeys i) (r4w₂ r3Log) (r4w₂ r3U) +
       r4Terms H W (r3TwoKeys i) (r4w₂ r3U) (r4w₂ r3Log)) := by
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
  have hl : R4Eq H ((r3LogTiles H W).wt i.1)
      (r3Sep H W i.1 r3Log r3U + r3Sep H W i.1 r3U r3Log) :=
    fun _ hn => r3_log_separated hH hi₁ hn
  have hm : R4Eq H ((r3MobTiles H W).wt i.2) (r3Sep H W i.2 r3Mu r3Mu) :=
    fun _ hn => r3_mob_separated hH hi₂ hn
  have h := hl.mul hm
  rw [add_mul] at h
  simp only [r4Terms,Fin.prod_univ_two]
  exact h

theorem r4_four_sep {H W : ℕ} (hH : 1 < H)
    {i : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))} (hi : i ∈ (r3FourTiles H W).cells) :
    R4Eq H ((r3FourTiles H W).wt i)
      (r4Terms H W (r3FourKeys i) (r4w₄ r3Log) (r4w₄ r3U) +
       r4Terms H W (r3FourKeys i) (r4w₄ r3U) (r4w₄ r3Log)) := by
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
  obtain ⟨hi₃,hi₄⟩ := mem_product.mp hi₂
  have hz : R4Eq H ((r3OneTiles H W).wt i.2.1) (r3Sep H W i.2.1 r3U r3U) :=
    fun _ hn => r3_one_separated hH hi₃ hn
  have hm : R4Eq H ((r3MobTiles H W).wt i.2.2) (r3Sep H W i.2.2 r3Mu r3Mu) :=
    fun _ hn => r3_mob_separated hH hi₄ hn
  have h := (r4_two_sep hH hi₁).mul (hz.mul hm)
  rw [add_mul] at h
  simp only [r4Terms,Fin.prod_univ_two] at h
  simp only [r4Terms,Fin.prod_univ_four,mul_assoc]
  simp only [mul_assoc] at h
  exact h

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4Common

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r4X (H N : ℕ) := hbSplit (Real.log N / Real.log H)
def R4CommonAt (J P A k : ℕ) : Prop :=
  let H : ℕ := 2^k
  ∀ d : ℕ, d = 2 ∨ d = 4 → ∀ (p : Fin d → ℕ × ℕ) (t : Finset (Fin d)) (j : Fin d),
    R3Grouping H P univ p t j →
    ∀ (f g : Fin d → ℕ → ℝ), (∀ i, R4Kind (f i)) → (∀ i, R4Kind (g i)) →
    R4Test J k (r4X H (r3N H P p t))
      (r3LongSide H (P+2) p univ t f g * r3ShortSide H (P+2) p t g)
      (((H:ℝ)/(Real.log H)^A)/2)

def R4Common : Prop :=
  DirichletGRH → ∀ J P A : ℕ, ∀ᶠ k : ℕ in atTop, R4CommonAt J P A k

theorem r4_to_single {J P A k d : ℕ} {p : Fin d → ℕ × ℕ}
    {t : Finset (Fin d)} {j : Fin d}
    (h : R4CommonAt J P A k) (hd : d = 2 ∨ d = 4)
    (hg : R3Grouping (2^k) P univ p t j) {w : (ℕ → ℝ) → Fin d → ℕ → ℝ}
    (hw : ∀ {f}, R4Kind f → ∀ i, R4Kind (w f i))
    {F : ArithmeticFunction ℝ}
    (he : R4Eq (2^k) F
      (r4Terms (2^k) (P+2) p (w r3Log) (w r3U) + r4Terms (2^k) (P+2) p (w r3U) (w r3Log))) :
    r3OneTest J k (fun r => hbCentered (2^k) r F)
      (((2^k:ℕ):ℝ)/(Real.log ((2^k:ℕ):ℝ))^A) := by
  have hl := hw (f := r3Log) (.inr (.inr rfl))
  have hu := hw (f := r3U) (.inl rfl)
  unfold r4Terms at he
  rw [r3_group_eq hg.sub,r3_group_eq hg.sub] at he
  exact r4_joint hg.box.exponent he (h d hd p t j hg _ _ hl hu) (h d hd p t j hg _ _ hu hl)

theorem r4_local_two (h : R4Common) : r3Local 1 4 r3TwoTiles := by
  intro hg J
  let P := r3Power J 1
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J P (r3TestLoss J 1 4),hp.eventually (r3_two_grouping P),
    hp.eventually_gt_atTop 1] with k htest hgrp hH
  dsimp only
  intro i hi hn
  obtain ⟨t,j,ht⟩ := hgrp i hi hn
  exact r4_to_single (w := r4w₂) htest (.inl rfl) ht r4_kind₂
    (r4_two_sep hH (mem_filter.mp hi).1)

theorem r4_local_four (h : R4Common) : r3Local 3 8 r3FourTiles := by
  intro hg J
  let P := r3Power J 3
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J P (r3TestLoss J 3 8),hp.eventually (r3_four_grouping P),
    hp.eventually_gt_atTop 1] with k htest hgrp hH
  dsimp only
  intro i hi hn
  obtain ⟨t,j,ht⟩ := hgrp i hi hn
  exact r4_to_single (w := r4w₄) htest (.inr rfl) ht r4_kind₄
    (r4_four_sep hH (mem_filter.mp hi).1)

theorem frozen_of_common_bilinear (h : R4Common) : Frozen :=
  frozen_of_local_mesh (r4_local_two h) (r4_local_four h)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4Dyads

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r4Tag (H : ℕ) (p : ℕ × ℕ) :=
  (r4Dyad p.1, r4Dyad (r3S H p.2), r4Dyad (r3T H p.2))

def r4Tags (k : ℕ) :=
  let I := (range (k+1)).image (fun i => (2:ℕ)^i)
  I ×ˢ I ×ˢ I

def r4Slice (k : ℕ) (t : ℕ × ℕ × ℕ) := (r4Pairs k).filter fun p => r4Tag (2^k) p = t

def r4Sum (k : ℕ) (t : ℕ × ℕ × ℕ) (piece α β : ℕ → ℝ) (u v : ℕ → ℂ) :=
  hbTest (r4Slice k t) (r3S (2^k)) (r3T (2^k)) piece α (r3SmallBeta (2^k) β) u v

theorem r4_tag_range (k : ℕ) (p : ℕ × ℕ) (hp : p ∈ r4Pairs k) :
    r4Tag (2^k) p ∈ r4Tags k := by
  have h₀ : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast (one_le_pow₀ (by decide : (1:ℕ) ≤ 2))
  have hd : hbD k ≤ 2^k := by
    simpa only [hbD,Real.rpow_one,Nat.floor_natCast] using Nat.floor_mono
      (Real.rpow_le_rpow_of_exponent_le h₀ (show (14/25:ℝ) ≤ 1 by norm_num))
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
  obtain ⟨ht,hb⟩ := mem_Ioc.mp hb
  have hm (x : ℕ) (hx : x ≤ hbD k) :
      r4Dyad x ∈ (range (k+1)).image (fun i => (2:ℕ)^i) := by
    have hu := Nat.log_mono_right (b := 2) (hx.trans hd)
    rw [Nat.log_pow (by decide)] at hu
    exact mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hu),rfl⟩
  have hf := (r3_factors (2^k) ht).1
  exact mem_product.mpr ⟨hm _ (mem_Ioc.mp ha).2,mem_product.mpr
    ⟨hm _ ((Nat.le_of_dvd ht hf).trans hb),hm _ ((Nat.le_of_dvd ht (Nat.div_dvd_of_dvd hf)).trans hb)⟩⟩

theorem r4_split (k : ℕ) (piece α β : ℕ → ℝ) (u v : ℕ → ℂ) :
    hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k)) piece α (r3SmallBeta (2^k) β) u v =
      ∑ t ∈ r4Tags k, r4Sum k t piece α β u v := by
  unfold hbTest
  exact (sum_fiberwise_of_maps_to (r4_tag_range k) _).symm

theorem r4_card_tags (k : ℕ) : (r4Tags k).card ≤ (k+1)^3 := by
  have h : ((range (k+1)).image (fun i => (2:ℕ)^i)).card ≤ k+1 :=
    card_image_le.trans_eq (card_range _)
  simp only [r4Tags,card_product]
  exact (Nat.mul_le_mul h (Nat.mul_le_mul h h)).trans_eq (by ring)

structure R4Scale (H : ℕ) (x : ℝ) (Q D R : ℕ) : Prop where
  qpos : 0 < Q
  dpos : 0 < D
  rpos : 0 < R
  qmax : (Q:ℝ) ≤ (H:ℝ)^x
  dmax : (D:ℝ) ≤ r3Y H
  rmax : (R:ℝ) ≤ (H:ℝ)^(14/25-x)
  lower : (H:ℝ)^(49999/100000:ℝ) < 8*(Q:ℝ)*D*R

theorem r4_scale_of_ne {k J : ℕ} {x : ℝ} {α β piece : ℕ → ℝ} {u v : ℕ → ℂ}
    {Q D R : ℕ} (h : FactorPair J k x α β) (hn : r4Sum k (Q,D,R) piece α β u v ≠ 0) :
    R4Scale (2^k) x Q D R := by
  unfold r4Sum hbTest at hn
  obtain ⟨p,hsl,hw⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hp,htag⟩ := mem_filter.mp hsl
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hq := (mem_Ioc.mp ha).1
  have hh := (mem_Ioc.mp hb).1
  have hx : α p.1 ≠ 0 := by intro he; simp [he] at hw
  have hy : β p.2 ≠ 0 := by intro he; simp [r3SmallBeta,he] at hw
  have hs : (r3S (2^k) p.2:ℝ) ≤ r3Y (2^k) := by
    by_contra h
    simp [r3SmallBeta,r3_small_mass (2^k) hh,h] at hw
  obtain ⟨hd,hs₀,ht,_,_⟩ := r3_factors (2^k) hh
  obtain ⟨h₁,h₂,_⟩ := r4_dyad_range hq
  obtain ⟨h₃,h₄,_⟩ := r4_dyad_range hs₀
  obtain ⟨h₅,h₆,_⟩ := r4_dyad_range ht
  simp only [r4Tag,Prod.mk.injEq] at htag
  obtain ⟨rfl,rfl,rfl⟩ := htag
  have hk : ((2^k:ℕ):ℝ)^(49999/100000:ℝ) < ((8*r4Triple (2^k) p.1 p.2 : ℕ) : ℝ) := Nat.lt_of_floor_lt (mem_filter.mp hp).2
  have h₀ : 0 < ((2^k:ℕ):ℝ) := by positivity
  refine ⟨h₁,h₃,h₅,?_,(Nat.cast_le.mpr h₄).trans hs,?_,?_⟩
  · exact (Nat.cast_le.mpr (h₂.trans (le_of_not_gt (mt (h.2 _).1 hx)))).trans (Nat.floor_le (by positivity))
  · exact (Nat.cast_le.mpr ((h₆.trans (Nat.le_of_dvd hh (Nat.div_dvd_of_dvd hd))).trans
      (le_of_not_gt (mt (h.2 _).2 hy)))).trans (Nat.floor_le (by positivity))
  · exact hk.trans_eq (by simp only [r4Triple,Nat.cast_mul,Nat.cast_ofNat]; ring)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4Triples

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r4Band (Q : ℕ) := (Ico Q (2*Q)).filter (fun q => Odd q ∧ r4Dyad q = Q)
def r4Ds (H D : ℕ) := (r4Band D).filter (fun d : ℕ =>
  (d:ℝ) ≤ r3Y H ∧ smoothMask (r3Primes H : Set ℕ) d = 1)
def r4Rs (H R : ℕ) := (r4Band R).filter (fun r => roughMask (r3Primes H : Set ℕ) r = 1)
def r4Moduli (H Q D R : ℕ) := r4Band Q ×ˢ r4Ds H D ×ˢ r4Rs H R

def r4Γ (α : ℕ → ℝ) (u : ℕ → ℂ) (q d : ℕ) := (α q : ℂ) * u (q*d)
def r4Λ (β : ℕ → ℝ) (v : ℕ → ℂ) (d r : ℕ) := (β (d*r) : ℂ) * v r

def r4Form (H Q D R : ℕ) (γ ell : ℕ → ℕ → ℂ) (piece : ℕ → ℝ) : ℂ :=
  ∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D, ∑ r ∈ r4Rs H R,
    γ q d * ell d r * (piece (q*(d*r)) : ℂ)

theorem r4_product_le {J k : ℕ} {x : ℝ} {α β : ℕ → ℝ}
    (h : FactorPair J k x α β) {q b : ℕ} (ha : α q ≠ 0) (hb : β b ≠ 0) :
    q*b ≤ hbD k := by
  have h₁ : (q:ℝ) ≤ ((2^k:ℕ):ℝ)^x :=
    (Nat.cast_le.mpr (le_of_not_gt (mt (h.2 _).1 ha))).trans (Nat.floor_le (by positivity))
  have h₂ : (b:ℝ) ≤ ((2^k:ℕ):ℝ)^(14/25-x) :=
    (Nat.cast_le.mpr (le_of_not_gt (mt (h.2 _).2 hb))).trans (Nat.floor_le (by positivity))
  unfold hbD
  apply Nat.le_floor
  rw [Nat.cast_mul]
  apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq
  rw [← Real.rpow_add (by positivity),add_sub_cancel]

theorem r4_mem_band {n Q : ℕ} (ho : Odd n) (he : r4Dyad n = Q) : n ∈ r4Band Q := by
  subst Q
  have h := r4_dyad_range (ho.pos)
  exact mem_filter.mpr ⟨mem_Ico.mpr h.2,ho,rfl⟩

def r4Lift (H : ℕ) (p : ℕ × ℕ) := (p.1,r3S H p.2,r3T H p.2)
def r4Down (w : ℕ × ℕ × ℕ) := (w.1,w.2.1*w.2.2)

theorem r4_lift_mem {k Q D R : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ r4Slice k (Q,D,R)) (hy : (r3S (2^k) p.2:ℝ) ≤ r3Y (2^k)) :
    r4Lift (2^k) p ∈ r4Moduli (2^k) Q D R := by
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  have ho := (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).2).2
  obtain ⟨hq,hb⟩ := Nat.odd_mul.mp ho
  obtain ⟨_,_,_,hf,hs,ht⟩ := r3_factors (2^k) (hb.pos)
  have ho' := Nat.odd_mul.mp (show Odd (r3S (2^k) p.2*r3T (2^k) p.2) by rwa [hf])
  simp only [r4Tag,Prod.mk.injEq] at he
  exact mem_product.mpr ⟨r4_mem_band hq he.1,mem_product.mpr
    ⟨mem_filter.mpr ⟨r4_mem_band ho'.1 he.2.1,hy,hs⟩,
     mem_filter.mpr ⟨r4_mem_band ho'.2 he.2.2,ht⟩⟩⟩

theorem r4_down_mem {k Q D R : ℕ} {x : ℝ} (h : R4Scale (2^k) x Q D R)
    {w : ℕ × ℕ × ℕ} (hw : w ∈ r4Moduli (2^k) Q D R)
    (hd : w.1*(w.2.1*w.2.2) ≤ hbD k) :
    r4Down w ∈ r4Slice k (Q,D,R) ∧
      (r3S (2^k) (r4Down w).2:ℝ) ≤ r3Y (2^k) ∧ r4Lift (2^k) (r4Down w) = w := by
  rcases w with ⟨q,d,r⟩
  obtain ⟨hq,hm⟩ := mem_product.mp hw
  obtain ⟨hd',hr⟩ := mem_product.mp hm
  obtain ⟨hd',hy,hs⟩ := mem_filter.mp hd'
  obtain ⟨hr,ht⟩ := mem_filter.mp hr
  obtain ⟨_,hq₁,hq₂⟩ := mem_filter.mp hq
  obtain ⟨_,hd₁,hd₂⟩ := mem_filter.mp hd'
  obtain ⟨_,hr₁,hr₂⟩ := mem_filter.mp hr
  obtain ⟨h₁,h₂⟩ := r3_factor_unique hs ht
  have hq₀ := hq₁.pos
  have hb := Nat.odd_mul.mpr ⟨hd₁,hr₁⟩
  have hb₀ := hb.pos
  change q*(d*r) ≤ hbD k at hd
  have hm : (q,d*r) ∈ hbPairs (hbD k) := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hq₀,(Nat.le_mul_of_pos_right _ hb₀).trans hd⟩,
    mem_Ioc.mpr ⟨hb₀,(Nat.le_mul_of_pos_left _ hq₀).trans hd⟩⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hq₀ hb₀,hd⟩,Nat.odd_mul.mpr ⟨hq₁,hb⟩⟩⟩
  have hl : hbT k < 8*(Q*D*R) := by
    apply Nat.floor_lt (by positivity) |>.mpr
    exact h.lower.trans_eq (by simp only [Nat.cast_mul,Nat.cast_ofNat]; ring)
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hm,?_⟩,?_⟩,?_,?_⟩
  · simpa only [r4Down,r4Triple,h₁,h₂,hq₂,hd₂,hr₂] using hl
  · simp only [r4Tag,r4Down,h₁,h₂,hq₂,hd₂,hr₂]
  · simpa only [r4Down,h₁] using hy
  · simp only [r4Lift,r4Down,h₁,h₂]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4Modulus

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r4Row (H : ℕ) (piece α β : ℕ → ℝ) (u v : ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  ((α p.1 * r3SmallBeta H β p.2 * piece (p.1*p.2) : ℝ) : ℂ) *
    u (p.1 * r3S H p.2) * v (r3T H p.2)

def r4Row3 (piece α β : ℕ → ℝ) (u v : ℕ → ℂ) (w : ℕ × ℕ × ℕ) : ℂ :=
  r4Γ α u w.1 w.2.1 * r4Λ β v w.2.1 w.2.2 * (piece (w.1*(w.2.1*w.2.2)) : ℂ)

theorem r4_form_eq {k J : ℕ} {x : ℝ} {α β : ℕ → ℝ} {Q D R : ℕ}
    (hf : FactorPair J k x α β) (h : R4Scale (2^k) x Q D R)
    (piece : ℕ → ℝ) (u v : ℕ → ℂ) :
    r4Sum k (Q,D,R) piece α β u v =
      r4Form (2^k) Q D R (r4Γ α u) (r4Λ β v) piece := by
  let H : ℕ := 2^k
  let I := r4Slice k (Q,D,R)
  let S := I.filter fun p => (r3S H p.2:ℝ) ≤ r3Y H
  let T := (r4Moduli H Q D R).filter fun w => w.1*(w.2.1*w.2.2) ≤ hbD k
  let F := r4Row H piece α β u v
  let G := r4Row3 piece α β u v
  have ha : r4Sum k (Q,D,R) piece α β u v = ∑ p ∈ S, F p := by
    change (∑ p ∈ I, F p) = _
    symm
    refine sum_subset (filter_subset _ _) fun p hp hn => ?_
    have hh := (mem_Ioc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp
      (mem_filter.mp hp).1).1).1).2).1
    have hs : ¬ (r3S H p.2:ℝ) ≤ r3Y H := fun hx => hn (mem_filter.mpr ⟨hp,hx⟩)
    simp [F,r4Row,r3SmallBeta,r3_small_mass H hh,hs]
  have hb : (∑ w ∈ T, G w) = r4Form H Q D R (r4Γ α u) (r4Λ β v) piece := by
    have hw : (∑ w ∈ r4Moduli H Q D R, G w) =
        r4Form H Q D R (r4Γ α u) (r4Λ β v) piece := by
      simp only [r4Moduli,sum_product,G,r4Row3,r4Form]
    rw [← hw]
    refine sum_subset (filter_subset _ _) fun w hw hn => ?_
    by_cases hx : α w.1 = 0
    · simp [G,r4Row3,r4Γ,hx]
    have hy : β (w.2.1*w.2.2) = 0 := by
      by_contra hne
      exact hn (mem_filter.mpr ⟨hw,r4_product_le hf hx hne⟩)
    simp [G,r4Row3,r4Λ,hy]
  have hp (p : ℕ × ℕ) (hp : p ∈ S) : 0 < p.2 ∧ p.1*p.2 ≤ hbD k := by
    have hm : p ∈ hbPairs (hbD k) :=
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    exact ⟨(mem_Ioc.mp (mem_product.mp (mem_filter.mp hm).1).2).1,
      (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hm).2).1).2⟩
  have hw (w : ℕ × ℕ × ℕ) (hw : w ∈ T) :=
    r4_down_mem h (mem_filter.mp hw).1 (mem_filter.mp hw).2
  refine ha.trans (Eq.trans ?_ hb)
  refine sum_bij' (fun p _ => r4Lift H p) (fun w _ => r4Down w) ?_ ?_ ?_ ?_ ?_
  · intro p h'
    obtain ⟨hh,hd⟩ := hp p h'
    exact mem_filter.mpr ⟨r4_lift_mem (mem_filter.mp h').1 (mem_filter.mp h').2,
      by simpa only [r4Lift,(r3_factors H hh).2.2.2.1] using hd⟩
  · intro w h'
    exact mem_filter.mpr ⟨(hw w h').1,(hw w h').2.1⟩
  · intro p h'
    simp only [r4Down,r4Lift,(r3_factors H (hp p h').1).2.2.2.1]
  · exact fun w h' => (hw w h').2.2
  · intro p h'
    have hh := (hp p h').1
    have hs : (r3S H p.2:ℝ) ≤ r3Y H := (mem_filter.mp h').2
    simp only [F,G,r4Row,r4Row3,r4Lift,r4Γ,r4Λ,r3SmallBeta,r3_small_mass H hh,
      if_pos hs,(r3_factors H hh).2.2.2.1,mul_one,Complex.ofReal_mul]
    ring

theorem r4_coefficients {k J D R : ℕ} {x : ℝ} {α β : ℕ → ℝ} {u v : ℕ → ℂ}
    (hf : FactorPair J k x α β) (hu : ∀ n, ‖u n‖ ≤ 1) (hv : ∀ n, ‖v n‖ ≤ 1) :
    (∀ q d : ℕ, ‖r4Γ α u q d‖ ≤ (q.divisors.card:ℝ)^J) ∧
    (∀ d ∈ r4Ds (2^k) D, ∀ r ∈ r4Rs (2^k) R, ‖r4Λ β v d r‖ ≤
      (d.divisors.card:ℝ)^J * (r.divisors.card:ℝ)^J) := by
  constructor
  · intro q d
    rw [r4Γ,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu _)).trans (hf.1 q).1
  · intro d hd r hr
    have hs := (mem_filter.mp hd).2.2
    have ht := (mem_filter.mp hr).2
    obtain ⟨ha,hb⟩ := r3_factor_unique hs ht
    have hc := r3_factor_coprime (2^k) (Nat.mul_pos
      (mem_filter.mp (mem_filter.mp hd).1).2.1.pos (mem_filter.mp (mem_filter.mp hr).1).2.1.pos)
    rw [ha,hb] at hc
    rw [r4Λ,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hv _)).trans
      ((hf.1 (d*r)).2.trans_eq (by rw [hc.card_divisors_mul,Nat.cast_mul,mul_pow]))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4Collect

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def R4Gamma (J Q D H : ℕ) (γ : ℕ → ℕ → ℂ) : Prop :=
  ∀ q ∈ r4Band Q, ∀ d ∈ r4Ds H D, ‖γ q d‖ ≤ (q.divisors.card:ℝ)^J
def R4Lambda (J D R H : ℕ) (ell : ℕ → ℕ → ℂ) : Prop :=
  ∀ d ∈ r4Ds H D, ∀ r ∈ r4Rs H R, ‖ell d r‖ ≤
    (d.divisors.card:ℝ)^J * (r.divisors.card:ℝ)^J

theorem r4_sum_bound {J k : ℕ} {x C : ℝ} {piece : ℕ → ℝ} (hc : 0 ≤ C)
    (h : ∀ Q D R : ℕ, R4Scale (2^k) x Q D R →
      ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D (2^k) γ → R4Lambda J D R (2^k) ell →
      ‖r4Form (2^k) Q D R γ ell piece‖ ≤ C)
    (α β : ℕ → ℝ) (hf : FactorPair J k x α β)
    (u v : ℕ → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) (hv : ∀ a, ‖v a‖ ≤ 1) :
    ‖hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k)) piece α (r3SmallBeta (2^k) β) u v‖ ≤
      ((k:ℝ)+1)^3 * C := by
  rw [r4_split]
  refine (norm_sum_le _ _).trans ?_
  have hh (t : ℕ × ℕ × ℕ) (_ : t ∈ r4Tags k) : ‖r4Sum k t piece α β u v‖ ≤ C := by
    rcases t with ⟨Q,D,R⟩
    by_cases hn : r4Sum k (Q,D,R) piece α β u v = 0
    · rwa [hn,norm_zero]
    have hs := r4_scale_of_ne hf hn
    obtain ⟨h₁,h₂⟩ := r4_coefficients (D := D) (R := R) hf hu hv
    rw [r4_form_eq hf hs]
    exact h Q D R hs _ _ (fun q _ d _ => h₁ q d) h₂
  apply (sum_le_sum hh).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast r4_card_tags k) hc

theorem r4_log_budget (A : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := ((2^k:ℕ):ℝ);
                        ((k:ℝ)+1)^3 * (H / (Real.log H)^(A+4)) ≤ H/(Real.log H)^A/2 := by
  let d := 1+(Real.log 2)⁻¹
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hlog.eventually_ge_atTop 1,hlog.eventually_ge_atTop (2*d^3)] with k h₁ h₂
  let H := ((2^k:ℕ):ℝ)
  let L := Real.log H
  have hl : 1 ≤ L := h₁
  have hl₀ := zero_lt_one.trans_le hl
  have h₂' : 2*d^3 ≤ L := h₂
  have hh : 0 < H := by unfold H; positivity
  have hn : 0 < Real.log 2 := by exact Real.log_pos (by norm_num)
  have he : L = k * Real.log 2 := by simp [L,H,Real.log_pow]
  have hk : (k:ℝ) + 1 ≤ d*L := by
    have hu : (Real.log 2)⁻¹ * L = k := by rw [he]; field_simp
    unfold d
    rw [add_mul,one_mul,hu]
    linarith
  change ((k:ℝ)+1)^3 * (H/L^(A+4)) ≤ H/L^A/2
  calc
    _ ≤ (d*L)^3 * (H/L^(A+4)) := by gcongr
    _ = (2*d^3/L)*(H/L^A/2) := by rw [pow_add,mul_pow]; field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hl₀).mpr h₂')

theorem r4_collect (J A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (x : ℝ) (F : ArithmeticFunction ℝ),
      (∀ Q D R : ℕ, R4Scale (2^k) x Q D R →
        ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D (2^k) γ → R4Lambda J D R (2^k) ell →
        ‖r4Form (2^k) Q D R γ ell (fun h => hbCentered (2^k) h F)‖ ≤
          ((2^k:ℕ):ℝ) / (Real.log ((2^k:ℕ):ℝ))^(A+4)) →
      R4Test J k x F ((((2^k:ℕ):ℝ)/(Real.log ((2^k:ℕ):ℝ))^A)/2) := by
  filter_upwards [r4_log_budget A] with k hk x F hf α β hα u v hu hv
  have := Real.log_natCast_nonneg (2^k)
  exact (r4_sum_bound (by positivity) hf α β hα u v hu hv).trans hk

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module HBHighConductor

-/
section
open Finset
open scoped Classical
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def hbSieveCost (Y K U : ℕ) (L : ℝ) :=
  2 * ((K:ℝ)^2 * Y + (1+(2*Real.pi)^2)*L / U)

theorem hb_fixed_cofactor {Y K U b : ℕ} (hy : 0 < Y) (hk : 0 < K)
    (hu : 0 < U) (hb : 0 < b)
    (S : Finset ℕ) (hS : ∀ d ∈ S, U < d ∧ Y ≤ d*b ∧ d*b ≤ K*Y)
    {L : ℝ} (hl : 0 < L) (I : Finset ℕ) (a : ℕ → ℂ)
    (hi : ∀ n ∈ I, (n : ℝ) ≤ L) :
    (∑ d ∈ S, ablPrimitiveInducedVarianceTerm d b I a) ≤
    (b.totient:ℝ)⁻¹ * (hbSieveCost Y K U L * ∑ n ∈ I, ‖a n‖ ^ 2) := by
  by_cases hn : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    unfold hbSieveCost
    positivity
  let B := K*Y/b
  have hB (d : ℕ) (hd : d ∈ S) : d ≤ B := (Nat.le_div_iff_mul_le hb).mpr (hS d hd).2.2
  have hpos (d : ℕ) (hd : d ∈ S) : 0 < d := hu.trans (hS d hd).1
  obtain ⟨d₀,hd₀⟩ := hn
  have hp := (hpos _ hd₀).trans_le (hB _ hd₀)
  let J := I.filter (fun n => n.Coprime b)
  have hsieve := abl_primitive_character_large_sieve hp S
    (fun d hd => ⟨hpos d hd,hB d hd⟩) hl J a (fun n hn => hi n (mem_filter.mp hn).1)
  let A : ℝ := (1+(2*Real.pi)^2)*L
  let Z : ℝ := (B:ℝ)^2+A
  let P : ℝ := (K:ℝ)^2*Y + A/U
  have hz : 0 < Z := by unfold Z A; positivity
  have p₀ : 0 < P := by unfold P A; positivity
  have hratio (d : ℕ) (hd : d ∈ S) : Z ≤ P*d := by
    have hm : B*b ≤ K*Y := Nat.div_mul_le_self _ _
    have h₁ : B ≤ K*d := Nat.le_of_mul_le_mul_right
      (hm.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left K (hS d hd).2.1)) hb
    have h₂ : B ≤ K*Y := (Nat.le_mul_of_pos_right _ hb).trans hm
    have ha : (B:ℝ)^2 ≤ (K:ℝ)^2*Y*d := by
      have hx : B*B ≤ K*Y*(K*d) := Nat.mul_le_mul h₂ h₁
      have hx' : (B:ℝ)*B ≤ K*(Y:ℝ)*(K*(d:ℝ)) := by exact_mod_cast hx
      nlinarith only [hx']
    have hd' : (U:ℝ) ≤ d := by exact_mod_cast (hS d hd).1.le
    have hu' : (0:ℝ) < U := by exact_mod_cast hu
    have hc : A ≤ A / U * d := by
      conv_lhs => rw [← div_mul_cancel₀ A hu'.ne']
      exact mul_le_mul_of_nonneg_left hd' (by unfold A; positivity)
    unfold Z P
    rw [add_mul]
    exact add_le_add ha hc
  have hbs : (0:ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr hb
  let F (d : ℕ) := ablPrimitiveInducedVarianceTerm d b I a
  have hh : (Z*b.totient) * (∑ d ∈ S, F d) ≤
      P * (2 * Z * ∑ n ∈ J, ‖a n‖^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hsieve p₀.le)
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun d hd => ?_
    have hd₀ := hpos d hd
    let : NeZero d := ⟨hd₀.ne'⟩
    have hd₁ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd₀
    have hm : (d.totient:ℝ)*b.totient ≤ (d*b).totient := by
      exact_mod_cast Nat.totient_super_multiplicative d b
    have hdb : (0:ℝ) < (d*b).totient := (mul_pos hd₁ hbs).trans_le hm
    let X := ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
      ‖∑ n ∈ J, a n * χ (n : ZMod d)‖^2
    have hx : 0 ≤ X := by unfold X; positivity
    simp only [F,ablPrimitiveInducedVarianceTerm,dite_eq_left hd₀]
    change Z * b.totient * (X / ((d*b).totient:ℝ)) ≤ P * (d / (d.totient:ℝ)*X)
    calc
      _ ≤ Z*b.totient * (X / ((d.totient:ℝ)*b.totient)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hx (mul_pos hd₁ hbs) hm) (by positivity)
      _ = Z * (X / d.totient) := by field_simp
      _ ≤ P*d * (X / d.totient) := mul_le_mul_of_nonneg_right (hratio _ hd) (by positivity)
      _ = _ := by ring
  have hmass : (∑ n ∈ J, ‖a n‖^2) ≤ ∑ n ∈ I, ‖a n‖^2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hc : hbSieveCost Y K U L = 2*P := rfl
  rw [hc]
  apply le_of_mul_le_mul_left _ (mul_pos hz hbs)
  refine hh.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hmass (by positivity : (0:ℝ) ≤ 2 * Z)) p₀.le).trans_eq ?_)
  field_simp

def hbCondSet (U X b : ℕ) (S : Finset ℕ) :=
  (Ioc U X).filter (fun d => d*b ∈ S)

theorem hb_conductor_reindex {Y K : ℕ} (hy : 0 < Y) (U : ℕ) (S : Finset ℕ)
    (hS : ∀ j ∈ S, Y ≤ j ∧ j ≤ K*Y) (G : ℕ → ℕ → ℝ) :
    (∑ j ∈ S, ∑ d ∈ j.divisors.filter (U < ·), G d (j / d)) =
      ∑ b ∈ Ioc 0 (K*Y), ∑ d ∈ hbCondSet U (K*Y) b S, G d b := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1 / p.2,p.2⟩) (fun p _ => ⟨p.2*p.1,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j,d⟩ hp
    obtain ⟨hj,hd⟩ := mem_sigma.mp hp
    obtain ⟨hd,hU⟩ := mem_filter.mp hd
    have hd₀ := Nat.pos_of_mem_divisors hd
    have hj₀ := hy.trans_le (hS _ hj).1
    have hv := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hq : 0 < j/d := Nat.pos_of_ne_zero (by
      intro he
      rw [he,mul_zero] at hv
      exact hj₀.ne hv)
    have hh := (hS _ hj).2
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hq,(Nat.div_le_self _ _).trans hh⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hU,(Nat.le_of_dvd hj₀ (Nat.dvd_of_mem_divisors hd)).trans hh⟩,
        hv.symm ▸ hj⟩⟩
  · rintro ⟨b,d⟩ hp
    obtain ⟨hb,hd⟩ := mem_sigma.mp hp
    obtain ⟨hd,hj⟩ := mem_filter.mp hd
    exact mem_sigma.mpr ⟨hj,mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(hy.trans_le (hS _ hj).1).ne'⟩,(mem_Ioc.mp hd).1⟩⟩
  · rintro ⟨j,d⟩ hp
    have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hp).2).1)
    exact congrArg (fun n => (⟨n,d⟩ : Σ _ : ℕ, ℕ)) he
  · rintro ⟨b,d⟩ hp
    have hd := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp (mem_sigma.mp hp).2).1).1
    exact congrArg (fun n => (⟨n,d⟩ : Σ _ : ℕ, ℕ)) (Nat.mul_div_cancel_left b hd)
  · intro p _; rfl

 

 
theorem hb_high_conductor {Y K U : ℕ} (hy : 0 < Y) (hk : 0 < K)
    (hu : 0 < U) (S : Finset ℕ) (hS : ∀ j ∈ S, Y ≤ j ∧ j ≤ K*Y)
    {L : ℝ} (hl : 0 < L) (I : Finset ℕ) (a : ℕ → ℂ)
    (hi : ∀ n ∈ I, (n : ℝ) ≤ L) :
    (∑ j ∈ S, ∑ d ∈ j.divisors.filter (U < ·), ablPrimitiveInducedVarianceTerm d (j/d) I a) ≤
      (1+Real.log ((K*Y:ℕ):ℝ))^2 * (hbSieveCost Y K U L * ∑ n ∈ I, ‖a n‖ ^ 2) := by
  rw [hb_conductor_reindex hy U S hS (fun d b => ablPrimitiveInducedVarianceTerm d b I a)]
  have hz : 0 ≤ hbSieveCost Y K U L * ∑ n ∈ I, ‖a n‖ ^ 2 := by unfold hbSieveCost; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (reciprocal_totient_sum_le (K*Y)) hz)
  rw [sum_mul]
  refine sum_le_sum fun b hb => hb_fixed_cofactor hy hk hu (mem_Ioc.mp hb).1 _ ?_ hl I a hi
  intro d hd
  exact ⟨(mem_Ioc.mp (mem_filter.mp hd).1).1,hS _ (mem_filter.mp hd).2⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module HBVariance

-/
section
open Finset Filter
open scoped Classical
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def hbClassVar (j : ℕ) (I : Finset ℕ) (a : ℕ → ℂ) : ℝ :=
  if h : 0 < j then
    let : NeZero j := ⟨h.ne'⟩
    ablClassVariance (ablUnitClassMass (s := j) I a)
  else 0

def hbSmallTwists (D U : ℕ) (I : Finset ℕ) (a : ℕ → ℂ) (Z : ℝ) : Prop :=
  ∀ (d : ℕ) [NeZero d], d ≤ U → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
    ∀ t : ℕ, 0 < t → t ≤ D → ‖coprimeCharacterMoment χ t I a‖ ≤ Z

theorem hb_low_conductor {D j U : ℕ} (hj : 0 < j) (hjD : j ≤ D)
    (I : Finset ℕ) (a : ℕ → ℂ) {Z : ℝ} (hz : hbSmallTwists D U I a Z) :
    (∑ d ∈ j.divisors.filter (fun d => 1 < d ∧ d ≤ U),
       ablPrimitiveInducedVarianceTerm d (j/d) I a) ≤
      conductorMass U j / (j.totient : ℝ) * Z^2 := by
  unfold conductorMass
  rw [sum_div,sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show j.divisors.filter (fun d => 1 < d ∧ d ≤ U) ⊆ j.divisors.filter (fun d => d ≤ U)
      from fun d hd => mem_filter.mpr ⟨(mem_filter.mp hd).1,(mem_filter.mp hd).2.2⟩)
    (fun d _ _ => by positivity))
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd,hlo,hup⟩ := mem_filter.mp hd
  have hd₀ := Nat.pos_of_mem_divisors hd
  let : NeZero d := ⟨hd₀.ne'⟩
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have ht : 0 < j/d := Nat.pos_of_ne_zero (by
    intro hn
    rw [hn,mul_zero] at he
    exact hj.ne he)
  unfold ablPrimitiveInducedVarianceTerm
  rw [dite_eq_left hd₀,he,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let P := (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
  have hp : P.card ≤ d.totient := by
    refine (card_filter_le _ _).trans ?_
    rw [card_univ,← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  calc
    _ ≤ ∑ _χ ∈ P, Z^2 := by
      refine sum_le_sum fun χ hχ => ?_
      have hcond : χ.conductor = d := (mem_filter.mp hχ).2
      have hne : χ ≠ 1 := by
        intro hc
        have eq := χ.eq_one_iff_conductor_eq_one.mp hc
        omega
      exact pow_le_pow_left₀ (norm_nonneg _) (hz d hup χ hne _ ht
        ((Nat.div_le_self _ _).trans hjD)) 2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (sq_nonneg _)

theorem hb_variance {Y K U : ℕ} (hy : 0 < Y) (hk : 0 < K)
    (hu : 0 < U) (S : Finset ℕ) (hS : ∀ j ∈ S, Y ≤ j ∧ j ≤ K*Y)
    {L : ℝ} (hl : 0 < L) (I : Finset ℕ) (a : ℕ → ℂ)
    (hi : ∀ n ∈ I, (n : ℝ) ≤ L) {Z : ℝ} (hz : hbSmallTwists (K*Y) U I a Z) :
    (∑ j ∈ S, hbClassVar j I a) ≤ (1+Real.log ((K*Y:ℕ):ℝ))^2 *
      (U*Z^2 + hbSieveCost Y K U L * ∑ n ∈ I, ‖a n‖ ^ 2) := by
  let V (j : ℕ) := conductorMass U j / (j.totient:ℝ)
  have hsub : S ⊆ Ioc 0 (K*Y) := fun j hj =>
    mem_Ioc.mpr ⟨hy.trans_le (hS j hj).1,(hS j hj).2⟩
  have hv : (∑ j ∈ S, V j) ≤ (U:ℝ) * (1 + Real.log ((K*Y:ℕ):ℝ))^2 := by
    have hnn (j : ℕ) : 0 ≤ V j := by unfold V conductorMass; positivity
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hnn j)).trans
      ((conductorMass_sum_le _ U).trans (mul_le_mul_of_nonneg_left (reciprocal_totient_sum_le _) (by positivity)))
  have hh := hb_high_conductor hy hk hu S hS hl I a hi
  rw [mul_add]
  refine le_trans ?_ (add_le_add ((mul_le_mul_of_nonneg_right hv (sq_nonneg Z)).trans_eq
    (by ring)) hh)
  rw [sum_mul,←sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hp := hy.trans_le (hS _ hj).1
  let : NeZero j := ⟨hp.ne'⟩
  have hs : j.divisors.filter (fun d => 1 < d) =
      j.divisors.filter (fun d => 1 < d ∧ d ≤ U) ∪ j.divisors.filter (U < ·) := by
    ext d
    simp only [mem_filter,mem_union]
    by_cases h : d ∈ j.divisors <;> simp only [h, true_and, false_and, or_self, iff_self] <;> omega
  have hd : Disjoint (j.divisors.filter (fun d => 1 < d ∧ d ≤ U)) (j.divisors.filter (U < ·)) :=
    disjoint_left.mpr fun d h₁ h₂ => not_lt.mpr (mem_filter.mp h₁).2.2 (mem_filter.mp h₂).2
  unfold hbClassVar
  rw [dite_eq_left hp,abl_classVariance_eq_sum_induced,hs,sum_union hd]
  exact add_le_add (hb_low_conductor hp (hS _ hj).2 I a hz) le_rfl

def hbMasked (r : ℕ) (a : ℕ → ℂ) (n : ℕ) := if n.Coprime r then a n else 0

theorem hb_mask_twist {d : ℕ} (χ : DirichletCharacter ℂ d)
    (I : Finset ℕ) (a : ℕ → ℂ) (r b : ℕ) :
    coprimeCharacterMoment χ b I (hbMasked r a) = coprimeCharacterMoment χ (b*r) I a := by
  simp only [coprimeCharacterMoment,hbMasked,sum_filter,Nat.coprime_mul_iff_right]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> simp_all

 

 
theorem grh_hb_rough_variance (hg : Goldbach.GRH) {η : ℝ} (hη : 0 < η)
    (u G J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop, ∀ (Y K U r : ℕ),
    0 < Y → 0 < K → 0 < U → (U:ℝ) ≤ Real.log H ^ u → 0 < r → ((K*Y*r:ℕ):ℝ) ≤ H^G →
    ∀ (S : Finset ℕ), (∀ j ∈ S, Y ≤ j ∧ j ≤ K*Y) →
    ∀ A X B F : ℕ, 0 < X → H^η ≤ (B:ℝ) → (F:ℝ) ≤ H^G →
    ∀ (T : Finset ℕ) (f g : ℕ → ℂ), (∀ n ∈ T, 0 < n) →
      (g = ablRoughMobiusCoefficient H ∨ g = ablRoughPlainCoefficient H ∨ g = ablRoughLogCoefficient H) →
      let a := hbMasked r (ablBoxWeight T (Ioc B F) f g)
      let Z := (C * (F:ℝ) / Real.log H ^ J) * ∑ t ∈ T, ‖f t‖
      (∑ j ∈ S, hbClassVar j (Ioc A X) a) ≤ (1+Real.log ((K*Y:ℕ):ℝ))^2 *
        (U*Z^2 + hbSieveCost Y K U X * ∑ n ∈ Ioc A X, ‖a n‖ ^ 2) := by
  obtain ⟨C,hC,h⟩ := grh_abl_groupedRoughMasked_interval_uniform hg hη u G J
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with H h Y K U r hy hk hu hul hr hmul S hs A X B F hx hb hf T f g ht hg'
  dsimp only
  refine hb_variance hy hk hu S hs (by exact_mod_cast hx : (0:ℝ) < X) _ _
    (fun n hn => by exact_mod_cast (mem_Ioc.mp hn).2) ?_
  intro d _ hd χ hχ t hp ht'
  rw [hb_mask_twist]
  exact h d χ hχ ((show (d:ℝ) ≤ U by exact_mod_cast hd).trans hul)
    (t*r) A X B F (Nat.mul_pos hp hr)
    ((show ((t*r:ℕ):ℝ) ≤ ((K*Y*r:ℕ):ℝ) by exact_mod_cast Nat.mul_le_mul_right r ht').trans hmul)
    hb hf T f g ht hg'

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module HBWeighted

-/
section
open Finset Filter MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def hbTauBudget (X Y K B : ℕ) : ℝ :=
  ((X / Y : ℕ) + 1 : ℝ) * ((K*Y:ℕ):ℝ) *
    (1+Real.log ((K*Y:ℕ):ℝ))^(2^(B*2)-1 : ℕ)

theorem hb_tau_variance {X Y K : ℕ} (hy : 0 < Y) (hk : 0 < K)
    (S : Finset ℕ) (hS : ∀ j ∈ S, Y ≤ j ∧ j ≤ K*Y)
    (I : Finset ℕ) (a : ℕ → ℂ) (hi : I ⊆ Ioc 0 X) (B : ℕ) :
    (∑ j ∈ S, (j.divisors.card : ℝ)^B * hbClassVar j I a)^2 ≤
      (∑ j ∈ S, hbClassVar j I a) * (∑ n ∈ I, ‖a n‖^2) * hbTauBudget X Y K B := by
  let w (j : ℕ) := (j.divisors.card : ℝ)^B
  have hsub : S ⊆ Ioc 0 (K*Y) := fun j hj =>
    mem_Ioc.mpr ⟨hy.trans_le (hS j hj).1,(hS j hj).2⟩
  have hsum : (∑ j ∈ S, w j ^ 2) ≤ ((K*Y:ℕ):ℝ) *
      (1+Real.log ((K*Y:ℕ):ℝ))^(2^(B*2)-1 : ℕ) := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
    have hp : (1:ℝ) ≤ ((K*Y:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hk hy
    simpa only [w, ← pow_mul,fouvryTau_two,Nat.floor_natCast] using
      sum_fouvryTau_pow_le_real (k:=2) (by decide) (B*2) hp
  have hv := abl_sq_weighted_modulusVariance_le S I a w (fun j hj => hy.trans_le (hS _ hj).1) hi
  refine hv.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (sum_nonneg fun j _ => ablModulusVariance_nonneg j I a) (by positivity)))
  unfold hbTauBudget
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ ((X / Y : ℕ)+1:ℝ)))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_comm]
  have h : X / j ≤ X / Y := Nat.div_le_div_left (hS j hj).1 hy
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right h 1) (sq_nonneg _)

theorem grh_hb_weighted_variance (hg : Goldbach.GRH) {η : ℝ} (hη : 0 < η)
    (u G J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop, ∀ (Y K U r : ℕ),
    0 < Y → 0 < K → 0 < U → (U:ℝ) ≤ Real.log H ^ u → 0 < r → ((K*Y*r:ℕ):ℝ) ≤ H^G →
    ∀ (S : Finset ℕ), (∀ j ∈ S, Y ≤ j ∧ j ≤ K*Y) →
    ∀ A X B F : ℕ, 0 < X → H^η ≤ (B:ℝ) → (F:ℝ) ≤ H^G →
    ∀ (T : Finset ℕ) (f g : ℕ → ℂ), (∀ n ∈ T, 0 < n) →
      (g = ablRoughMobiusCoefficient H ∨ g = ablRoughPlainCoefficient H ∨ g = ablRoughLogCoefficient H) →
      ∀ (D : ℕ),
      let a := hbMasked r (ablBoxWeight T (Ioc B F) f g)
      let Z := (C * (F:ℝ) / Real.log H ^ J) * ∑ t ∈ T, ‖f t‖
      let P := ∑ n ∈ Ioc A X, ‖a n‖ ^ 2
      (∑ j ∈ S, (j.divisors.card : ℝ)^D * hbClassVar j (Ioc A X) a)^2 ≤
        (1+Real.log ((K*Y:ℕ):ℝ))^2 * (U*Z^2 + hbSieveCost Y K U X * P) *
        P * hbTauBudget X Y K D := by
  obtain ⟨C,hC,h⟩ := grh_hb_rough_variance hg hη u G J
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with H h Y K U r hy hk hu hul hr hmul S hs A X B F hx hb hf T f g ht hg' D
  have h₁ := h Y K U r hy hk hu hul hr hmul S hs A X B F hx hb hf T f g ht hg'
  have hi : Ioc A X ⊆ Ioc 0 X := fun n hn =>
    mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩
  have hh : 0 ≤ hbTauBudget X Y K D := by
    have hlog := Real.log_nonneg (show (1:ℝ) ≤ ((K*Y:ℕ):ℝ) by exact_mod_cast Nat.mul_pos hk hy)
    unfold hbTauBudget
    positivity
  dsimp only
  exact (hb_tau_variance hy hk S hs _ _ hi D).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity)) hh)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4ShortMass

-/
section
open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem R4Kind.bound {H n : ℕ} (hL : 1 ≤ Real.log H) (hn : n ∈ Ioc 0 H)
    {f : ℕ → ℝ} (hf : R4Kind f) : |f n| ≤ Real.log H := by
  rcases hf with rfl|rfl|rfl
  · simpa [r3U] using hL
  · refine le_trans ?_ hL
    change |((μ n : ℤ):ℝ)| ≤ 1
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  · obtain ⟨hn,hu⟩ := mem_Ioc.mp hn
    rw [r3Log, abs_of_nonneg (Real.log_natCast_nonneg n)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hu)

private def r4Abs (A : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => |A n|,by simp⟩

theorem r4_sum_abs_mul (X : ℕ) (A B : ArithmeticFunction ℝ) :
    (∑ n ∈ Ioc 0 X, |(A*B) n|) ≤
      (∑ n ∈ Ioc 0 X, |A n|) * (∑ n ∈ Ioc 0 X, |B n|) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 X, (r4Abs A * r4Abs B) n := by
      refine sum_le_sum fun n _ => ?_
      rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
      exact (abs_sum_le_sum_abs _ _).trans_eq
        (sum_congr rfl (fun _ _ => abs_mul _ _))
    _ ≤ _ := by
      rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, sum_mul]
      refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg
        (Ioc_subset_Ioc_right (Nat.div_le_self _ _)) (fun _ _ _ => abs_nonneg _)

theorem r4_sum_abs_prod {ι : Type*} (X : ℕ) (s : Finset ι) (A : ι → ArithmeticFunction ℝ) :
    (∑ n ∈ Ioc 0 X, |(∏ i ∈ s, A i) n|) ≤ ∏ i ∈ s, ∑ n ∈ Ioc 0 X, |A i n| := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    have he (n : ℕ) : |(1 : ArithmeticFunction ℝ) n| = if 1 = n then 1 else 0 := by
      by_cases h : n = 1 <;> simp [h,Ne.symm]
    simp only [he,sum_ite_eq]
    split <;> norm_num
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (r4_sum_abs_mul _ _ _).trans
      (mul_le_mul_of_nonneg_left ih (sum_nonneg fun _ _ => abs_nonneg _))

theorem r4_rough_l1 {H : ℕ} (hH : 1 < H) (hL : 1 ≤ Real.log H)
    (W i X : ℕ) {f : ℕ → ℝ} (hf : R4Kind f) :
    (∑ n ∈ Ioc 0 X, |r3Rough H W i f n|) ≤
      (1+r3Rho H W)*r3Base H W i*Real.log H := by
  let U := (1+r3Rho H W)*r3Base H W i
  have hU : 0 ≤ U := mul_nonneg (add_nonneg zero_le_one (r3_rho_nonneg _ _))
    (zero_le_one.trans (r3_base_ge _ _ _))
  have hL₀ := zero_le_one.trans hL
  let V := (Ioc 0 X).filter (fun n => n ∈ r3Fiber H W i)
  have hv : V ⊆ Ioc 0 ⌊U⌋₊ := by
    intro n hn
    obtain ⟨hn,hne⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hne
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, Nat.le_floor (by
      unfold U; rw [← h₂]; exact (r3_grid_point hH W _ h₁).2.2.2)⟩
  have hV : (V.card:ℝ) ≤ U := by
    have hh := card_le_card hv
    rw [Nat.card_Ioc,Nat.sub_zero] at hh
    exact le_trans (by exact_mod_cast hh) (Nat.floor_le hU)
  rw [← sum_subset (show V ⊆ Ioc 0 X from filter_subset _ _)]
  · calc
      _ ≤ ∑ _ ∈ V, Real.log H := by
        refine sum_le_sum fun n hn => ?_
        have hmem := (mem_filter.mp hn).2
        have hnH := (mem_filter.mp hmem).1
        rw [r3Rough_eval,ite_eq_left hmem,roughMask_apply]
        split
        · simpa using hf.bound hL hnH
        · simpa using hL₀
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hV hL₀
  · intro n hn hn'
    have hne : n ∉ r3Fiber H W i := fun h => hn' (mem_filter.mpr ⟨hn,h⟩)
    simp [r3Rough_eval,hne]

variable {ι : Type*} [DecidableEq ι]
variable {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}

omit [DecidableEq ι] in
theorem r4_short_l1 (hH : 1 < H) (hL : 1 ≤ Real.log H) (X : ℕ)
    (p : ι → ℕ × ℕ) (u : Finset ι) {f : ι → ℕ → ℝ} (hf : ∀ i ∈ u, R4Kind (f i)) :
    (∑ n ∈ Ioc 0 X, |r3ShortSide H (P+2) p u f n|) ≤
      (1+r3Rho H (P+2))^u.card * r3N₀ u (r3TBase H (P+2) p) * (Real.log H)^u.card := by
  let A (i : ι) := r3Rough H (P+2) (p i).2 (f i)
  refine (r4_sum_abs_prod X u A).trans ?_
  refine (prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
    (fun i hi => r4_rough_l1 hH hL _ _ _ (hf i hi))).trans_eq ?_
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const]
  rfl

theorem R3Grouping.outer_support (hg : R3Grouping H P s p t j) (hH : 1 < H)
    (f : ι → ℕ → ℝ) (n : ℕ) (hn : r3ShortSide H (P+2) p (t.erase j) f n ≠ 0) :
    n ∈ Ioc 0 (2*r3N H P p t) := by
  have hu := card_le_card ((erase_subset j t).trans hg.sub)
  have hc := hg.card
  have hr := hg.ratio (t.erase j).card (by omega)
  have hp := r3_base_ge H (P+2) (p j).2
  have ha := r3_band_prod (x := r3TBase H (P+2) p)
    (A := fun i => r3Rough H (P+2) (p i).2 (f i)) (t.erase j)
    (fun i _ => r3_rough_band hH _ _ _)
  have hm : r3N₀ (t.erase j) (r3TBase H (P+2) p) ≤ r3N₀ t (r3TBase H (P+2) p) := by
    unfold r3N₀
    exact (le_mul_of_one_le_right (zero_le_one.trans ha.1) hp).trans_eq
      (prod_erase_mul _ _ hg.member)
  have h₁ := (ha.2 n hn).1
  have h₂ := (ha.2 n hn).2
  have h₃ : (n:ℝ) ≤ 2*(r3N H P p t:ℝ) := by
    refine (h₂.trans (mul_le_mul hr hm (zero_le_one.trans ha.1) (by norm_num))).trans ?_
    unfold r3N
    linarith [hg.box.short.upper]
  exact mem_Ioc.mpr ⟨by exact_mod_cast zero_lt_one.trans_le (ha.1.trans h₁),
    by exact_mod_cast h₃⟩

theorem R3Grouping.outer_mass (hg : R3Grouping H P s p t j) (hH : 1 < H)
    (hL : 1 ≤ Real.log H) (X : ℕ)
    {f : ι → ℕ → ℝ} (hf : ∀ i ∈ t, R4Kind (f i)) :
    (r3Right H (P+2) (p j).2:ℝ) *
      (∑ n ∈ Ioc 0 X, |r3ShortSide H (P+2) p (t.erase j) f n|) ≤
        4*(r3N H P p t:ℝ)*(Real.log H)^4 := by
  let T := r3TBase H (P+2) p
  let D := r3N₀ (t.erase j) T
  have hD : 0 ≤ D := zero_le_one.trans (one_le_prod₀ fun i _ => r3_base_ge H (P+2) (p i).2)
  have hT := zero_lt_one.trans_le (show 1 ≤ T j from r3_base_ge _ _ _)
  have hL₀ := zero_le_one.trans hL
  have hu := card_le_card ((erase_subset j t).trans hg.sub)
  have hc := hg.card
  have hr := hg.ratio (t.erase j).card (by omega)
  have hY : (r3Right H (P+2) (p j).2:ℝ) ≤ 2*T j :=
    le_trans (by exact_mod_cast hg.ymax)
      (mul_le_mul_of_nonneg_left (r3_left_lt hT).le (by norm_num))
  have hm := r4_short_l1 (P := P) hH hL X p (t.erase j)
    (fun i hi => hf i (mem_of_mem_erase hi))
  have hm' : (∑ n ∈ Ioc 0 X, |r3ShortSide H (P+2) p (t.erase j) f n|) ≤
      3/2 * D * (Real.log H)^4 :=
    hm.trans (mul_le_mul (mul_le_mul_of_nonneg_right hr hD) (pow_le_pow_right₀ hL (by omega))
      (by positivity) (by positivity))
  have he : D*T j = r3N₀ t T := prod_erase_mul _ _ hg.member
  refine (mul_le_mul hY hm' (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = 3*(D*T j)*(Real.log H)^4 := by ring
    _ ≤ _ := by
      rw [he]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold r3N
      exact (mul_le_mul_of_nonneg_left hg.box.short.upper (by norm_num : (0:ℝ) ≤ 3)).trans_eq
        (by ring)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4ShortBox

-/
section
open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r4_convolution_box {A B : ArithmeticFunction ℝ} {I J : Finset ℕ}
    (hi : ∀ x ∈ I, 0 < x) (hj : ∀ y ∈ J, 0 < y)
    (ha : ∀ x, A x ≠ 0 → x ∈ I) (hb : ∀ y, B y ≠ 0 → y ∈ J)
    {g : ℕ → ℂ} (hg : ∀ y ∈ J, (B y:ℂ) = g y) :
    (fun n => ((A*B) n : ℂ)) = ablBoxWeight I J (fun x => (A x:ℂ)) g := by
  funext n
  let V := (I ×ˢ J).filter (fun p => p.1*p.2 = n)
  have hs : V ⊆ n.divisorsAntidiagonal := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨he,by
      rw [← he]
      exact (Nat.mul_pos (hi p.1 hp₁) (hj p.2 hp₂)).ne'⟩
  have ht : (A*B) n = ∑ p ∈ V, A p.1 * B p.2 := by
    rw [ArithmeticFunction.mul_apply]
    symm
    refine sum_subset hs fun p hp hv => ?_
    by_contra h
    exact hv (mem_filter.mpr ⟨mem_product.mpr
      ⟨ha _ (left_ne_zero_of_mul h), hb _ (right_ne_zero_of_mul h)⟩,
      (Nat.mem_divisorsAntidiagonal.mp hp).1⟩)
  rw [ht,Complex.ofReal_sum,ablBoxWeight,← sum_product', ← sum_filter]
  refine sum_congr rfl fun p hp => ?_
  rw [Complex.ofReal_mul, hg _ (mem_product.mp (mem_filter.mp hp).1).2]

def r4RoughCoefficient (H : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℂ :=
  ((roughMask (r3Primes H : Set ℕ) n * f n : ℝ):ℂ)

theorem R4Kind.rough {f : ℕ → ℝ} (hf : R4Kind f) (H : ℕ) :
    r4RoughCoefficient H f = ablRoughMobiusCoefficient H ∨
      r4RoughCoefficient H f = ablRoughPlainCoefficient H ∨
      r4RoughCoefficient H f = ablRoughLogCoefficient H := by
  rcases hf with rfl|rfl|rfl
  · right; left
    funext n
    simp [r4RoughCoefficient,r3U,r3Primes,ablRoughPlainCoefficient]
  · left
    funext n
    simp [r4RoughCoefficient,r3Mu,r3Primes,ablRoughMobiusCoefficient]
  · right; right
    funext n
    simp [r4RoughCoefficient,r3Log,r3Primes,ablRoughLogCoefficient,
      ablRoughPlainCoefficient,mul_comm]

variable {ι : Type*} [DecidableEq ι]
variable {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}

theorem R3Grouping.short_exact (hg : R3Grouping H P s p t j) (hH : 1 < H)
    (f : ι → ℕ → ℝ) :
    (fun n => (r3ShortSide H (P+2) p t f n : ℂ)) =
    ablBoxWeight (Ioc 0 (2*r3N H P p t))
      (Ioc (r3Left (r3TBase H (P+2) p j)) (r3Right H (P+2) (p j).2))
      (fun x => (r3ShortSide H (P+2) p (t.erase j) f x : ℂ))
      (r4RoughCoefficient H (f j)) := by
  let A := r3ShortSide H (P+2) p (t.erase j) f
  let B := r3Rough H (P+2) (p j).2 (f j)
  have he : r3ShortSide H (P+2) p t f = A*B := (prod_erase_mul _ _ hg.member).symm
  rw [he,← hg.fiber]
  refine r4_convolution_box (fun _ h => (mem_Ioc.mp h).1)
    (fun _ h => (mem_Ioc.mp (mem_filter.mp h).1).1) (hg.outer_support hH f) ?_ ?_
  · intro y hy
    change y ∈ r3Fiber H (P+2) (p j).2
    by_contra h
    simp [B,r3Rough_eval,h] at hy
  · intro y hy
    change y ∈ r3Fiber H (P+2) (p j).2 at hy
    simp only [B,r3Rough_eval,ite_eq_left hy,r4RoughCoefficient]

theorem R3Grouping.short_box (hg : R3Grouping H P s p t j) (hH : 1 < H)
    (hL : 1 ≤ Real.log H) {f : ι → ℕ → ℝ} (hf : ∀ i ∈ t, R4Kind (f i)) :
    ∃ (I : Finset ℕ) (B Y : ℕ) (F g : ℕ → ℂ),
      (fun n => (r3ShortSide H (P+2) p t f n:ℂ)) = ablBoxWeight I (Ioc B Y) F g ∧
      (∀ x ∈ I, 0 < x) ∧ (H:ℝ)^(1/8:ℝ) ≤ B ∧ Y ≤ 2*B ∧ Y ≤ H ∧
      (g = ablRoughMobiusCoefficient H ∨ g = ablRoughPlainCoefficient H ∨
        g = ablRoughLogCoefficient H) ∧
      (Y:ℝ)*(∑ x ∈ I, ‖F x‖) ≤ 4*(r3N H P p t:ℝ)*(Real.log H)^4 := by
  refine ⟨_,_,_,_,_,hg.short_exact hH f,fun _ hx => (mem_Ioc.mp hx).1,hg.bmin,hg.ymax,
    hg.ycap,(hf j hg.member).rough H,?_⟩
  simp only [Complex.norm_real,Real.norm_eq_abs]
  exact hg.outer_mass hH hL _ hf

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4ShortSW

-/
section
open Finset Filter
open scoped Classical

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def R4ShortAt (H N u G J : ℕ) (a : ℕ → ℂ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    (q:ℝ) ≤ (Real.log H)^u → ∀ b A X : ℕ, 0 < b → (b:ℝ) ≤ (H:ℝ)^G →
    ‖coprimeCharacterMoment χ b (Ioc A X) a‖ ≤ (N:ℝ)/(Real.log H)^J

universe v

theorem r4_short_sw (hgrh : DirichletGRH) (u G J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (ι : Type v) [DecidableEq ι] (P : ℕ)
      (s t : Finset ι) (p : ι → ℕ × ℕ) (j : ι), R3Grouping H P s p t j →
      ∀ f : ι → ℕ → ℝ, (∀ i ∈ t, R4Kind (f i)) →
      R4ShortAt H (r3N H P p t) u G J (fun n => (r3ShortSide H (P+2) p t f n:ℂ)) := by
  obtain ⟨C,hC,h⟩ := grh_abl_groupedRoughMasked_interval_uniform hgrh
    (η := 1/8) (by norm_num) u (G+1) (J+5)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually h, hlog.eventually_ge_atTop (4*C),
    hlog.eventually_ge_atTop 1, eventually_gt_atTop 1] with H h hc hl hH
  intro ι _ P s t p j hg f hf q _ χ hχ hq b A X hb hb'
  change 4*C ≤ Real.log H at hc
  change 1 ≤ Real.log H at hl
  have hL := zero_lt_one.trans_le hl
  have hH' : 1 ≤ (H:ℝ) := by exact_mod_cast hH.le
  obtain ⟨I,B,Y,F,g,he,hi,hB,_,hY,hg',hm⟩ := hg.short_box hH hl hf
  have hb'' := hb'.trans (pow_le_pow_right₀ hH' (Nat.le_succ G))
  have hY' : (Y:ℝ) ≤ (H:ℝ)^(G+1) := le_trans
    (by exact_mod_cast hY) (le_self_pow₀ hH' (by omega))
  rw [he]
  refine (h q χ hχ hq b A X B Y hb hb'' hB hY' I F g hi hg').trans ?_
  rw [div_mul_eq_mul_div,mul_assoc]
  let N := r3N H P p t
  calc
    _ ≤ C * (4*(N:ℝ)*(Real.log H)^4)/(Real.log H)^(J+5) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hC.le) (by positivity)
    _ = (4*C)*(N:ℝ)*(Real.log H)^4 / (Real.log H)^(J+5) := by ring
    _ ≤ Real.log H * N * (Real.log H)^4 / (Real.log H)^(J+5) := by gcongr
    _ = (N:ℝ)/(Real.log H)^J := by
      rw [pow_add]
      field_simp

theorem R4ShortAt.masked {H N u G J : ℕ} {a : ℕ → ℂ} (ha : R4ShortAt H N u G J a)
    {D U r : ℕ} (hu : (U:ℝ) ≤ (Real.log H)^u) (hr : 0 < r)
    (hm : ((D*r:ℕ):ℝ) ≤ (H:ℝ)^G) (A X : ℕ) :
    hbSmallTwists D U (Ioc A X) (hbMasked r a) ((N:ℝ)/(Real.log H)^J) := by
  intro q _ hq χ hχ b hb hd
  rw [hb_mask_twist]
  exact ha q χ hχ ((show (q:ℝ) ≤ U by exact_mod_cast hq).trans hu)
    (b*r) A X (Nat.mul_pos hb hr)
    ((show ((b*r:ℕ):ℝ) ≤ ((D*r:ℕ):ℝ) by exact_mod_cast Nat.mul_le_mul_right r hd).trans hm)

theorem R4ShortAt.variance {H N u G J : ℕ} {a : ℕ → ℂ} (ha : R4ShortAt H N u G J a)
    {Y K U r : ℕ} (hy : 0 < Y) (hk : 0 < K) (hu : 0 < U)
    (hul : (U:ℝ) ≤ (Real.log H)^u) (hr : 0 < r) (hm : ((K*Y*r:ℕ):ℝ) ≤ (H:ℝ)^G)
    (S : Finset ℕ) (hs : ∀ b ∈ S, Y ≤ b ∧ b ≤ K*Y) (A X : ℕ) (hx : 0 < X) :
    let c := hbMasked r a
    (∑ b ∈ S, hbClassVar b (Ioc A X) c) ≤ (1+Real.log ((K*Y:ℕ):ℝ))^2 *
      (U*((N:ℝ)/(Real.log H)^J)^2 + hbSieveCost Y K U X * ∑ n ∈ Ioc A X, ‖c n‖^2) :=
  hb_variance hy hk hu S hs (by exact_mod_cast hx : (0:ℝ) < X) _ _
    (fun n hn => by exact_mod_cast (mem_Ioc.mp hn).2) (ha.masked hul hr hm A X)

theorem R4ShortAt.weighted_variance {H N u G J : ℕ} {a : ℕ → ℂ} (ha : R4ShortAt H N u G J a)
    {Y K U r : ℕ} (hy : 0 < Y) (hk : 0 < K) (hu : 0 < U)
    (hul : (U:ℝ) ≤ (Real.log H)^u) (hr : 0 < r) (hm : ((K*Y*r:ℕ):ℝ) ≤ (H:ℝ)^G)
    (S : Finset ℕ) (hs : ∀ b ∈ S, Y ≤ b ∧ b ≤ K*Y) (A X : ℕ) (hx : 0 < X) (D : ℕ) :
    let c := hbMasked r a
    let E := ∑ n ∈ Ioc A X, ‖c n‖^2
    (∑ b ∈ S, (b.divisors.card:ℝ)^D*hbClassVar b (Ioc A X) c)^2 ≤
      (1+Real.log ((K*Y:ℕ):ℝ))^2 *
        (U*((N:ℝ)/(Real.log H)^J)^2 + hbSieveCost Y K U X * E) *
        E * hbTauBudget X Y K D := by
  have hi : Ioc A X ⊆ Ioc 0 X := fun n hn =>
    mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩
  have hh : 0 ≤ hbTauBudget X Y K D := by
    have hl := Real.log_nonneg (show (1:ℝ) ≤ ((K*Y:ℕ):ℝ) by exact_mod_cast Nat.mul_pos hk hy)
    unfold hbTauBudget
    positivity
  exact (hb_tau_variance hy hk S hs _ _ hi D).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (ha.variance hy hk hu hul hr hm S hs A X hx) (by positivity)) hh)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4ShortWeights

-/
section
open Filter Finset ArithmeticFunction

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r4_two_mem : ∀ᶠ H : ℕ in atTop, 2 ∈ r3Primes H := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (abl_eventually_logPower_le_roughCutoff 0 (C := 2) (by norm_num))] with H h
  exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (by simpa using h),Nat.prime_two⟩

theorem r4_rough_weight {H : ℕ} (hL : 1 ≤ Real.log H)
    (W i : ℕ) {f : ℕ → ℝ} (hf : R4Kind f) (n : ℕ) :
    |r3Rough H W i f n| ≤ Real.log H := by
  rw [r3Rough_eval]
  split
  · rename_i h
    have h' := hf.bound hL (mem_filter.mp h).1
    rw [roughMask_apply]
    split
    · simpa using h'
    · simpa using zero_le_one.trans hL
  · simpa using zero_le_one.trans hL

theorem r4_smooth_weight {H : ℕ} (hL : 1 ≤ Real.log H)
    (W i : ℕ) {f : ℕ → ℝ} (hf : R4Kind f) (n : ℕ) :
    |r3Smooth H W i f n| ≤ Real.log H := by
  rw [r3Smooth_eval]
  split
  · rename_i h
    have h' := hf.bound hL (mem_filter.mp h.1).1
    rw [smoothMask_apply]
    split
    · simpa using h'
    · simpa using zero_le_one.trans hL
  · simpa using zero_le_one.trans hL

def R4Envelope (H d : ℕ) (A : ArithmeticFunction ℝ) :=
  ∀ n : ℕ, |A n| ≤ (Real.log H*(n.divisors.card:ℝ))^d

theorem r4_envelope_one (H : ℕ) : R4Envelope H 0 1 := by
  intro n
  rw [pow_zero, ArithmeticFunction.one_apply]
  split <;> norm_num

theorem R4Envelope.step {H d : ℕ} {A B : ArithmeticFunction ℝ}
    (hb : R4Envelope H d B) (ha : ∀ n : ℕ, |A n| ≤ Real.log H) :
    R4Envelope H (d+1) (A*B) := by
  intro n
  have hL := Real.log_natCast_nonneg H
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => A a * B b)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ht (a : ℕ) (h : a ∈ n.divisors) :
      |A a * B (n/a)| ≤ Real.log H * (Real.log H*(n.divisors.card:ℝ))^d := by
    obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp h
    have hx := card_le_card (Nat.divisors_subset_of_dvd hn (Nat.div_dvd_of_dvd hd))
    rw [abs_mul]
    exact mul_le_mul (ha _) ((hb _).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hx) hL) _)) (abs_nonneg _) hL
  refine (sum_le_sum ht).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,pow_succ]
  ring

theorem R4Envelope.mono {H d e : ℕ} {A : ArithmeticFunction ℝ} (ha : R4Envelope H d A)
    (hL : 1 ≤ Real.log H) (h : d ≤ e) : R4Envelope H e A := by
  intro n
  by_cases hn : n = 0
  · have := Real.log_natCast_nonneg H
    rw [hn,ArithmeticFunction.map_zero,abs_zero]
    positivity
  have hc : 1 ≤ n.divisors.card := card_pos.mpr ⟨n,Nat.mem_divisors_self n hn⟩
  exact (ha n).trans (pow_le_pow_right₀
    (one_le_mul_of_one_le_of_one_le hL (by exact_mod_cast hc)) h)

theorem r4_prod_envelope {ι : Type*} {H d : ℕ} {A : ι → ArithmeticFunction ℝ}
    {B : ArithmeticFunction ℝ} (s : Finset ι) (hb : R4Envelope H d B)
    (ha : ∀ i ∈ s, ∀ n : ℕ, |A i n| ≤ Real.log H) :
    R4Envelope H (d+s.card) ((∏ i ∈ s,A i)*B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert i s hi ih =>
    rw [prod_insert hi,mul_assoc,card_insert_of_notMem hi,← Nat.add_assoc]
    exact (ih (fun k hk => ha k (mem_insert_of_mem hk))).step (ha i (mem_insert_self _ _))

variable {ι : Type*} {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}

theorem r4_short_envelope (hL : 1 ≤ Real.log H) (W : ℕ) (p : ι → ℕ × ℕ) (t : Finset ι)
    {g : ι → ℕ → ℝ} (hg : ∀ i ∈ t, R4Kind (g i)) :
    R4Envelope H t.card (r3ShortSide H W p t g) := by
  simpa [r3ShortSide] using r4_prod_envelope (A := fun i => r3Rough H W (p i).2 (g i))
    t (r4_envelope_one H) (fun i hi => r4_rough_weight hL W _ (hg i hi))

theorem r4_short_rough (H W : ℕ) (p : ι → ℕ × ℕ) (t : Finset ι) (g : ι → ℕ → ℝ)
    {n : ℕ} (hn : r3ShortSide H W p t g n ≠ 0) {q : ℕ} (hq : q ∈ r3Primes H) :
    ¬ q ∣ n := by
  classical
  have hp := (Nat.mem_primesLE.mp hq).2
  unfold r3ShortSide at hn
  induction t using Finset.induction_on generalizing n with
  | empty =>
    rw [prod_empty] at hn
    have he : n = 1 := by by_contra h; simp [h] at hn
    rw [he]
    exact hp.not_dvd_one
  | @insert i t hi ih =>
    rw [prod_insert hi] at hn
    obtain ⟨a,b,rfl,ha,hb⟩ := r3_mul_ne hn
    intro hd
    rcases hp.dvd_mul.mp hd with ha'|hb'
    · rw [r3Rough_eval] at ha
      split at ha
      · have hm := left_ne_zero_of_mul ha
        rw [roughMask_apply] at hm
        split at hm
        · rename_i h
          exact h.2 q hp ha' hq
        · contradiction
      · contradiction
    · exact ih hb hb'

theorem r4_short_odd (h₂ : 2 ∈ r3Primes H) (W : ℕ) (p : ι → ℕ × ℕ) (t : Finset ι)
    (g : ι → ℕ → ℝ) {n : ℕ} (hn : r3ShortSide H W p t g n ≠ 0) : Odd n :=
  Nat.not_even_iff_odd.mp (fun h => r4_short_rough H W p t g hn h₂ (even_iff_two_dvd.mp h))

variable [DecidableEq ι]

theorem R3Grouping.short_weight (hg : R3Grouping H P s p t j) (hL : 1 ≤ Real.log H)
    {g : ι → ℕ → ℝ} (h : ∀ i ∈ t, R4Kind (g i)) :
    R4Envelope H 4 (r3ShortSide H (P+2) p t g) :=
  (r4_short_envelope hL _ _ _ h).mono hL ((card_le_card hg.sub).trans hg.card)

theorem R3Grouping.long_weight (hg : R3Grouping H P s p t j) (hL : 1 ≤ Real.log H)
    {f g : ι → ℕ → ℝ} (hf : ∀ i ∈ s, R4Kind (f i)) (h : ∀ i ∈ s, R4Kind (g i)) :
    R4Envelope H 7 (r3LongSide H (P+2) p s t f g) := by
  have he := r4_short_envelope hL (P+2) p (s \ t) (fun i hi => h i (mem_sdiff.mp hi).1)
  have ht := r4_prod_envelope (A := fun i => r3Smooth H (P+2) (p i).1 (f i)) s he
    (fun i hi => r4_smooth_weight hL _ _ (hf i hi))
  have hc := hg.card
  have hc' := card_sdiff_add_card_eq_card hg.sub
  have ht' : 0 < t.card := card_pos.mpr ⟨j,hg.member⟩
  exact ht.mono hL (by omega)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4ShortRect

-/
section
open Filter Finset ArithmeticFunction

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r4Rect (H M N : ℕ) (B A : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑ m ∈ (Ioc M (2*M)).filter Odd, ∑ n ∈ Ioc N (2*N), B m * A n * hbKernel H h (m*n)

theorem r4_rect_eq {H M N : ℕ} (hM : 2*M ≤ H) (hN : 2*N ≤ H)
    {B A : ArithmeticFunction ℝ} (hA : ∀ n, A n ≠ 0 → n ∈ Ioc N (2*N))
    (hB : ∀ m, B m ≠ 0 → m ∈ Ioc M (2*M))
    (ho : ∀ n, A n ≠ 0 → Odd n)
    (hprod : ∀ n m, A n ≠ 0 → B m ≠ 0 → m*n < H) (h : ℕ) :
    hbCentered H h (B*A) = r4Rect H M N B A h := by
  have hs : (Ioc M (2*M)).filter Odd ⊆ Ioc 0 H := by
    intro m hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hl,hu.trans hM⟩
  have ht : Ioc N (2*N) ⊆ Ioc 0 H := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hl,hu.trans hN⟩
  rw [hb_masked_pair, ← sum_subset hs]
  · refine sum_congr rfl fun m hm => ?_
    rw [← sum_subset ht]
    · refine sum_congr rfl fun n _ => ?_
      by_cases ha : A n = 0
      · simp [ha]
      by_cases hb : B m = 0
      · simp [hb]
      have hmn := Nat.odd_mul.mpr ⟨(mem_filter.mp hm).2,ho n ha⟩
      simp [hbMask,hprod n m ha hb,hmn]
    · intro n _ hn
      have ha : A n = 0 := by_contra fun h => hn (hA n h)
      simp [ha]
  · intro m _ hm
    refine sum_eq_zero fun n _ => ?_
    by_cases hb : B m = 0
    · simp [hb]
    have hmo : ¬ Odd m := fun h => hm (mem_filter.mpr ⟨hB m hb,h⟩)
    simp [hbMask,Nat.odd_mul,hmo]

variable {ι : Type*} [DecidableEq ι] {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}

theorem R3Grouping.ranges (hg : R3Grouping H P s p t j) :
    2 * r3MSize H P p s t ≤ H ∧ 2 * r3N H P p t ≤ H := by
  have hm : 4 ≤ r3MSize H P p s t := hg.box.long.size
  have hn : 4 ≤ r3N H P p t := hg.box.short.size
  have hp : r3MSize H P p s t * r3N H P p t ≤ H := hg.box.product
  exact ⟨(Nat.mul_le_mul_right _ (show 2 ≤ r3N H P p t by omega)).trans
    ((Nat.mul_comm _ _).trans_le hp), (Nat.mul_le_mul_right _
      (show 2 ≤ r3MSize H P p s t by omega)).trans hp⟩

theorem R3Grouping.rect (hg : R3Grouping H P s p t j) (hH : 1 < H)
    (h₂ : 2 ∈ r3Primes H) (f g : ι → ℕ → ℝ) (h : ℕ) :
    hbCentered H h (r3LongSide H (P+2) p s t f g * r3ShortSide H (P+2) p t g) =
    r4Rect H (r3MSize H P p s t) (r3N H P p t)
      (r3LongSide H (P+2) p s t f g) (r3ShortSide H (P+2) p t g) h := by
  obtain ⟨ha,hb,hp⟩ := hg.realized hH f g
  exact r4_rect_eq hg.ranges.1 hg.ranges.2 ha hb (fun _ h => r4_short_odd h₂ _ _ _ _ h) hp h

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4Reduction

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

structure R4Physical (H P M N : ℕ) (B A : ℕ → ℝ) : Prop where
  short : 4 ≤ N
  order : N ≤ M
  lower : (H:ℝ) ≤ 4*(M:ℝ)*N*(Real.log H)^P
  upper : M*N ≤ H
  exponent : 333/1000 ≤ Real.log N / Real.log H ∧ Real.log N / Real.log H ≤ 1/2
  half : (N:ℝ) ≤ (H:ℝ)^(1/2:ℝ)
  left : ∀ m, B m ≠ 0 → m ∈ Ioc M (2*M)
  right : ∀ n, A n ≠ 0 → n ∈ Ioc N (2*N)
  inside : ∀ n m, A n ≠ 0 → B m ≠ 0 → m*n < H
  rough : ∀ n, A n ≠ 0 → ∀ p ∈ r3Primes H, ¬p ∣ n
  longWeight : ∀ m, |B m| ≤ (Real.log H*(m.divisors.card:ℝ))^7
  shortWeight : ∀ n, |A n| ≤ (Real.log H*(n.divisors.card:ℝ))^4

abbrev R4Condition := ℕ → ℕ → (ℕ → ℝ) → Prop

def R4WAt (J P a k : ℕ) (Good : R4Condition) : Prop :=
  let H : ℕ := 2^k
  ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → Good H N A →
    ∀ Q D R : ℕ, R4Scale H (r4X H N) Q D R →
    ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D H γ → R4Lambda J D R H ell →
    ‖r4Form H Q D R γ ell (r4Rect H M N B A)‖ ≤ (H:ℝ)/(Real.log H)^a

def R4Available (Good : R4Condition) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ d P : ℕ, ∀ (p : Fin d → ℕ × ℕ) (t : Finset (Fin d)) (j : Fin d),
    R3Grouping H P univ p t j → ∀ g : Fin d → ℕ → ℝ, (∀ i, R4Kind (g i)) →
    Good H (r3N H P p t) (r3ShortSide H (P+2) p t g)

theorem R3Grouping.physical {d H P : ℕ} {p : Fin d → ℕ × ℕ} {t : Finset (Fin d)} {j : Fin d}
    (hg : R3Grouping H P univ p t j) (hh : 1 < H) (hl : 1 ≤ Real.log H)
    {f g : Fin d → ℕ → ℝ} (hf : ∀ i, R4Kind (f i)) (hw : ∀ i, R4Kind (g i)) :
    R4Physical H P (r3MSize H P p univ t) (r3N H P p t)
      (r3LongSide H (P+2) p univ t f g) (r3ShortSide H (P+2) p t g) := by
  obtain ⟨ha,hb,hc⟩ := hg.realized hh f g
  exact ⟨hg.box.short.size,hg.box.order,hg.box.mass,hg.box.product,hg.box.exponent,
    hg.box.half,hb,ha,hc,fun _ ht _ hp => r4_short_rough _ _ _ _ _ ht hp,
    hg.long_weight hl (fun i _ => hf i) (fun i _ => hw i),hg.short_weight hl (fun i _ => hw i)⟩

theorem r4_frozen_of_available
    (h : DirichletGRH → ∀ J P a : ℕ, ∃ Good : R4Condition,
      R4Available Good ∧ ∀ᶠ k : ℕ in atTop, R4WAt J P a k Good) : Frozen := by
  apply frozen_of_common_bilinear
  intro hgrh J P a
  obtain ⟨Good,hgood,hw⟩ := h hgrh J P (a+4)
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hp
  filter_upwards [hw,r4_collect J a,hp.eventually hgood,hp.eventually r4_two_mem,
    hp.eventually_gt_atTop 1,hlog.eventually_ge_atTop 1] with k hw hc hv h₂ hh hl
  dsimp only [R4CommonAt]
  intro d _ p t j hg f g hf hg'
  apply hc
  intro Q D R hs γ ell hγ he
  have hx := hw _ _ _ _ (hg.physical hh hl hf hg') (hv d P p t j hg g hg') Q D R hs γ ell hγ he
  simp only [hg.rect hh h₂ f g]
  exact hx

def r4SW (u Z : ℕ) : R4Condition :=
  fun H N A => R4ShortAt H N u 4 Z (fun n => (A n:ℂ))

theorem r4_sw_available (h : DirichletGRH) (u Z : ℕ) : R4Available (r4SW u Z) := by
  filter_upwards [r4_short_sw.{0} h u 4 Z] with H hh d P p t j hg g hkind
  exact hh (Fin d) P univ t p j hg g (fun i _ => hkind i)

def R4W : Prop :=
  ∀ J P a : ℕ, ∃ u Z : ℕ, ∀ᶠ k : ℕ in atTop, R4WAt J P a k (r4SW u Z)

theorem frozen_of_rectangle (hW : R4W) : Frozen := by
  apply r4_frozen_of_available
  intro h J P a
  obtain ⟨u,Z,hz⟩ := hW J P a
  exact ⟨_,r4_sw_available h u Z,hz⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4Prime

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Finset Filter
noncomputable section

theorem r4_average {δ B C ε : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) (hC : 0 ≤ C) (hε : 0 < ε) (J K V A : ℕ) :
    ∀ᶠ H : ℝ in atTop, ∀ a X E : ℕ, 0 < X → a ≤ X → (X : ℝ) ≤ B * H → H ^ δ ≤ (E : ℝ) →
      ∀ (P : Finset (ℕ × ℕ)) (T : ℕ × ℕ → Finset (ℕ × ℕ × ℕ)),
      (∀ p ∈ P, p.1 * p.2 ∈ (Ioc 0 X).erase a) →
      (∀ p ∈ P, ∀ t ∈ T p, ablTripleModulus t ∈ Ioc 0 X) →
      ∀ (c : (ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℂ),
      (∀ p ∈ P, ∀ t ∈ T p, ‖c p t‖ ≤ (C * Real.log H ^ V) *
        ((ablTripleModulus t).divisors.card : ℝ) ^ J * ((p.1 * p.2).divisors.card : ℝ) ^ K) →
      let W (p : ℕ × ℕ) (t : ℕ × ℕ × ℕ) := c p t * ablDispersionRowDiscrepancy a (p.1 * p.2) (ablTripleModulus t)
      ‖((ablAuxiliaryPrimes E).card : ℂ)⁻¹ * ∑ e ∈ ablAuxiliaryPrimes E,
        ∑ p ∈ P, ∑ t ∈ (T p).filter (fun t => p.2.Coprime e ∧ (ablTripleModulus t).Coprime e), W p t -
        ∑ p ∈ P, ∑ t ∈ T p, W p t‖ ≤ ε * H / Real.log H ^ A := by
  let J₀ : ℕ := (2 ^ (2 * (K + 1)) - 1) + (2 ^ (2 * (J + 3)) - 1) + (2 * 2 ^ (J + 2))
  let C₀ : ℝ := 4 * C * B * 3 ^ J₀
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  filter_upwards [abl_eventually_primeAuxiliary_average_saving hδ hC₀ hε 4 (V + J₀) A,
    eventually_ge_atTop B, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℝ)] with
    H hAvg hBH hL aX a X E hX ha hXH hE P T hP hT c hc
  let L := Real.log H
  let W (p : ℕ × ℕ) (t : ℕ × ℕ × ℕ) := c p t * ablDispersionRowDiscrepancy a (p.1 * p.2) (ablTripleModulus t)
  let S := P.sigma T
  let u (t : Σ _ : ℕ × ℕ, ℕ × ℕ × ℕ) := t.1.2
  let v (t : Σ _ : ℕ × ℕ, ℕ × ℕ × ℕ) := ablTripleModulus t.2
  let w (t : Σ _ : ℕ × ℕ, ℕ × ℕ × ℕ) := W t.1 t.2
  have hH := zero_lt_one.trans aX
  have hL₀ := zero_lt_one.trans_le hL
  have hX₀ : (0 : ℝ) < X := by exact_mod_cast hX
  have hB₀ := zero_lt_one.trans_le hB
  have hXH₂ : (X : ℝ) ≤ H ^ 2 := by
    rw [pow_two]
    exact hXH.trans (mul_le_mul_of_nonneg_right hBH hH.le)
  have hXH₄ : ((X ^ 2 : ℕ) : ℝ) ≤ H ^ 4 := by
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ hX₀.le hXH₂ _).trans_eq (by rw [← pow_mul])
  have hN (t : Σ _ : ℕ × ℕ, ℕ × ℕ × ℕ) (ht : t ∈ S) : 0 < u t * v t ∧ u t * v t ≤ X ^ 2 := by
    obtain ⟨hp, ht⟩ := mem_sigma.mp ht
    obtain ⟨hp₀, hpX⟩ := mem_Ioc.mp (mem_erase.mp (hP t.1 hp)).2
    obtain ⟨ht₀, htX⟩ := mem_Ioc.mp (hT t.1 hp t.2 ht)
    have hup : u t ∣ t.1.1 * t.1.2 := dvd_mul_left _ _
    have hvp : v t ∣ ablTripleModulus t.2 := dvd_refl _
    exact ⟨Nat.mul_pos (Nat.pos_of_dvd_of_pos hup hp₀) (Nat.pos_of_dvd_of_pos hvp ht₀), by
      rw [pow_two]
      exact Nat.mul_le_mul ((Nat.le_of_dvd hp₀ hup).trans hpX) ((Nat.le_of_dvd ht₀ hvp).trans htX)⟩
  have hLogX : 1 + Real.log (X : ℝ) ≤ 3 * L := by
    have h := Real.log_le_log hX₀ hXH
    rw [Real.log_mul hB₀.ne' hH.ne'] at h
    change 1 + Real.log (X : ℝ) ≤ 3 * Real.log H
    linarith [Real.log_le_log hB₀ hBH]
  have hMass : (∑ t ∈ S, ‖w t‖) ≤ C₀ * H * L ^ (V + J₀) := by
    have h := abl_dispersion_absolute_mass_le ha hX P T hP hT c (by positivity : 0 ≤ C * Real.log H ^ V) hc
    change (∑ t ∈ P.sigma T, ‖W t.1 t.2‖) ≤ _
    rw [sum_sigma]
    refine h.trans ?_
    change 4 * (C * L ^ V) * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ J₀ ≤ _
    calc
      _ ≤ 4 * (C * L ^ V) * (B * H) * (3 * L) ^ J₀ := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hXH (by positivity))
          (pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg X]) hLogX _) (by positivity) (by positivity)
      _ = _ := by dsimp only [C₀]; rw [mul_pow, pow_add]; ring
  have he (e : ℕ) : (∑ t ∈ S.filter (fun t => (u t).Coprime e ∧ (v t).Coprime e), w t) =
      ∑ p ∈ P, ∑ t ∈ (T p).filter (fun t => p.2.Coprime e ∧ (ablTripleModulus t).Coprime e), W p t := by
    simp only [S, u, v, w, sum_filter, sum_sigma]
  have ht := hAvg E (X ^ 2) hE (pow_pos hX _) hXH₄ S u v w hN hMass
  simp only [he, S, w, sum_sigma] at ht
  exact ht

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4Rows

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r4MN (M N : ℕ) := ((Ioc M (2*M)).filter Odd) ×ˢ Ioc N (2*N)
def r4Support (H M N : ℕ) := (r4MN M N).filter fun p => p.1*p.2 < H

def r4Weight (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ)
    (p : ℕ × ℕ) (t : ℕ × ℕ × ℕ) : ℂ :=
  γ t.1 t.2.1 * ell t.2.1 t.2.2 * ((B p.1 * A p.2:ℝ):ℂ)

def r4Entry (H : ℕ) (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ)
    (p : ℕ × ℕ) (t : ℕ × ℕ × ℕ) : ℂ :=
  r4Weight B A γ ell p t * ablDispersionRowDiscrepancy H (p.1*p.2) (ablTripleModulus t)

theorem r4_form_rows {H P M N : ℕ} {B A : ℕ → ℝ} (hp : R4Physical H P M N B A)
    (Q D R : ℕ) (γ ell : ℕ → ℕ → ℂ) :
    r4Form H Q D R γ ell (r4Rect H M N B A) =
      ∑ p ∈ r4Support H M N, ∑ t ∈ r4Moduli H Q D R, r4Entry H B A γ ell p t := by
  have he : r4Form H Q D R γ ell (r4Rect H M N B A) =
      ∑ t ∈ r4Moduli H Q D R, ∑ p ∈ r4MN M N, r4Entry H B A γ ell p t := by
    simp only [r4Form,r4Rect,r4Moduli,r4MN,sum_product,Complex.ofReal_sum,Complex.ofReal_mul,
      mul_sum,r3_hbKernel_cast,r4Entry,r4Weight,ablTripleModulus,mul_assoc,Nat.mul_assoc]
  rw [he,sum_comm]
  symm
  refine sum_subset (filter_subset _ _) fun p hm hn => sum_eq_zero fun t _ => ?_
  by_cases ha : A p.2 = 0
  · simp [r4Entry,r4Weight,ha]
  have hb : B p.1 = 0 := by
    by_contra hne
    exact hn (mem_filter.mpr ⟨hm,hp.inside _ _ ha hne⟩)
  simp [r4Entry,r4Weight,hb]

theorem r4_support_mem {H M N : ℕ} {p : ℕ × ℕ} (hp : p ∈ r4Support H M N) :
    p.1*p.2 ∈ (Ioc 0 H).erase H := by
  obtain ⟨hm,hh⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hm
  have h₁ := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp ha).1).1
  have h₂ := Nat.zero_lt_of_lt (mem_Ioc.mp hb).1
  exact mem_erase.mpr ⟨hh.ne,mem_Ioc.mpr ⟨Nat.mul_pos h₁ h₂,hh.le⟩⟩

theorem r4_moduli_mem :
    ∀ᶠ H : ℕ in atTop, ∀ (x : ℝ) (Q D R : ℕ), R4Scale H x Q D R →
      ∀ t ∈ r4Moduli H Q D R, ablTripleModulus t ∈ Ioc 0 H := by
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (abl_eventually_logPower_mul_le_rpow 0 (C := 8) (by norm_num)
      (η := 439999/1000000) (by norm_num))] with H hH h₈ x Q D R h t ht
  rw [pow_zero,mul_one] at h₈
  obtain ⟨ha,hb⟩ := mem_product.mp ht
  obtain ⟨hd,hr⟩ := mem_product.mp hb
  have ht' (m L : ℕ) (hm : m ∈ r4Band L) : 0 < m ∧ (m:ℝ) ≤ 2*L :=
    ⟨(mem_filter.mp hm).2.1.pos,by exact_mod_cast (mem_Ico.mp (mem_filter.mp hm).1).2.le⟩
  obtain ⟨ha₀,ha'⟩ := ht' _ _ ha
  obtain ⟨hd₀,hd'⟩ := ht' _ _ (mem_filter.mp hd).1
  obtain ⟨hr₀,hr'⟩ := ht' _ _ (mem_filter.mp hr).1
  refine mem_Ioc.mpr ⟨Nat.mul_pos (Nat.mul_pos ha₀ hd₀) hr₀,?_⟩
  have hx : 0 < (H:ℝ) := by positivity
  have hd'₁ := h.dmax
  unfold r3Y at hd'₁
  have hq₁ := h.qmax
  have hr₁ := h.rmax
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [ablTripleModulus,Nat.cast_mul]
  calc
    _ ≤ (2*(Q:ℝ))*(2*(D:ℝ))*(2*(R:ℝ)) := by gcongr
    _ = 8*(Q:ℝ)*D*R := by ring
    _ ≤ (H:ℝ)^(439999/1000000:ℝ)*(H:ℝ)^x*(H:ℝ)^(1/1000000:ℝ)*(H:ℝ)^(14/25-x) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx,
        show (439999/1000000:ℝ)+x+1/1000000+(14/25-x)=1 by ring,Real.rpow_one]

private theorem r4_tau_dvd {m n : ℕ} (hn : 0 < n) (hd : m ∣ n) :
    (m.divisors.card:ℝ) ≤ n.divisors.card := by
  exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hn.ne' hd)

theorem r4_weight_bound {H P M N J Q D R : ℕ} {B A : ℕ → ℝ} {γ ell : ℕ → ℕ → ℂ}
    (h : R4Physical H P M N B A) (hg : R4Gamma J Q D H γ) (he : R4Lambda J D R H ell)
    {p : ℕ × ℕ} (hp : p ∈ r4Support H M N) {t : ℕ × ℕ × ℕ} (ht : t ∈ r4Moduli H Q D R)
    (hu : ablTripleModulus t ∈ Ioc 0 H) :
    ‖r4Weight B A γ ell p t‖ ≤ (1 * Real.log H ^ 11) *
      ((ablTripleModulus t).divisors.card:ℝ) ^ (J+J+J) * ((p.1*p.2).divisors.card:ℝ)^11 := by
  have hl := Real.log_natCast_nonneg H
  have hm := (mem_Ioc.mp (mem_erase.mp (r4_support_mem hp)).2).1
  have hf := (mem_Ioc.mp hu).1
  obtain ⟨hq,hd⟩ := mem_product.mp ht
  obtain ⟨hd,hr⟩ := mem_product.mp hd
  have h₁ := r4_tau_dvd hm (dvd_mul_right _ _)
  have h₂ := r4_tau_dvd hm (dvd_mul_left _ _)
  have h₃ := r4_tau_dvd hf (show t.1 ∣ ablTripleModulus t from (dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have h₄ := r4_tau_dvd hf (show t.2.1 ∣ ablTripleModulus t from (dvd_mul_left _ _).trans (dvd_mul_right _ _))
  have h₅ := r4_tau_dvd hf (show t.2.2 ∣ ablTripleModulus t from dvd_mul_left _ _)
  rw [r4Weight,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  apply (mul_le_mul (mul_le_mul (hg _ hq _ hd) (he _ hd _ hr) (norm_nonneg _) (by positivity))
    (mul_le_mul (h.longWeight _) (h.shortWeight _) (abs_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans
  let Y := ((ablTripleModulus t).divisors.card:ℝ)
  let X := ((p.1*p.2).divisors.card:ℝ)
  calc
    _ ≤ Y^J*(Y^J*Y^J)*((Real.log H*X)^7*(Real.log H*X)^4) := by
      dsimp only [Y,X]; gcongr
    _ = _ := by dsimp only [Y,X]; rw [pow_add,pow_add]; ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4Lift

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r4E (H : ℕ) := ⌈(H:ℝ)^(4/1000000:ℝ)⌉₊
def r4Aux (H N : ℕ) :=
  if Real.log N / Real.log H < 4399/10000 then ({1}:Finset ℕ) else ablAuxiliaryPrimes (r4E H)

def r4Average (H M N Q D R : ℕ) (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ) : ℂ :=
  ((r4Aux H N).card:ℂ)⁻¹ * ∑ e ∈ r4Aux H N, ∑ p ∈ r4MN M N,
    ∑ t ∈ (r4Moduli H Q D R).filter (fun t => p.2.Coprime e ∧ (ablTripleModulus t).Coprime e), r4Entry H B A γ ell p t

theorem r4_average_eq {H P M N : ℕ} {B A : ℕ → ℝ} (hp : R4Physical H P M N B A)
    (Q D R : ℕ) (γ ell : ℕ → ℕ → ℂ) :
    r4Average H M N Q D R B A γ ell =
      ((r4Aux H N).card:ℂ)⁻¹ * ∑ e ∈ r4Aux H N, ∑ p ∈ r4Support H M N,
        ∑ t ∈ (r4Moduli H Q D R).filter (fun t => p.2.Coprime e ∧ (ablTripleModulus t).Coprime e), r4Entry H B A γ ell p t := by
  unfold r4Average
  congr 1
  refine sum_congr rfl fun e _ => ?_
  symm
  refine sum_subset (filter_subset _ _) fun p hm hn => sum_eq_zero fun t _ => ?_
  by_cases ha : A p.2 = 0
  · simp [r4Entry,r4Weight,ha]
  have hb : B p.1 = 0 := by
    by_contra hne
    exact hn (mem_filter.mpr ⟨hm,hp.inside _ _ ha hne⟩)
  simp [r4Entry,r4Weight,hb]

theorem r4_replacement (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ P M N Q D R : ℕ, ∀ (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → R4Scale H (r4X H N) Q D R →
      R4Gamma J Q D H γ → R4Lambda J D R H ell →
      ‖r4Average H M N Q D R B A γ ell - r4Form H Q D R γ ell (r4Rect H M N B A)‖ ≤
        ((H:ℝ)/(Real.log H)^a)/2 := by
  classical
  have h := r4_average (δ := 4/1000000) (B := 1) (C := 1) (ε := 1/2)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (J+J+J) 11 11 a
  filter_upwards [r4_moduli_mem,tendsto_natCast_atTop_atTop.eventually h,eventually_gt_atTop 0]
    with H hm ha hh P M N Q D R B A γ ell hp hs hg he
  rw [r4_form_rows hp,r4_average_eq hp]
  have hl := Real.log_natCast_nonneg H
  by_cases hu : Real.log N / Real.log H < 4399/10000
  · simp [r4Aux,hu,Nat.coprime_one_right]
    positivity
  · have hT := hm _ Q D R hs
    have he' := ha H H (r4E H) hh le_rfl (by rw [one_mul]) (Nat.le_ceil _)
      (r4Support H M N) (fun _ => r4Moduli H Q D R)
      (fun _ h => r4_support_mem h) (fun _ _ => hT) (r4Weight B A γ ell)
      (fun _ h₁ t h₂ => r4_weight_bound hp hg he h₁ h₂ (hT t h₂))
    rw [r4Aux,ite_eq_right hu]
    rw [show (H:ℝ)/(Real.log H)^a/2 = (1/2:ℝ)*H/(Real.log H)^a by ring]
    exact he'

def R4AveragedAt (J P a k : ℕ) (Good : R4Condition) : Prop :=
  let H : ℕ := 2^k
  ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → Good H N A →
    ∀ Q D R : ℕ, R4Scale H (r4X H N) Q D R →
    ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D H γ → R4Lambda J D R H ell →
    ‖r4Average H M N Q D R B A γ ell‖ ≤ ((H:ℝ)/(Real.log H)^a)/2

theorem r4_of_average {J P a : ℕ} {Good : R4Condition}
    (h : ∀ᶠ k : ℕ in atTop, R4AveragedAt J P a k Good) :
    ∀ᶠ k : ℕ in atTop, R4WAt J P a k Good := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h,ht.eventually (r4_replacement J a)] with k hh hr
  dsimp only [R4WAt]
  intro M N B A hp ha Q D R hs γ ell hg he
  have h₁ := hh M N B A hp ha Q D R hs γ ell hg he
  have h₂ := hr P M N Q D R B A γ ell hp hs hg he
  have ht' := norm_sub_le (r4Average (2^k) M N Q D R B A γ ell) (r4Average (2^k) M N Q D R B A γ ell - r4Form (2^k) Q D R γ ell (r4Rect (2^k) M N B A))
  rw [sub_sub_cancel] at ht'
  exact ht'.trans ((add_le_add h₁ h₂).trans_eq (add_halves _))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4Cauchy

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r4Inner (H N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (e u m q d : ℕ) : ℂ :=
  ∑ n ∈ Ioc N (2*N), ∑ r ∈ r4Rs H R,
    if n % e = u then
      if n.Coprime e ∧ (q*d*r).Coprime e then
        (A n:ℂ) * ell d r * ablDispersionRowDiscrepancy H (m*n) (q*d*r)
      else 0
    else 0

def r4MS (M : ℕ) := (Ioc M (2*M)).filter Odd
def r4Outer (H M N Q D : ℕ) :=
  ((r4Aux H N).sigma (fun e => range e)) ×ˢ r4MS M ×ˢ r4Band Q ×ˢ r4Ds H D

abbrev R4Row := (Σ _ : ℕ, ℕ) × ℕ × ℕ × ℕ

def r4Left (B : ℕ → ℝ) (γ : ℕ → ℕ → ℂ) (w : R4Row) :=
  (B w.2.1:ℂ)*γ w.2.2.1 w.2.2.2

def r4Right (H N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (w : R4Row) :=
  r4Inner H N R A ell w.1.1 w.1.2 w.2.1 w.2.2.1 w.2.2.2

theorem r4_aux_pos {H N e : ℕ} (he : e ∈ r4Aux H N) : 0 < e := by
  unfold r4Aux at he
  split at he
  · rw [mem_singleton] at he; omega
  · exact (mem_filter.mp he).2.pos

theorem r4_reorder (H M N Q D R : ℕ) (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ) :
    r4Average H M N Q D R B A γ ell =
      ((r4Aux H N).card:ℂ)⁻¹ * ∑ w ∈ r4Outer H M N Q D,
        r4Left B γ w * r4Right H N R A ell w := by
  unfold r4Average r4Outer
  rw [sum_product,sum_sigma]
  congr 1
  refine sum_congr rfl fun e he => ?_
  have he₀ := r4_aux_pos he
  simp only [r4Left,r4Right,r4Inner,r4MN,r4Moduli,r4MS,sum_filter,sum_product,mul_sum]
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun m _ => ?_
  by_cases hom : Odd m
  case neg => simp [hom]
  simp only [ite_eq_left hom]
  rw [sum_comm (s := Ioc N (2*N))]
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm (s := Ioc N (2*N))]
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun r _ => ?_
  simp only [r4Entry,r4Weight,ablTripleModulus,mul_ite,mul_zero,sum_ite_eq,
    mem_range,Nat.mod_lt n he₀,ite_true,Complex.ofReal_mul]
  split <;> ring

def r4Variance (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) : ℝ :=
  ∑ w ∈ r4Outer H M N Q D, ‖r4Right H N R A ell w‖^2

def r4OuterCost (H M N Q D : ℕ) (B : ℕ → ℝ) (γ : ℕ → ℕ → ℂ) :=
  ((r4Aux H N).card:ℝ)⁻¹^2 * ∑ w ∈ r4Outer H M N Q D, ‖r4Left B γ w‖^2

theorem r4_cauchy (H M N Q D R : ℕ) (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ) :
    ‖r4Average H M N Q D R B A γ ell‖^2 ≤
      r4OuterCost H M N Q D B γ * r4Variance H M N Q D R A ell := by
  rw [r4_reorder,norm_mul,norm_inv,Complex.norm_natCast,mul_pow,r4OuterCost,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ (fun w => ‖r4Left B γ w‖) (fun w => ‖r4Right H N R A ell w‖)

theorem r4_outer_eq (H M N Q D : ℕ) (B : ℕ → ℝ) (γ : ℕ → ℕ → ℂ) :
    r4OuterCost H M N Q D B γ =
    (((r4Aux H N).card:ℝ)⁻¹^2 * ∑ e ∈ r4Aux H N, (e:ℝ)) *
    (∑ m ∈ r4MS M, |B m|^2) * (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D, ‖γ q d‖^2) := by
  simp only [r4OuterCost,r4Outer,r4Left,sum_product,card_sigma,Nat.cast_sum,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sum_const,card_range,nsmul_eq_mul,← mul_sum,← sum_mul]
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4ShortEnergy

-/
section
open Filter Finset MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def R4BDHAt (H N K B A : ℕ) (η : ℝ) (a : ℕ → ℂ) : Prop :=
  ∀ (Y r : ℕ), 0 < Y → (Y:ℝ)*(H:ℝ)^η ≤ N → 0 < r → r ≤ H →
    ∀ S : Finset ℕ, (∀ b ∈ S, Y ≤ b ∧ b ≤ K*Y) →
      (∑ b ∈ S, (b.divisors.card:ℝ)^B * hbClassVar b (Ioc N (2*N)) (hbMasked r a)) ≤
        (N:ℝ)^2/(Real.log H)^A

def r4EnergyLoss (d : ℕ) : ℕ := d*2+(2^(d*2)-1)

theorem R4Envelope.energy {H d X : ℕ} (hX : 0 < X) (hXH : X ≤ H)
    {A : ArithmeticFunction ℝ} (ha : R4Envelope H d A)
    {I : Finset ℕ} (hi : I ⊆ Ioc 0 X) (r : ℕ) :
    (∑ n ∈ I, ‖hbMasked r (fun n => (A n:ℂ)) n‖^2) ≤
      (X:ℝ)*(1+Real.log H)^r4EnergyLoss d := by
  have hL := Real.log_natCast_nonneg H
  have hL' := Real.log_natCast_nonneg X
  have hlog := Real.log_le_log (show 0 < (X:ℝ) by positivity)
    (show (X:ℝ) ≤ H by exact_mod_cast hXH)
  have hm : (∑ n ∈ Ioc 0 X, (n.divisors.card:ℝ)^(d*2)) ≤
      (X:ℝ)*(1+Real.log H)^(2^(d*2)-1) := by
    have hX' : (1:ℝ) ≤ X := by exact_mod_cast hX
    have h := sum_fouvryTau_pow_le_real (k := 2) (by decide) (d*2) hX'
    simp only [fouvryTau_two,Nat.floor_natCast] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hlog 1) _) (by positivity))
  have ht (n : ℕ) (_ : n ∈ Ioc 0 X) :
      ‖hbMasked r (fun n => (A n:ℂ)) n‖^2 ≤
      ((1+Real.log H)^(d*2)) * (n.divisors.card:ℝ)^(d*2) := by
    rw [← mul_pow, pow_mul]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have h : ‖hbMasked r (fun n => (A n:ℂ)) n‖ ≤ |A n| := by
      unfold hbMasked
      split <;> simp
    exact (h.trans (ha n)).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)) _)
  refine (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => sq_nonneg _)).trans
    ((sum_le_sum ht).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  unfold r4EnergyLoss
  rw [pow_add]
  ring

theorem R4Envelope.dyadic_energy {H d N : ℕ} (hN : 0 < N) (hNH : 2*N ≤ H)
    (hL : 2 ≤ Real.log H) {A : ArithmeticFunction ℝ} (ha : R4Envelope H d A) (r : ℕ) :
    (∑ n ∈ Ioc N (2*N), ‖hbMasked r (fun n => (A n:ℂ)) n‖^2) ≤
      (N:ℝ)*(Real.log H)^(1+2*r4EnergyLoss d) := by
  have hi : Ioc N (2*N) ⊆ Ioc 0 (2*N) := Ioc_subset_Ioc_left (Nat.zero_le N)
  have hl := Real.log_natCast_nonneg H
  have hh : 1+Real.log H ≤ (Real.log H)^2 := by nlinarith
  refine (ha.energy (by positivity) hNH hi r).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,pow_add,pow_one,pow_mul]
  calc
    _ ≤ Real.log H * (N:ℝ) * ((Real.log H)^2)^r4EnergyLoss d := by gcongr
    _ = _ := by ring

theorem R3Grouping.short_energy {ι : Type*} [DecidableEq ι]
    {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
    (hg : R3Grouping H P s p t j) (hL : 2 ≤ Real.log H)
    {g : ι → ℕ → ℝ} (h : ∀ i ∈ t, R4Kind (g i)) (r : ℕ) :
    let N := r3N H P p t
    let a := fun n => (r3ShortSide H (P+2) p t g n:ℂ)
    (∑ n ∈ Ioc N (2*N), ‖hbMasked r a n‖^2) ≤ (N:ℝ)*(Real.log H)^527 := by
  have hn : 4 ≤ r3N H P p t := hg.box.short.size
  exact (hg.short_weight (by linarith) h).dyadic_energy (by omega) hg.ranges.2 hL r

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4ShortBDHAux

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r4TauLoss (B : ℕ) := 1+2*(2^(B*2)-1)
def r4BdhCut (B A : ℕ) := (4+529+527+r4TauLoss B)+(A*2)

theorem r4_tau_cost {N Y K H : ℕ} (hY : 0 < Y) (hK : 0 < K) (hYN : Y ≤ N)
    (hKY : K*Y ≤ H) (hL : 2 ≤ Real.log H) (hKL : 3*(K:ℝ) ≤ Real.log H) (B : ℕ) :
    hbTauBudget (2*N) Y K B ≤ (N:ℝ)*(Real.log H)^r4TauLoss B := by
  have hd : (2*N/Y+1)*Y ≤ 3*N := by
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self (2*N) Y
    omega
  have hl := Real.log_natCast_nonneg H
  have hky : 0 < ((K*Y:ℕ):ℝ) := by positivity
  have hh := Real.log_le_log hky (show ((K*Y:ℕ):ℝ) ≤ H by exact_mod_cast hKY)
  have hu : 1+Real.log ((K*Y:ℕ):ℝ) ≤ (Real.log H)^2 := by nlinarith
  have h₁ : ((2*N/Y : ℕ)+1:ℝ)*((K*Y:ℕ):ℝ) ≤ (N:ℝ)*Real.log H := by
    have ht : ((2*N/Y : ℕ)+1:ℝ)*Y ≤ 3*(N:ℝ) := by exact_mod_cast hd
    calc
      _ = (((2*N/Y : ℕ)+1:ℝ)*Y)*K := by rw [Nat.cast_mul]; ring
      _ ≤ 3*(N:ℝ)*K := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = (N:ℝ)*(3*K) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hKL (by positivity)
  have h₂ := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_natCast_nonneg (K*Y))) hu
    (2^(B*2)-1:ℕ)
  refine (mul_le_mul h₁ h₂ (pow_nonneg (add_nonneg zero_le_one
    (Real.log_natCast_nonneg _)) _) (by positivity)).trans_eq ?_
  rw [r4TauLoss,pow_add,pow_one,pow_mul (Real.log H) 2 (2^(B*2)-1),mul_assoc]

theorem r4_sieve_cost {N Y K U : ℕ} {L T : ℝ} (hT : 0 < T) (hU : T ≤ 2*(U:ℝ))
    (hY : (Y:ℝ)*T ≤ N) (hK : 2*((K:ℝ)^2+4*(1+(2*Real.pi)^2)) ≤ L) :
    hbSieveCost Y K U ((2*N:ℕ):ℝ) ≤ L*N/T := by
  have hu : 0 < (U:ℝ) := by linarith
  have ht := (le_div_iff₀ hT).mpr hY
  have hf : ((2*N:ℕ):ℝ)/(U:ℝ) ≤ 4*N/T := by
    rw [Nat.cast_mul,Nat.cast_ofNat,div_le_div_iff₀ hu hT]
    nlinarith [mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg (α := ℝ) N)]
  let C := 1+(2*Real.pi)^2
  have hc : 0 ≤ C := by unfold C; positivity
  unfold hbSieveCost
  rw [mul_div_assoc]
  calc
    _ ≤ 2 * ((K:ℝ)^2*((N:ℝ)/T)+C*(4*N/T)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left ht (by positivity))
        (mul_le_mul_of_nonneg_left hf hc)) (by norm_num)
    _ = (2*((K:ℝ)^2 + 4*C))*N/T := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (by positivity)) hT.le

private theorem r4_two_terms {U N L V E : ℝ} {T : ℕ}
    (hn : 0 ≤ N) (hl : 2 ≤ L) (he : 0 ≤ E)
    (hu : U ≤ L^T) (hv : V ≤ L*N/L^T) (hen : E ≤ N*L^527) :
    U*(N/L^T)^2 + V*E ≤ N^2*L^529/L^T := by
  have hl₀ : 0 < L := by linarith
  have h₁ : U*(N/L^T)^2 ≤ N^2/L^T := by
    refine (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans_eq ?_
    field_simp
  have h₂ : V*E ≤ N^2*L^528/L^T := by
    refine (mul_le_mul hv hen he (by positivity)).trans_eq ?_
    ring
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_div,div_le_div_iff_of_pos_right (by positivity)]
  have h1 : 1 ≤ L := by linarith
  have hsum : 1+L^528 ≤ L^529 := by
    rw [show 529 = 528+1 from rfl, pow_succ L 528]
    nlinarith [one_le_pow₀ h1 (n := 528)]
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left hsum (sq_nonneg N)

theorem r4_bdh_absorb {B A : ℕ} {N L F U V E D W : ℝ}
    (hn : 0 ≤ N) (hl : 2 ≤ L) (hu₀ : 0 ≤ U) (hv₀ : 0 ≤ V)
    (he₀ : 0 ≤ E) (hd₀ : 0 ≤ D)
    (hf : F ≤ L^4) (hu : U ≤ L^(r4BdhCut B A)) (hv : V ≤ L*N/L^(r4BdhCut B A))
    (he : E ≤ N*L^527) (hd : D ≤ N*L^r4TauLoss B)
    (hw : W^2 ≤ F*(U*(N/L^(r4BdhCut B A))^2+V*E)*E*D) :
    W ≤ N^2/L^A := by
  have hl₀ : 0 < L := by linarith
  have ht := r4_two_terms hn hl he₀ hu hv he
  apply le_of_sq_le_sq _ (by positivity)
  refine hw.trans ?_
  calc
    _ ≤ L^4*(N^2*L^529/L^(r4BdhCut B A))*(N*L^527)*(N*L^r4TauLoss B) := by
      refine mul_le_mul ?_ hd hd₀ (by positivity)
      refine mul_le_mul ?_ he he₀ (by positivity)
      exact mul_le_mul hf ht (by positivity) (by positivity)
    _ = _ := by
      rw [r4BdhCut,pow_add L (4+529+527+r4TauLoss B) (A*2),
        pow_add L (4+529+527) (r4TauLoss B),pow_mul L A 2]
      field_simp
      ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4ShortBDH

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem R4ShortAt.bdh {H N K B A : ℕ} {η : ℝ} {a : ℕ → ℂ}
    (ha : R4ShortAt H N (r4BdhCut B A) 2 (r4BdhCut B A) a)
    (hn : 0 < N) (hNH : N ≤ H) (hK : 0 < K)
    (he : ∀ r : ℕ, (∑ n ∈ Ioc N (2*N), ‖hbMasked r a n‖^2) ≤
      (N:ℝ)*(Real.log H)^527)
    (hl : 2 ≤ Real.log H) (hk : 3*(K:ℝ) ≤ Real.log H)
    (hc : 2*((K:ℝ)^2+4*(1+(2*Real.pi)^2)) ≤ Real.log H)
    (hk' : (K:ℝ) ≤ (H:ℝ)^η) (ht : (Real.log H)^r4BdhCut B A ≤ (H:ℝ)^η) :
    R4BDHAt H N K B A η a := by
  intro Y r hY hYN hr hrH S hs
  let T := r4BdhCut B A
  let L := Real.log H
  let U := ⌊L^T⌋₊
  have hl' : 1 ≤ L := by unfold L; linarith
  have hL := zero_lt_one.trans_le hl'
  have hp : 1 ≤ L^T := one_le_pow₀ hl'
  have hu : 1 ≤ U := Nat.le_floor (by simpa using hp)
  have hu' : (U:ℝ) ≤ L^T := Nat.floor_le (by positivity)
  have hu'' : L^T ≤ 2*(U:ℝ) := by
    have huR : (1:ℝ) ≤ U := by exact_mod_cast hu
    have h := Nat.lt_floor_add_one (L^T)
    change L^T < (U:ℝ)+1 at h
    linarith
  have hKY : K*Y ≤ N := by
    exact_mod_cast ((mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg Y)).trans
      ((mul_comm _ _).trans_le hYN))
  have hKYH := hKY.trans hNH
  have hd : Y ≤ N := (Nat.le_mul_of_pos_left _ hK).trans hKY
  have hm : ((K*Y*r:ℕ):ℝ) ≤ (H:ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast Nat.mul_le_mul hKYH hrH
  have hf : (1+Real.log ((K*Y:ℕ):ℝ))^2 ≤ L^4 := by
    have h₁ : Real.log ((K*Y:ℕ):ℝ) ≤ L :=
      Real.log_le_log (by positivity) (by exact_mod_cast hKYH)
    have h₂ : 1+Real.log ((K*Y:ℕ):ℝ) ≤ L^2 := by
      change 2 ≤ L at hl
      nlinarith
    have h₃ := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_natCast_nonneg _)) h₂ 2
    rwa [← pow_mul] at h₃
  have hsieve := r4_sieve_cost (zero_lt_one.trans_le hp) hu''
    ((mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg Y)).trans hYN) hc
  have hv : 0 ≤ hbSieveCost Y K U ((2*N:ℕ):ℝ) := by unfold hbSieveCost; positivity
  have hw := ha.weighted_variance hY hK hu hu' hr hm S hs N (2*N) (by positivity) B
  have htau : 0 ≤ hbTauBudget (2*N) Y K B := by
    have := Real.log_natCast_nonneg (K*Y)
    unfold hbTauBudget
    positivity
  exact r4_bdh_absorb (B := B) (A := A) (Nat.cast_nonneg N) hl (Nat.cast_nonneg U)
    hv (sum_nonneg (fun _ _ => sq_nonneg _)) htau hf hu' hsieve (he r)
    (r4_tau_cost hY hK hd hKYH hl hk B) hw

universe v

theorem r4_short_bdh (hgrh : DirichletGRH) (K B A : ℕ) (hK : 0 < K)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ H : ℕ in atTop, ∀ (ι : Type v) [DecidableEq ι] (P : ℕ)
      (s t : Finset ι) (p : ι → ℕ × ℕ) (j : ι), R3Grouping H P s p t j →
      ∀ f : ι → ℕ → ℝ, (∀ i ∈ t, R4Kind (f i)) →
      R4BDHAt H (r3N H P p t) K B A η (fun n => (r3ShortSide H (P+2) p t f n:ℂ)) := by
  let T := r4BdhCut B A
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [r4_short_sw.{v} hgrh T 2 T,hlog.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop (3*(K:ℝ)),
    hlog.eventually_ge_atTop (2*((K:ℝ)^2+4*(1+(2*Real.pi)^2))),
    ht.eventually ((tendsto_rpow_atTop hη).eventually_ge_atTop (K:ℝ)),
    ht.eventually (abl_eventually_logPower_mul_le_rpow T (C := 1) (by norm_num) hη)]
    with H hsw hl hk hc hk' ht'
  intro ι _ P s t p j hg f hf
  have hn : 4 ≤ r3N H P p t := hg.box.short.size
  have hh := hg.ranges.2
  exact (hsw ι P s t p j hg f hf).bdh (by omega) (by omega) hK
    (hg.short_energy hl hf) hl hk hc hk' (by simpa only [one_mul] using ht')

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4Cost

-/
section
open Finset Filter ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r4_E_large : Tendsto r4E atTop atTop := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 4/1000000)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun H : ℕ => (H:ℝ)) atTop atTop)
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [ht.eventually_ge_atTop (n:ℝ)] with H h
  exact Nat.cast_le (α := ℝ) |>.mp (h.trans (Nat.le_ceil _))

theorem r4_aux_cost :
    ∀ᶠ H : ℕ in atTop, ∀ N : ℕ,
    ((r4Aux H N).card:ℝ)⁻¹^2 * (∑ e ∈ r4Aux H N, (e:ℝ)) ≤ (Real.log H)^2 := by
  filter_upwards [r4_E_large.eventually abl_eventually_auxiliaryPrimes_card,
    r4_E_large.eventually_gt_atTop 1, eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 8]
    with H hh he hH hl N
  have hl' : 8 ≤ Real.log H := hl
  unfold r4Aux
  split
  · simp only [card_singleton,Nat.cast_one,inv_one,one_pow,sum_singleton,mul_one]
    nlinarith
  let E := r4E H
  let U := ablAuxiliaryPrimes E
  have he' : 1 < (E:ℝ) := by exact_mod_cast he
  have he₀ : 0 < (E:ℝ) := by linarith
  have heL := Real.log_pos he'
  have hEH : E ≤ H := Nat.ceil_le.mpr (by
    have hm := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ H by exact_mod_cast hH.le)
      (show (4/1000000:ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at hm)
  have hcmp := Real.log_le_log he₀ (show (E:ℝ) ≤ H by exact_mod_cast hEH)
  have hx : (E:ℝ)/(4*Real.log E) ≤ (U.card:ℝ) := hh
  have hu : (0:ℝ) < U.card := lt_of_lt_of_le (by positivity) hx
  have htotal : (∑ e ∈ U, (e:ℝ)) ≤ (U.card:ℝ) * (2*E) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun e he => by exact_mod_cast (mem_Ioc.mp (mem_filter.mp he).1).2
  calc
    _ ≤ (U.card:ℝ)⁻¹^2 * ((U.card:ℝ) * (2*E)) := mul_le_mul_of_nonneg_left htotal (sq_nonneg _)
    _ = 2*((E:ℝ)/U.card) := by field_simp
    _ ≤ 2*(4*Real.log E) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [div_le_iff₀ hu,mul_comm]
      exact (div_le_iff₀ (by positivity)).mp hx
    _ ≤ _ := by nlinarith

def r4EnergyPow (j : ℕ) := 1+2*r4EnergyLoss j

theorem r4_L2 {H X j : ℕ} {S : Finset ℕ} (hX : 0 < X) (hXH : 2*X ≤ H)
    (hs : S ⊆ Ioc 0 (2*X)) (hl : 2 ≤ Real.log H) (f : ℕ → ℝ)
    (hf : ∀ n ∈ S, f n ≤ (Real.log H * (n.divisors.card:ℝ))^j) (hn : ∀ n ∈ S, 0 ≤ f n) :
    (∑ n ∈ S, f n ^ 2) ≤ (X:ℝ)*(Real.log H)^r4EnergyPow j := by
  classical
  let A : ArithmeticFunction ℝ := ⟨fun n => if n ∈ S then f n else 0, by
    have hz : 0 ∉ S := fun h => (Nat.lt_irrefl _) (mem_Ioc.mp (hs h)).1
    simp [hz]⟩
  have hl₀ := Real.log_natCast_nonneg H
  have ha : R4Envelope H j A := by
    intro n
    change |if n ∈ S then f n else 0| ≤ _
    by_cases h : n ∈ S
    · rw [ite_eq_left h,abs_of_nonneg (hn n h)]; exact hf n h
    · rw [ite_eq_right h,abs_zero]; positivity
  have he := ha.energy (by positivity) hXH hs 1
  have hm : (∑ n ∈ S, f n ^ 2) ≤ ((2*X:ℕ):ℝ)*(1+Real.log H)^r4EnergyLoss j := by
    refine le_trans (le_of_eq ?_) he
    refine sum_congr rfl fun n h => ?_
    have hn' : A n = f n := ite_eq_left (α := ℝ) h
    simp [hbMasked,hn',abs_of_nonneg (hn _ h)]
  have hl₂ : 1+Real.log H ≤ Real.log H ^ 2 := by nlinarith
  refine hm.trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,r4EnergyPow,pow_add,pow_one,pow_mul]
  calc
    _ ≤ Real.log H * (X:ℝ) * ((Real.log H)^2)^r4EnergyLoss j := by gcongr
    _ = _ := by ring

theorem r4_Gamma_energy {J H Q D : ℕ} {γ : ℕ → ℕ → ℂ} (hg : R4Gamma J Q D H γ)
    (hq : 0 < Q) (hqH : 2*Q ≤ H) (hl : 2 ≤ Real.log H) :
    (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D, ‖γ q d‖^2) ≤
      (D:ℝ)*((Q:ℝ)*(Real.log H)^r4EnergyPow J) := by
  have hd : (r4Ds H D).card ≤ D := by
    refine ((card_filter_le _ _).trans (card_filter_le _ _)).trans ?_
    rw [Nat.card_Ico]; omega
  have hs : r4Band Q ⊆ Ioc 0 (2*Q) := by
    intro q h
    obtain ⟨hm,ho,_⟩ := mem_filter.mp h
    exact mem_Ioc.mpr ⟨ho.pos,(mem_Ico.mp hm).2.le⟩
  have hc := r4_L2 (j := J) hq hqH hs hl (fun n => (n.divisors.card:ℝ)^J)
    (fun n _ => pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ Real.log H)) _)
    (fun _ _ => by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg D))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  have ht := sum_le_sum (s := r4Ds H D) fun d hd =>
    pow_le_pow_left₀ (norm_nonneg _) (hg q hq d hd) 2
  rw [sum_const,nsmul_eq_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (sq_nonneg _))

end
end Goldbach.Dyadic2k.HighModulus
end

