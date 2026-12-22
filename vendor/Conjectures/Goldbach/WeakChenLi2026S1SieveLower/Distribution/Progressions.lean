import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Identity
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Moments
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Shape

section

/-!
Moving residue estimates at exponent .565.
Adapted from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums, Apache-2.0.
The weight, support and norm conventions are the original ones.
-/

noncomputable section
namespace FIGold
open Finset Filter Goldbach.Dyadic2k.HighModulus
open ArithmeticFunction
open scoped ArithmeticFunction.zeta
variable {α : Type}
open private FIGold.block_large from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums

def largeMods565 (k L : ℕ) := (highModuli565 k).filter (fun r : ℕ => Nat.Coprime L r)

lemma hbD_le_target565 {k L : ℕ} (hk : 4 ≤ k) (hl : 2 ^ k ≤ 2 * L) : hbD565 k ≤ L := by
  let H : ℝ := (2 ^ k : ℕ)
  have h₁₆ : 16 ≤ H := by dsimp [H]; exact_mod_cast FIGold.block_large hk
  have h₁ : 1 ≤ H := by linarith
  have hH := zero_lt_one.trans_le h₁
  have hroot : 2 ≤ H ^ (1/4 : ℝ) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by norm_num) hH.le (by norm_num)]
    norm_num
    exact h₁₆
  have hd : (hbD565 k : ℝ) ≤ H ^ (3/4 : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg hH.le (565/1000))).trans
      (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num))
  have hprod : 2 * (hbD565 k : ℝ) ≤ H := by
    calc
      _ ≤ H ^ (1/4 : ℝ) * H ^ (3/4 : ℝ) := mul_le_mul hroot hd (by positivity) (by positivity)
      _ = H := by rw [← Real.rpow_add hH, show (1/4 : ℝ) + 3/4 = 1 by norm_num, Real.rpow_one]
  have hprod' : 2 * hbD565 k ≤ 2 ^ k := by dsimp [H] at hprod; exact_mod_cast hprod
  omega

lemma above_eq565 (k L : ℕ) :
    (largeMods565 k L).filter (fun r => hbT k < r) =
      (highModuliAbove565 (49999/100000) k).filter (fun r => Nat.Coprime L r) := by
  ext r
  constructor
  · intro h
    obtain ⟨hr, ht⟩ := mem_filter.mp h
    obtain ⟨hh, hc⟩ := mem_filter.mp hr
    obtain ⟨hI, ho⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht, (mem_Ioc.mp hI).2⟩, ho⟩, hc⟩
  · intro h
    obtain ⟨hr, hc⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(hb_modulus_ranges565 k).2.2 hr, hc⟩,
      (mem_Ioc.mp (mem_filter.mp hr).1).1⟩

theorem ap_retained_mass565 {H L P b d : ℕ} {x : R3Tiles α} {B : ArithmeticFunction ℝ}
    (hc : R3Cover565 H (P+2) b d (Real.log H) B x) {n : ℕ} (hn : n ∈ Ico 1 H) :
    |apRetained H L P d x n| ≤ Real.log H * (n.divisors.card:ℝ)^b := by
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans
      (hc.mass n hn))

theorem ap_kept_valid565 {H L P b d : ℕ} {x : R3Tiles α} {B : ArithmeticFunction ℝ}
    (hLH : L ≤ H) (hc : R3Cover565 H (P+2) b d (Real.log H) B x) (hd : d ≤ 8)
    (hw : ((r3Walls565 H (P+2)).card:ℝ) ≤ (H:ℝ)/(Real.log H)^P)
    (hmesh : (1+r3Rho H (P+2))^8 ≤ 2 ∧
      (1+r3Rho H (P+2))^8 ≤ 1+(Real.log H ^ P)⁻¹) :
    APValid H L P b B (apRetained H L P d x) := by
  refine ⟨fun _ hn => ap_retained_mass565 hc hn,r3Walls565 H (P+2),hw,?_⟩
  intro n hn _ hcore hu hs
  unfold apRetained
  have hnH : n ∈ Ico 1 H := Ico_subset_Ico_right hLH hn
  rw [← hc.agree n hnH hs]
  refine sum_subset (filter_subset _ _) fun i hi hbad => ?_
  by_contra hne
  obtain ⟨ha,hb,hd'⟩ := hc.band i hi n hne
  have ha₀ := zero_lt_one.trans_le ha
  have hl := Real.log_natCast_nonneg H
  have hr : 0 ≤ r3Rho H (P+2) := by unfold r3Rho; positivity
  have hz := pow_le_pow_right₀ (show 1 ≤ 1+r3Rho H (P+2) by linarith) hd
  have hm := hcore.1
  have hnH' := (mem_Ico.mp hnH).2
  rw [Nat.cast_sub (mem_Ico.mp hn).2.le, div_eq_mul_inv] at hu
  refine hbad (mem_filter.mpr ⟨hi,hm.le.trans (hd'.trans
    (mul_le_mul_of_nonneg_right (hz.trans hmesh.1) ha₀.le)),?_⟩)
  calc
    _ ≤ (1+(Real.log H ^ P)⁻¹)*(n:ℝ) := mul_le_mul (hz.trans hmesh.2) hb ha₀.le (by positivity)
    _ = (n:ℝ) + n*(Real.log H ^ P)⁻¹ := by ring
    _ ≤ (n:ℝ) + H*(Real.log H ^ P)⁻¹ := by gcongr
    _ < L := by linarith only [hu]

theorem ap_cost_pos565 (J k : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ hbCost565 J k C := by
  have hp : 1 ≤ productCutoffModulus (hbT k) 2 (hbD565 k) := by
    unfold productCutoffModulus
    exact Nat.succ_le_of_lt (by positivity)
  have hh := Real.log_nonneg (show (1:ℝ) ≤ (productCutoffModulus (hbT k) 2 (hbD565 k) : ℝ)
    by exact_mod_cast hp)
  unfold hbCost565; positivity

lemma Rect.inside565 {d H L P : ℕ} {p : Fin d → ℕ × ℕ} {t : Finset (Fin d)} {j : Fin d}
    (hg : R3Grouping565 H P univ p t j) (hH : 1 < H)
    (hcut : (1+r3Rho H (P+2))^(2*(univ : Finset (Fin d)).card) *
      (∏ i ∈ univ, r3Size H (P+2) (p i)) < L)
    (f g : Fin d → ℕ → ℝ) :
    Inside L (r3LongSide H (P+2) p univ t f g) (r3ShortSide H (P+2) p t g) := by
  let s : Finset (Fin d) := univ
  have hs : t ⊆ s := hg.sub
  have ha (i : Fin d) :
      R3Band H (P+2) 1 (r3SBase H (P+2) p i) (r3Smooth H (P+2) (p i).1 (f i)) :=
    r3_smooth_band hH _ _ _
  have hb (i : Fin d) :
      R3Band H (P+2) 1 (r3TBase H (P+2) p i) (r3Rough H (P+2) (p i).2 (g i)) :=
    r3_rough_band hH _ _ _
  have hn := r3_band_prod t (fun i _ => hb i)
  have hm := (r3_band_prod s (fun i _ => ha i)).mul (r3_band_prod (s \ t) (fun i _ => hb i))
  intro n m h₁ h₂
  have hn' := (hn.2 _ h₁).2
  have hm' := (hm.2 _ h₂).2
  have hc : s.card + (s \ t).card + t.card = 2*s.card := by
    rw [Nat.add_assoc,card_sdiff_add_card_eq_card hs,two_mul]
  have hmn : (m:ℝ)*n < L := by
    refine (mul_le_mul hm' hn' (by positivity) ((Nat.cast_nonneg _).trans hm')).trans_lt ?_
    rw [mul_mul_mul_comm, ← pow_add,hc]
    have he := r3_group_product hs (r3SBase H (P+2) p) (r3TBase H (P+2) p)
    unfold r3N₀ r3M₀ at he
    rw [he]
    exact hcut
  exact_mod_cast hmn

theorem moduli_below_target565 :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, 2^k ≤ 2*L →
      highModuliAbove565 (49999/100000) k ⊆ Ioc 0 L := by
  have ht := (tendsto_rpow_atTop (by norm_num : 0 < (1 - 565/1000 : ℝ))).comp
    (tendsto_natCast_atTop_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))))
  filter_upwards [ht.eventually_ge_atTop 2] with k hk L hL
  let H : ℝ := (2^k:ℕ)
  have hH : 0 < H := by unfold H; positivity
  have hd : (hbD565 k:ℝ) ≤ H^(565/1000:ℝ) := Nat.floor_le (by positivity)
  have h2 : 2 * hbD565 k ≤ 2^k := by
    have hle : (2:ℝ) * hbD565 k ≤ H := calc
      _ ≤ H^(1 - 565/1000:ℝ) * H^(565/1000:ℝ) := mul_le_mul hk hd (by positivity) (by positivity)
      _ = H := by rw [← Real.rpow_add hH, sub_add_cancel, Real.rpow_one]
    unfold H at hle
    exact_mod_cast hle
  intro r hr
  obtain ⟨hr₀,hr₁⟩ := mem_Ioc.mp (mem_filter.mp hr).1
  change r ≤ hbD565 k at hr₁
  exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hr₀, by omega⟩

lemma long_increasing565 (H : ℕ) {A : ArithmeticFunction ℝ} (ha : R3Increasing A) :
    R3Increasing (r3Long565 H A) := by
  refine ⟨r3_long_increasing565 H ha,fun n => ?_⟩
  change (if n ≤ r3Cut565 H then 0 else A n) ≤ _
  split
  · exact add_nonneg zero_le_one (Real.log_natCast_nonneg n)
  · exact ha.2 n

lemma long_stable565 {H L : ℕ} (h : L ≤ H) (A : ArithmeticFunction ℝ) :
    r3Long565 L (r3Long565 H A) = r3Long565 H A := by
  have ht : r3Cut565 L ≤ r3Cut565 H :=
    Nat.floor_mono (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h) (by norm_num))
  ext n
  change (if n ≤ r3Cut565 L then 0 else if n ≤ r3Cut565 H then 0 else A n) =
    if n ≤ r3Cut565 H then 0 else A n
  split
  next hn => rw [ite_eq_left (hn.trans ht)]
  next => rfl

lemma type_pointwise565 {H L r : ℕ} (hL : Even L) (hpos : 0 < L)
    (hle : L ≤ H) (hr : Odd r)
    {A B : ArithmeticFunction ℝ} (ha : R3Increasing A) (hb : R3Cofactor L B 2) :
    |apCentered L r (B * r3Long565 H A)| ≤
      4 * (H:ℝ)^(434/1000 : ℝ) * (1+Real.log H)^5 := by
  have hlog := Real.log_natCast_nonneg H
  by_cases hc : L.Coprime r
  · have h := r3_typeI_pointwise565 hL hr hc hpos (long_increasing565 H ha) hb
    rw [long_stable565 hle] at h
    have he : apCentered L r (B * r3Long565 H A) = hbCentered L r (B * r3Long565 H A) := by
      simp only [apCentered,hbCentered,apKernel,ite_eq_left hc]
    rw [he]
    refine h.trans ?_
    have hlog' := Real.log_natCast_nonneg L
    have hcast : (L:ℝ) ≤ H := Nat.cast_le.mpr hle
    have hlogle := Real.log_le_log (Nat.cast_pos.mpr hpos) hcast
    gcongr
  · simp [apCentered,apKernel,hc]
    positivity

lemma short_cofactor565 (H L : ℕ) : R3Cofactor L (r3Pair565 H * r3M H) 2 := by
  apply r3_cofactor_mul
  apply r3_cofactor_mul
  intro n _ hn
  rw [pow_zero,mul_one]
  change |if n ≤ r3Cut565 H then log n else 0| ≤ _
  split
  · rw [abs_of_nonneg (show 0 ≤ log n by rw [log_apply];exact Real.log_natCast_nonneg _)]
    exact (r3_log_increasing.1 hn).trans (r3_log_increasing.2 L)
  · rw [abs_zero]
    exact add_nonneg zero_le_one (Real.log_natCast_nonneg L)

end FIGold
end

end

section

/-!
Moving residue estimates at exponent .565.
Adapted from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates, Apache-2.0.
The weight, support and norm conventions are the original ones.
-/

noncomputable section
namespace FIGold
open Finset Filter Goldbach.Dyadic2k.HighModulus
open private FIGold.mask_pair from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
open private FIGold.moveModuli from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
open private FIGold.moveModuli_sub from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
open private FIGold.move_average_eq from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
open private FIGold.move_form_rows from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
open private FIGold.short_mask from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
open private FIGold.trimLoss from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
open private FIGold.trimModuli from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
open private FIGold.trimModuli_sub from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
open private FIGold.trimPairs from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
open private FIGold.trim_diff from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
open private FIGold.trim_log_loss from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
open private FIGold.trim_mask from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
open private FIGold.trim_pair_mem from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
open private FIGold.trim_pair_support from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates

theorem short_bdh565 (h : DirichletGRH) (K B A : ℕ) (hK : 0 < K)
    {η : ℝ} (hη : 0 < η) :
    R4Available565 (fun H N a => ∀ L : ℕ, 0 < L → L ≤ H →
      R4BDHAt H N K B A η (fun n => (trim L a n : ℂ))) := by
  let T := r4BdhCut B A
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [r4_short_sw565.{0} h T 3 T, hlog.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop (3 * (K : ℝ)),
    hlog.eventually_ge_atTop (2 * ((K : ℝ)^2 + 4 * (1 + (2 * Real.pi)^2))),
    ht.eventually ((tendsto_rpow_atTop hη).eventually_ge_atTop (K : ℝ)),
    ht.eventually (abl_eventually_logPower_mul_le_rpow T (C := 1) (by norm_num) hη)]
    with H hsw hl hk hc hk' ht'
  intro d P p t j hg g hf L hL hLH
  have hn : 4 ≤ r3N H P p t := hg.box.short.size
  have hh := hg.ranges.2
  have hkind : ∀ i ∈ t, R4Kind (g i) := fun i _ => hf i
  have hw := FIGold.short_mask (hsw (Fin d) P univ t p j hg g hkind) hL hLH
  rw [FIGold.trim_mask]
  refine hw.bdh (by omega) (by omega) hK ?_ hl hk hc hk' (by simpa only [one_mul] using ht')
  intro r
  rw [FIGold.mask_pair]
  exact hg.short_energy hl hkind (r * L)

theorem short_available565 (h : DirichletGRH) (J a : ℕ) : R4Available565 (shortBudget J a) :=
  short_bdh565 h 8 (2 * J + 2) (r4ZeroBudget J a) (by decide)
    (by norm_num : (0 : ℝ) < 1 / 1000000)

theorem move_replacement565 (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
    ∀ P M N Q D R : ℕ, ∀ (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → Inside L B A → R4Scale565 H (r4X H N) Q D R →
      R4Gamma J Q D H γ → R4Lambda J D R H ell →
      ‖moveAverage H L M N Q D R B A γ ell - moveForm H L Q D R γ ell (r4Rect L M N B A)‖ ≤
        ((H:ℝ)/(Real.log H)^a)/2 := by
  classical
  have h := r4_average (δ := 4/1000000) (B := 1) (C := 1) (ε := 1/2)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (J+J+J) 11 11 a
  filter_upwards [r4_moduli_mem565,tendsto_natCast_atTop_atTop.eventually h,eventually_gt_atTop 0]
    with H hm ha hh L _ _ hL P M N Q D R B A γ ell hp hi hs hg he
  rw [FIGold.move_form_rows hi,FIGold.move_average_eq hi]
  have hl := Real.log_natCast_nonneg H
  by_cases hu : Real.log N / Real.log H < 4399/10000
  · simp [r4Aux,hu]
    positivity
  · have hT := hm _ Q D R hs
    have hsub := FIGold.moveModuli_sub H L Q D R
    have hML : r4Support L M N ⊆ r4Support H M N := by
      intro p hp'
      obtain ⟨hmem, hlt⟩ := mem_filter.mp hp'
      exact mem_filter.mpr ⟨hmem, hlt.trans_le hL⟩
    have hrow (p : ℕ × ℕ) (hp' : p ∈ r4Support L M N) :
        p.1 * p.2 ∈ (Ioc 0 H).erase L :=
      mem_erase.mpr ⟨(mem_filter.mp hp').2.ne, (mem_erase.mp (r4_support_mem (hML hp'))).2⟩
    have he' := ha L H (r4E H) hh hL (by rw [one_mul]) (Nat.le_ceil _)
      (r4Support L M N) (fun _ => FIGold.moveModuli H L Q D R)
      hrow (fun _ _ _ h => hT _ (hsub h)) (r4Weight B A γ ell)
      (fun _ h₁ t h₂ => r4_weight_bound hp hg he (hML h₁) (hsub h₂) (hT t (hsub h₂)))
    rw [r4Aux,ite_eq_right hu]
    rw [show (H:ℝ)/(Real.log H)^a/2 = (1/2:ℝ)*H/(Real.log H)^a by ring]
    exact he'

theorem trim_error565 (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2 ^ k
      ∀ L : ℕ, Even L → H ≤ 2 * L → L ≤ H →
      ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → Inside L B A →
      ∀ Q D R : ℕ, R4Scale565 H (r4X H N) Q D R →
      ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D H γ → R4Lambda J D R H ell → RightUnits L ell →
      ‖moveForm H L Q D R γ ell (r4Rect L M N B A) -
        moveForm H L Q D R γ ell (r4Rect L M N B (trim L A))‖ ≤ (H : ℝ) / (Real.log H) ^ a := by
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ht)
  filter_upwards [ht.eventually r4_moduli_mem565, hlog.eventually_ge_atTop 8,
    ht.eventually (moveRare_card (1 + 11 * 2 + 2 * FIGold.trimLoss J + a * 2))]
    with k hmod hlog hrare
  classical
  intro H L _ hH hLH M N B A hp hi Q D R hs γ ell hγ he _
  have hH0 : 0 < H := by unfold H; positivity
  have hL0 : 0 < L := by change H ≤ 2 * L at hH; omega
  let I := (moveRare H L H).erase L
  have hI : I ⊆ (Ioc 0 H).erase L :=
    erase_subset_erase _ (filter_subset _ _)
  have hiCard : (I.card : ℝ) ≤ (H : ℝ) / (Real.log H) ^ (1 + 11 * 2 + 2 * FIGold.trimLoss J + a * 2) :=
    (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans (hrare L H hL0 hLH)
  have hT (t) (ht : t ∈ FIGold.trimModuli H L Q D R) : ablTripleModulus t ∈ Ioc 0 H :=
    hmod _ _ _ _ hs t (FIGold.trimModuli_sub _ _ _ _ _ ht)
  have hbound := abl_dispersion_absolute_mass_sq_le_of_product_set hLH hH0 I hI
    (FIGold.trimPairs L M N A) (fun _ => FIGold.trimModuli H L Q D R)
    (fun _ hm => FIGold.trim_pair_mem hp hLH hm) (fun _ _ => hT) (r4Weight B A γ ell)
    (by positivity : 0 ≤ 1 * (Real.log H) ^ 11)
    (fun _ hm t hn => r4_weight_bound hp hγ he (FIGold.trim_pair_support hLH hm)
      (FIGold.trimModuli_sub _ _ _ _ _ hn) (hT t hn))
  rw [FIGold.trim_diff _ _ _ _ _ _ _ _ _ hi]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun p _ => norm_sum_le _ _)).trans ?_)
  exact FIGold.trim_log_loss (W := FIGold.trimLoss J) (Nat.cast_nonneg H) hlog (Nat.cast_nonneg I.card) hiCard hbound

end FIGold
end

end

section

section

/-!
Moving-residue variance for the lower sieve.

Adapted from FouvryIwaniec1983GoldbachUpperBound34over9, MoveCosts,
MoveBad, MoveMixed, MovePP, MoveExpansion and MoveFinish, upstream
revision 1ae6af015bac9668a93db12a399c1744c0722838, Apache-2.0.
These use logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 011-019.
Here the modulus level is 565/1000. A pair of independent right
weights and the admissible factor ranges are retained through trimming,
variance, and Poisson expansion up to the nonzero-frequency estimate.
-/

noncomputable section
namespace WangS1
open FIGold Finset Filter Goldbach.Dyadic2k.HighModulus

def AdaptedBound565 (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℕ → ℂ) → ℝ) : Prop :=
  ∀ J P a : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
    ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
    ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → ShortUnits L A →
    ∀ Q D R : ℕ, R4Scale565 H (r4X H N) Q D R →
    (R:ℝ) ≤ (H:ℝ)^(level565-r4X H N) →
    ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell → RightUnits L ell →
    RightShape565 H J D R (Real.log N / Real.log H) ell →
    f H L M N Q D R A ell ≤ r4V0 H M N Q D a

def MixedMoveAt565 (J P a k L : ℕ) (Good : R4Condition) : Prop :=
  let H : ℕ := 2^k
  ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → Inside L B A → Good H N A →
    ∀ Q D R : ℕ, R4Scale565 H (r4X H N) Q D R →
    (R:ℝ) ≤ (H:ℝ)^(level565-r4X H N) →
    ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D H γ → R4Lambda J D R H ell → RightUnits L ell →
    RightShape565 H J D R (Real.log N / Real.log H) ell →
    ‖moveForm H L Q D R γ ell (r4Rect L M N B A)‖ ≤ (H:ℝ)/(Real.log H)^a

def MixedMove565 : Prop :=
  DirichletGRH → ∀ J P a : ℕ, ∃ Good : R4Condition,
    R4Available565 Good ∧ ∀ᶠ k : ℕ in atTop,
      ∀ L : ℕ, Even L → 2^k ≤ 2*L → L ≤ 2^k → MixedMoveAt565 J P a k L Good

open FIGold.Bad in
theorem adjusted_bad_s565 : AdaptedBound565 badSCost := by
  intro J P a
  let b := P+8+r5BadSPow J
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (r5_bad_scale565 (b+(a+1))),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop 384]
      with k hu hl H L _ _ hLH M N B A hp hA Q D R hs _ ell hℓ hell _
  have h := hu P M N Q D R B A hp hs
  have hQ := h.hQ
  have hD := h.hD
  have hL : 0 < Real.log H := zero_lt_two.trans_le h.hL
  have hL' : 384 ≤ Real.log H := hl
  refine (bad_s_sum h hp hA hell hLH hℓ ((by norm_num : (6:ℝ) ≤ 384).trans hL')).trans
    (le_trans (le_of_eq ?_) (r5_pay (H := H) M N Q D a hL' hL))
  change 384*((M:ℝ)*N^2/((Q:ℝ)*D))*(Real.log H)^b*((Real.log H)^(b+(a+1)))⁻¹ =
    384*((M:ℝ)*N^2/((Q:ℝ)*D*(Real.log H)^(a+1)))
  rw [pow_add (Real.log H) b (a+1)]
  field_simp

theorem adjusted_bad565 : AdaptedBound565 badCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [adjusted_bad_s565 J P (a+1),r5_bad_z_bound565 J P (a+1),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop 2]
      with k hs hz hl H L hE hL hLH M N B A hp hA Q D R h hR ell he hell hshape
  have hl' : 2 ≤ Real.log H := hl
  refine (Bad.bad_cost_split _ _ _ _ _ _ _ _ _).trans
    ((add_le_add (hs L hE hL hLH M N B A hp hA Q D R h hR ell he hell hshape)
      (hz M N B A hp Q D R h ell he)).trans ?_)
  rw [← two_mul]
  exact r5_pay M N Q D a hl' (by linarith)

private theorem move_mix_band {L Q : ℕ} (hev : Even L) (h : (qBand L Q).Nonempty) :
    qBand L Q = (Ico Q (2*Q)).filter (fun q => q.Coprime L) := by
  have h' : (r4Band Q).Nonempty := h.mono (filter_subset _ _)
  rw [qBand,r5_band_eq h']
  ext q
  rw [mem_filter,mem_filter,mem_filter]
  refine ⟨fun hq => ⟨hq.1.1,hq.2.symm⟩,?_⟩
  intro hq
  have ho : Odd q := Nat.coprime_two_right.mp
    (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp hev) hq.2)
  exact ⟨⟨hq.1,ho⟩,hq.2.symm⟩

private def moveMixMask (L M d e : ℕ) (A : ℕ → ℝ) (q : ℕ) (x y : ℕ × ℕ) :=
  if A x.1 = 0 then 0 else r5MaskMix L M x.1 d x.2 (L*e*y.1) q

private theorem move_ite_sum (p : Prop) [Decidable p] (V : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℂ) :
    (if p then ∑ x ∈ V, f x else 0) = ∑ x ∈ V, if p then f x else 0 := by
  split <;> simp_all

private theorem move_mix_enlarge (H L M N R q d e : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    (if q.Coprime L then
      r5Pairs H N R q d e A ell (fun x _ => r5Mixed L M (q*d) x) else 0) =
    r5Pairs H N R 1 d e A ell (moveMixMask L M d e A q) := by
  let V := r4ZeroCoords H N R 1 d e
  have hV : r4ZeroCoords H N R q d e =
      V.filter (fun x => q.Coprime e ∧ q.Coprime x.1) := by
    ext x
    simp only [V,r4ZeroCoords,mem_filter,one_mul,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,
      Nat.coprime_comm (n := x.1) (m := q)]
    tauto
  unfold r5Pairs
  rw [hV]
  simp only [sum_filter]
  simp only [move_ite_sum]
  refine sum_congr rfl fun x hxV => ?_
  refine sum_congr rfl fun y _ => ?_
  have hh : q.Coprime (L*e*y.1) ∧ (q*d*x.2).Coprime x.1 ↔
      (q.Coprime L ∧ q.Coprime e ∧ q.Coprime x.1 ∧ q.Coprime y.1) ∧ (d*x.2).Coprime x.1 := by
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
    tauto
  have hx : (d*x.2).Coprime x.1 := by
    have ht := (mem_filter.mp (show x ∈ V from hxV)).2.2.2
    rw [one_mul] at ht
    exact ht.symm
  unfold moveMixMask r5MaskMix
  by_cases ha : A x.1 = 0
  · simp [ha,r4ZeroTerm]
  · rw [ite_eq_right ha]
    by_cases h : q.Coprime (L*e*y.1) ∧ (q*d*x.2).Coprime x.1
    · obtain ⟨ho,he,hn,hb⟩ := (hh.mp h).1
      rw [ite_eq_left ho,ite_eq_left ⟨he,hn⟩,ite_eq_left ⟨he,hb⟩,ite_eq_left h]
    · rw [ite_eq_right h,mul_zero,ite_self]
      split
      · rename_i ho
        split
        · rename_i hn
          exact ite_eq_right (fun hb => h (hh.mpr ⟨⟨ho,hn.1,hn.2,hb.2⟩,hx⟩))
        · rfl
      · rfl

private def moveMixFull (L M Q d e : ℕ) (A : ℕ → ℝ) (x y : ℕ × ℕ) :=
  ∑ q ∈ Ico Q (2*Q), moveMixMask L M d e A q x y

private theorem move_mix_pairs (H L M N Q R d e : ℕ) (hev : Even L)
    (h : (qBand L Q).Nonempty) (A : ℕ → ℝ)
    (ell : ℕ → ℕ → ℂ) :
    (∑ q ∈ qBand L Q, r5Pairs H N R q d e A ell (fun x _ => r5Mixed L M (q*d) x)) =
    r5Pairs H N R 1 d e A ell (moveMixFull L M Q d e A) := by
  rw [move_mix_band hev h,sum_filter]
  simp_rw [move_mix_enlarge]
  unfold r5Pairs moveMixFull
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  split <;> simp [mul_sum]

private theorem move_mix_sum (H L M N Q D R : ℕ) (hev : Even L)
    (h : (qBand L Q).Nonempty) (A : ℕ → ℝ)
    (ell : ℕ → ℕ → ℂ) :
    mixedCost H L M N Q D R A ell =
    ∑ d ∈ dBand H L D, ∑ e ∈ r4Aux H N,
      (r5Pairs H N R 1 d e A ell (moveMixFull L M Q d e A)).re := by
  unfold mixedCost moveSum
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← move_mix_pairs H L M N Q R d e hev h A ell,Complex.re_sum]
  refine sum_congr rfl fun q _ => ?_
  split
  · rfl
  · rename_i hn
    rw [r5_pairs_aux_zero hn,Complex.zero_re]

/-- The Fourier seminorm is monotone as the shift increases from L to H. -/
private theorem move_profile_le {H L M n : ℕ} (hH : L ≤ H) :
    r5C r5Fourier ((L:ℝ)/((M:ℝ)*n)) ≤ r5C r5Fourier ((H:ℝ)/((M:ℝ)*n)) := by
  unfold r5C
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (apply_nonneg _ _))
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hH) (by positivity)

private theorem move_mix_mask_bound {H L P M N Q D R d e : ℕ} {A B : ℕ → ℝ}
    {x y : ℕ × ℕ} {U : ℝ}
    (hp : R4Physical H P M N B A) (h : R5MixScale565 H M N Q D R U)
    (hL : 0 < L) (hH : L ≤ H) (hLn : L.Coprime x.1) (hLd : L.Coprime d)
    (hd : d ∈ r4Ds H D) (he : e ∈ r4Aux H N)
    (hx : x ∈ r4ZeroCoords H N R 1 d e) (hy : y ∈ r4ZeroCoords H N R 1 d e) :
    ‖∑ q ∈ Ico Q (2*Q), r5MaskMix L M x.1 d x.2 (L*e*y.1) q‖ ≤
      (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*U) := by
  have hm := hp.short.trans hp.order
  have hm₀ : 0 < M := by omega
  have hmH := (Nat.le_mul_of_pos_right M h.bd.hN).trans hp.upper
  obtain ⟨hn,hr⟩ := mem_product.mp (mem_filter.mp hx).1
  have hn₀ := h.bd.hN.trans (mem_Ioc.mp hn).1
  have hd₀ := (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  have he₀ := r4_aux_pos he
  have heH := ((r4_zero_aux_mem he).2.trans h.aux).trans
    ((show N ≤ 2*N by omega).trans h.bd.hNH)
  have hyv := (mem_product.mp (mem_filter.mp hy).1).1
  have hvH := (mem_Ioc.mp hyv).2.trans h.bd.hNH
  have hv₀ := h.bd.hN.trans (mem_Ioc.mp hyv).1
  have ha₀ : 0 < L*e*y.1 := by positivity
  have haH : L*e*y.1 ≤ H^3 := (Nat.mul_le_mul (Nat.mul_le_mul hH heH) hvH).trans_eq (by ring)
  have hU : 0 < U := lt_of_lt_of_le (by norm_num : (0:ℝ) < 8) h.big
  have hq := h.qhigh.trans (mem_Ioc.mp hn).1.le
  have hmask : ∀ q : ℕ, q.Coprime (L*e*y.1) → L.Coprime (q*d) := by
    intro q hq
    have hqL := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hq).1).1
    exact Nat.coprime_mul_iff_right.mpr ⟨hqL.symm, hLd⟩
  refine (r5_mix_partial_bound (H := L) hm₀ hn₀ h.bd.hQ (r4_zero_r_range hr).1 hd₀
    hLn hmask ha₀ hq 10000
    (fun _ hq => h.x_bound hm₀ hd hr hq) (pow_pos hU 8)
    (show U^8 * U^654 ≤ U^662 by rw [← pow_add])).trans ?_
  refine (add_le_add (r5_mix_tail_num565 H M N Q D R x.2 U h hm₀ hmH hr)
    (le_trans ?_ (r5_mix_freq_num565 H M N Q D R x.1 d (L*e*y.1) U h hm₀ hmH hn hd ha₀ haH))).trans_eq (add_halves _)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) (by positivity)
  have hw := r5_weil_nn x.1 t
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (move_profile_le hH) (by norm_num))
      (sq_nonneg _)) (by unfold r5Prefix; positivity)

private def MoveMixInput : Prop :=
  ∀ P : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
    ∀ L : ℕ, 0 < L → L ≤ H →
    ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → ShortUnits L A →
    ∀ Q D R : ℕ, R4Scale565 H (r4X H N) Q D R →
    ∀ d ∈ dBand H L D, ∀ e ∈ r4Aux H N, ∀ x ∈ r4ZeroCoords H N R 1 d e,
    ∀ y ∈ r4ZeroCoords H N R 1 d e,
      ‖moveMixFull L M Q d e A x y‖ ≤ (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*(H:ℝ)^(1/10000:ℝ))

private theorem move_mix_input : MoveMixInput := by
  intro P
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (r5_mix_scale565 P)]
    with k hh H L hL hH M N B A hp hA Q D R hq d hd e he x hx y hy
  by_cases ha : A x.1 = 0
  · simp only [moveMixFull,moveMixMask,ite_eq_left ha,sum_const_zero,norm_zero]
    positivity
  · simp only [moveMixFull,moveMixMask,ite_eq_right ha]
    exact move_mix_mask_bound hp (hh M N Q D R B A hp hq) hL hH (hA _ ha)
      (mem_filter.mp hd).2 (mem_filter.mp hd).1 he hx hy

private theorem move_mix_total {H L P J M N Q D R : ℕ} {A B : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (hev : Even L) (hp : R4Physical H P M N B A) (hℓ : R4Lambda J D R H ell)
    (h : R5BadScale H N Q D R 0) (hEN : 2*r4ZeroE H N ≤ N)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ d ∈ dBand H L D, ∀ e ∈ r4Aux H N,
      ∀ x ∈ r4ZeroCoords H N R 1 d e, ∀ y ∈ r4ZeroCoords H N R 1 d e,
      ‖moveMixFull L M Q d e A x y‖ ≤ C) :
    mixedCost H L M N Q D R A ell ≤ C*D*N^2*(Real.log H)^r5MixPow J := by
  have hL := Real.log_natCast_nonneg H
  rcases (qBand L Q).eq_empty_or_nonempty with hq|hq
  · simp only [mixedCost,moveSum,hq,sum_empty]
    positivity
  rw [move_mix_sum _ _ _ _ _ _ _ hev hq]
  let G (e : ℕ) := ∑ u ∈ range e, r5RowMass N A e u ^ 2
  let c := (Real.log H)^(2+2*r4ZeroLoss J)
  have hc : 0 ≤ c := by unfold c; positivity
  have hg (e : ℕ) : 0 ≤ G e := sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans (b := C * (c * ∑ d ∈ r4Ds H D, (d.divisors.card:ℝ)^(2*J)) *
      (∑ e ∈ r4Aux H N, G e)) ?_ ?_
  · rw [mul_sum (a := c),mul_sum (a := C),sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Ds H D))
      (fun d _ _ => mul_nonneg (by positivity) (sum_nonneg fun e _ => hg e)))
    refine sum_le_sum fun d hd => ?_
    have hdr := (mem_filter.mp hd).1
    rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    exact (Complex.re_le_norm _).trans
      ((r5_pairs_le (r4_aux_pos he) H N R 1 d A ell _ hC (hf d hd e he)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (r5_lambda_l1_sq hℓ h.hR h.hRH hdr h.hL) hC) (hg e)))
  · have hH : 0 < H := by have := h.hH; omega
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.d_moment J) hc) hC)
      (r5_aux_row_energy hp hH h.hL hEN) (sum_nonneg fun _ _ => hg _)
      (by positivity)).trans_eq ?_
    unfold c r5MixPow
    rw [pow_add (Real.log H) ((2+2*r4ZeroLoss J)+r4EnergyPow J) 530,
      pow_add (Real.log H) (2+2*r4ZeroLoss J) (r4EnergyPow J)]
    ring

theorem adjusted_mix565 : AdaptedBound565 mixedCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [move_mix_input P,ht.eventually (r5_bad_scale565 0),ht.eventually r5_energy_ranges565,
    hn.eventually (abl_eventually_logPower_mul_le_rpow (r5MixPow J+a)
      (C := 1) (η := 1/10000) (by norm_num) (by norm_num))]
      with k hf hb hr hl H L hev hlo hhi M N B A hp hA Q D R hs _ ell hℓ _ _
  have h₀ : R5BadScale H N Q D R 0 := hb P M N Q D R B A hp hs
  have hEN := (hr P M N Q D R B A hp hs).1
  have hQ := hs.qpos
  have hD := hs.dpos
  have hL : 0 < Real.log H := zero_lt_two.trans_le h₀.hL
  change 1 * (Real.log H)^(r5MixPow J+a) ≤ (H:ℝ)^(1/10000:ℝ) at hl
  rw [one_mul,pow_add] at hl
  have hL₀ : 0 < L := by have := h₀.hH; omega
  refine (move_mix_total hev hp hℓ h₀ hEN (by positivity)
    (hf L hL₀ hhi M N B A hp hA Q D R hs)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (mul_le_mul_of_nonneg_left hl (by positivity))) (Nat.cast_nonneg _))
      (sq_nonneg _)) (by positivity)).trans_eq ?_
  unfold r4V0
  field_simp

private theorem pp_total {J H L P M N Q D R : ℕ} {B A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (hp : R4Physical H P M N B A) (hs : R4Scale565 H (r4X H N) Q D R)
    (hℓ : R4Lambda J D R H ell) (hH : 0 < H) (hl : 2 ≤ Real.log H)
    (hrH : 2*R ≤ H) (hEN : 2*r4ZeroE H N ≤ N) (hqd : 4*(Q*D) ≤ H) :
    ppCost H L M N Q D R A ell ≤ (N:ℝ)^2/((Q:ℝ)*D)*(Real.log H)^r5PPPow J := by
  let f (q d : ℕ) := ((q*d).divisors.card:ℝ)^(2*J+3) / ((Q:ℝ)*D)^2
  let g (e : ℕ) := ∑ u ∈ range e, r5RowMass N A e u ^ 2
  let c := (Real.log H)^(2+2*r4ZeroLoss J)
  have hM : 0 < M := by have := hp.short; have := hp.order; omega
  have hY := Nat.mul_pos hs.qpos hs.dpos
  have h₀ := Real.log_natCast_nonneg H
  have hc : 0 ≤ c := by unfold c; positivity
  have hf (q d : ℕ) : 0 ≤ f q d := by unfold f; positivity
  have hg (e : ℕ) : 0 ≤ g e := sum_nonneg (fun _ _ => sq_nonneg _)
  refine le_trans (b := (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D, f q d) *
    (c * ∑ e ∈ r4Aux H N, g e)) ?_ ?_
  · rw [ppCost,moveSum,sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Band Q))
      (fun q _ _ => mul_nonneg (sum_nonneg fun d _ => hf q d)
        (mul_nonneg hc (sum_nonneg fun e _ => hg e))))
    refine sum_le_sum fun q hq => ?_
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Ds H D))
      (fun d _ _ => mul_nonneg (hf q d) (mul_nonneg hc (sum_nonneg fun e _ => hg e))))
    refine sum_le_sum fun d hd => ?_
    rw [mul_sum (a := c),mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun e => f q d * (c * g e))
      (filter_subset (fun e => (q*d).Coprime e) (r4Aux H N))
      (fun e _ _ => mul_nonneg (hf q d) (mul_nonneg hc (hg e))))
    exact sum_le_sum fun e he => r5_pp_point hℓ hs.rpos hrH hl hM hY
      (mem_filter.mp hq).1 (mem_filter.mp hd).1 (mem_filter.mp he).1
  · refine (mul_le_mul (r5_pp_mod J hs.qpos hs.dpos hqd hl)
      (mul_le_mul_of_nonneg_left (r5_aux_row_energy hp hH hl hEN) hc)
      (mul_nonneg hc (sum_nonneg fun _ _ => hg _)) (by positivity)).trans_eq ?_
    unfold c r5PPPow
    rw [pow_add (Real.log H) ((1+r4EnergyPow (J+2))+(2+2*r4ZeroLoss J)) 530,
      pow_add (Real.log H) (1+r4EnergyPow (J+2)) (2+2*r4ZeroLoss J)]
    ring

theorem adjusted_pp565 : AdaptedBound565 ppCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually r5_energy_ranges565,ht.eventually r4_zero_scales565,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 2,ht.eventually_gt_atTop 0,
    hn.eventually (abl_eventually_logPower_mul_le_rpow (r5PPPow J+a)
      (C := 1) (η := 1/1000000) (by norm_num) (by norm_num))] with k h₁ h₂ h₃ h₄ h₅
  intro H
  change 0 < H at h₄
  change 2 ≤ Real.log H at h₃
  change 1 * (Real.log H)^(r5PPPow J+a) ≤ (H:ℝ)^(1/1000000:ℝ) at h₅
  intro L _ _ _ M N B A hp _ Q D R hs _ ell hℓ _ _
  obtain ⟨hEN,hqd⟩ := h₁ P M N Q D R B A hp hs
  obtain ⟨hu,hrH⟩ := h₂ N Q D R (by have := hp.short; omega) hp.exponent hs
  refine (pp_total (L := L) hp hs hℓ h₄ h₃ hrH hEN hqd).trans ?_
  have hy : 1 ≤ ((Q*D*r4ZeroE H N:ℕ):ℝ) :=
    by exact_mod_cast Nat.mul_pos (Nat.mul_pos hs.qpos hs.dpos) (r4_zero_e_pos h₄ N)
  have hq := hs.qpos
  have hd := hs.dpos
  have hL : 0 < Real.log H := by linarith
  rw [one_mul,pow_add (Real.log H)] at h₅
  have hm : (Real.log H)^r5PPPow J * (Real.log H)^a ≤ (M:ℝ) :=
    h₅.trans ((le_mul_of_one_le_left (by positivity) hy).trans
      (hu.trans (by exact_mod_cast hp.order)))
  change _ ≤ (M:ℝ)*N^2/((Q:ℝ)*D*(Real.log H)^a)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (b := ((Real.log H)^r5PPPow J * (Real.log H)^a) * N^2) ?_
    (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  exact le_of_eq (by field_simp)

theorem adjusted_sum565 (hj : AdaptedBound565 goodCost) (hb : AdaptedBound565 badCost)
    (hm : AdaptedBound565 mixedCost) (hp : AdaptedBound565 ppCost) : AdaptedBound565 moveRemainder := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hj J P (a+1),hb J P (a+1),hm J P (a+1),hp J P (a+1),
    hlog.eventually_ge_atTop 5] with k h₁ h₂ h₃ h₄ hl
  dsimp only
  intro L hL hH hLH M N B A hw hA Q D R hs hr ell he hright hshape
  have hl' : 5 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  have ht' := r5_pay M N Q D a hl' (by linarith)
  rw [move_expansion _ _ _ _ _ _ _ _ _ hright]
  linarith only [h₁ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright hshape,
    h₂ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright hshape,
    h₃ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright hshape,
    h₄ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright hshape, ht']

theorem adjusted_variance565 (h : AdaptedBound565 moveRemainder) (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
      ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → shortBudget J (a+1) H N A →
      ∀ Q D R : ℕ, R4Scale565 H (r4X H N) Q D R →
      (R:ℝ) ≤ (H:ℝ)^(level565-r4X H N) →
      ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell → RightUnits L ell →
    RightShape565 H J D R (Real.log N / Real.log H) ell →
      moveVariance H L M N Q D R (trim L A) ell ≤ r4V0 H M N Q D a := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [h J P (a+1), ht.eventually (r5_replacement565 J (a+1)),
    ht.eventually r4_zero_sum565,hlog.eventually_ge_atTop (4+2*r5Integral)] with k hb he hz hl
  dsimp only
  intro L hL hlo hup M N B A hp ha Q D R hs hr ell hℓ hu' hshape
  let H : ℕ := 2^k
  have hI := r5_integral_nonneg
  have hf := trim_physical hp L
  have hpos : 0 < L := by
    have : 0 < (2 : ℕ)^k := by positivity
    omega
  have hu := hb L hL hlo hup M N B (trim L A) hf (trim_units L A) Q D R hs hr ell hℓ hu' hshape
  unfold moveRemainder at hu
  have hm := move_smooth H L M N Q D R (trim L A) ell
  have hv := he _ _ _ _ _ _ _ _ _ hf hs hℓ
  have h₀ := (move_zero_main_le H L N Q D R ell (fun n => (trim L A n : ℂ))).trans
    (hz J (a+1) P M N Q D R B A hp hs ell hℓ _ (ha L hpos hup))
  have h₁ : r5Integral * M * moveZeroMain H L N Q D R ell (fun n => (trim L A n:ℂ)) ≤
      r5Integral * r4V0 H M N Q D (a+1) := by
    exact (mul_le_mul_of_nonneg_left h₀ (show 0 ≤ r5Integral * M by positivity)).trans_eq
      (by unfold r4V0; ring)
  have hl' : 4+2*r5Integral ≤ Real.log H := hl
  have ht' := r5_pay M N Q D a hl' (by linarith)
  refine (move_split _ _ _ _ _ _ _ _ _).trans ?_
  unfold H at *
  linarith only [hu,hm,hv,h₁,ht']

theorem adjusted_remainder565 (h : AdaptedBound565 moveRemainder) : MixedMove565 := by
  intro hgrh J P a
  let b := r4CostPow J+2*(a+1)+2
  refine ⟨shortBudget J (b+1),short_available565 hgrh J (b+1),?_⟩
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [adjusted_variance565 h J P b,ht.eventually (r4_outer_bound565 J),
    ht.eventually (move_replacement565 J (a+1)),trim_error565 J P (a+1),
    hlog.eventually_ge_atTop 2] with k hv hc he htrim hl
  intro L hL hlo hup
  dsimp only [MixedMoveAt565]
  intro M N B A hp hi ha Q D R hs hr γ ell hg hℓ hu hshape
  have hf := trim_physical hp L
  have hl' : 2 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  have hl₀ : 0 < Real.log ((2^k:ℕ):ℝ) := by linarith
  have hq := hs.qpos
  have hd := hs.dpos
  have h₁ : ‖moveAverage (2^k) L M N Q D R B (trim L A) γ ell‖ ≤
      (((2^k:ℕ):ℝ) / (Real.log ((2^k:ℕ):ℝ))^(a+1))/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (move_cauchy _ _ _ _ _ _ _ _ _ _ _).trans ?_
    refine (mul_le_mul (hc P M N Q D R B A γ hp hs hg)
      (hv L hL hlo hup M N B A hp ha Q D R hs hr ell hℓ hu hshape)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
    exact r4_absorb (by positivity) (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast hp.upper) hl' _ _
  have h₂ := he L hL hlo hup P M N Q D R B (trim L A) γ ell hf (trim_inside hi) hs hg hℓ
  have h₃ := norm_sub_le (moveAverage (2^k) L M N Q D R B (trim L A) γ ell)
    (moveAverage (2^k) L M N Q D R B (trim L A) γ ell -
      moveForm (2^k) L Q D R γ ell (r4Rect L M N B (trim L A)))
  rw [sub_sub_cancel] at h₃
  have h₄ := h₃.trans ((add_le_add h₁ h₂).trans_eq (add_halves _))
  have h₅ := htrim L hL hlo hup M N B A hp hi Q D R hs γ ell hg hℓ hu
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₅ h₄).trans ?_)
  rw [← two_mul, pow_succ (Real.log _) a]
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  convert mul_le_mul_of_nonneg_right hl'
    (show 0 ≤ ((2^k:ℕ):ℝ) * (Real.log ((2^k:ℕ):ℝ))^a by positivity) using 1 <;> ring

theorem adjusted_move565 (hj : AdaptedBound565 goodCost) : MixedMove565 :=
  adjusted_remainder565 (adjusted_sum565 hj adjusted_bad565 adjusted_mix565 adjusted_pp565)

end WangS1

end
end

section

/-!
Independent right factors in the moving residue argument.
Adapted from the modules BlockCommonDefs and APRect of
FouvryIwaniec1983GoldbachUpperBound34over9 and the dyadic closure by
logtrusoul (Apache-2.0, project revision 1ae6af01).
The bound uses the shorter variable's exponent. The dyadic shape
is kept throughout, including after imposing coprimality.
-/

noncomputable section
namespace WangS1
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open private FIGold.Rect.form_eq from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.Rect.mask_weight from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.Rect.mask_units from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
def BlockTest565 (J k L : ℕ) (x : ℝ) (F : ArithmeticFunction ℝ) (C : ℝ) : Prop :=
  ∀ α β : ℕ → ℝ, APFactor565 J k x α β →
    Bins565 (2^k) J x β →
    ‖hbTest (r4Pairs565 k) (r3S (2^k)) (r3T (2^k))
       (fun r => apCentered L r F) α (r3SmallBeta (2^k) β) 1 1‖ ≤ C

def BlockCommonAt565 (J P A k L : ℕ) : Prop :=
  let H : ℕ := 2^k
  ∀ d : ℕ, d = 2 ∨ d = 4 → ∀ (p : Fin d → ℕ × ℕ) (t : Finset (Fin d)) (j : Fin d),
    R3Grouping565 H P univ p t j →
    (1 + r3Rho H (P+2)) ^ (2 * (univ : Finset (Fin d)).card) *
      (∏ i ∈ univ, r3Size H (P+2) (p i)) < L →
    ∀ (f g : Fin d → ℕ → ℝ), (∀ i, R4Kind (f i)) → (∀ i, R4Kind (g i)) →
    BlockTest565 J k L (Real.log (r3N H P p t) / Real.log H)
      (r3LongSide H (P+2) p univ t f g * r3ShortSide H (P+2) p t g)
      (((H:ℝ)/(Real.log H)^A)/2)

def BlockCommon565 : Prop :=
  DirichletGRH → ∀ J P A : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k → BlockCommonAt565 J P A k L


private lemma sum_blocks {J k : ℕ} {x C : ℝ} {piece : ℕ → ℝ} (hc : 0 ≤ C)
    (h : ∀ Q D R : ℕ, R4Scale565 (2^k) (hbSplit x) Q D R →
      (R : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ span565 x →
      ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D (2^k) γ → R4Lambda J D R (2^k) ell →
        (∀ L : ℕ, RightShape565 (2^k) J D R x
          (fun d r => if L.Coprime r then ell d r else 0)) →
        ‖r4Form (2^k) Q D R γ ell piece‖ ≤ C)
    (α β : ℕ → ℝ) (hf : APFactor565 J k x α β) (hb : Bins565 (2^k) J x β) :
    ‖hbTest (r4Pairs565 k) (r3S (2^k)) (r3T (2^k)) piece α (r3SmallBeta (2^k) β) 1 1‖ ≤
      ((k:ℝ)+1)^3 * C := by
  have hone (n : ℕ) : ‖(1 : ℕ → ℂ) n‖ ≤ 1 := by simp
  rw [r4_split565]
  refine (norm_sum_le _ _).trans ?_
  have hh (t : ℕ × ℕ × ℕ) (_ : t ∈ r4Tags k) : ‖r4Sum565 k t piece α β 1 1‖ ≤ C := by
    rcases t with ⟨Q,D,R⟩
    by_cases hn : r4Sum565 k (Q,D,R) piece α β 1 1 = 0
    · rwa [hn, norm_zero]
    have hs := r4_scale_of_ne565 (ordinary_factor565 hf) hn
    obtain ⟨h₁, h₂⟩ := r4_coefficients565 (D := D) (R := R) (ordinary_factor565 hf) hone hone
    rw [r4_form_eq565 (ordinary_factor565 hf) hs]
    obtain ⟨hbox,hR⟩ := box_of_nonzero565 hb hn
    exact h Q D R hs hR _ _ (fun q _ d _ => h₁ q d) h₂ (fun L => hbox.right L)
  apply (sum_le_sum hh).trans
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast r4_card_tags k) hc

private lemma collect (J A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (L : ℕ) (x : ℝ) (F : ArithmeticFunction ℝ),
      (∀ Q D R : ℕ, R4Scale565 (2^k) (hbSplit x) Q D R →
        (R : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ span565 x →
        ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D (2^k) γ → R4Lambda J D R (2^k) ell →
        (∀ Z : ℕ, RightShape565 (2^k) J D R x (fun d r => if Z.Coprime r then ell d r else 0)) →
        ‖r4Form (2^k) Q D R γ ell (fun h => apCentered L h F)‖ ≤
          ((2^k:ℕ):ℝ) / (Real.log ((2^k:ℕ):ℝ))^(A+4)) →
      BlockTest565 J k L x F ((((2^k:ℕ):ℝ)/(Real.log ((2^k:ℕ):ℝ))^A)/2) := by
  filter_upwards [r4_log_budget A] with k hk L x F hf α β hα hbins
  have := Real.log_natCast_nonneg (2^k)
  exact (sum_blocks (by positivity) hf α β hα hbins).trans hk

theorem common_of_mixed565 (h : MixedMove565) : BlockCommon565 := by
  intro hgrh J P a
  obtain ⟨Good, hgood, hw⟩ := h hgrh J P (a+4)
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hp
  filter_upwards [hw, collect J a, hp.eventually hgood, hp.eventually r4_two_mem,
    hp.eventually_gt_atTop 1, hlog.eventually_ge_atTop 1] with k hw hc hv h₂ hh hl
  intro L heven hlo hhi
  dsimp only [BlockCommonAt565]
  intro d _ p t j hg hcut f g hf hg'
  apply hc
  intro Q D R hs hR γ ell hγ he hbox
  have hphys := hg.physical hh hl hf hg'
  have hi := FIGold.Rect.inside565 hg hh hcut f g
  have hshort := hv d P p t j hg g hg'
  rw [FIGold.Rect.form_eq hlo h₂ hphys hi Q D R γ ell]
  exact hw L heven hlo hhi _ _ _ _ hphys hi hshort Q D R hs hR γ _
    hγ (FIGold.Rect.mask_weight L he) (FIGold.Rect.mask_units L ell) (hbox L)

end WangS1

end
end

end

section

section

/-!
Independent right factors in the moving residue argument.
Adapted from the modules BlockCommon and APDefs of
FouvryIwaniec1983GoldbachUpperBound34over9 and the dyadic closure by
logtrusoul (Apache-2.0, project revision 1ae6af01).
The bound uses the shorter variable's exponent. The dyadic shape
is kept throughout, including after imposing coprimality.
-/

noncomputable section
namespace WangS1
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open private FIGold.ap_groupable from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.ap_sum_pieces from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.ap_mesh_add from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
def BlockSaving565 (F : ℕ → ℕ → ℕ → ℝ) : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∀ c : ℕ → ℝ,
      ((∀ r ∈ highModuli565 k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
        APWindow565 J k c) →
      |weightedError (highModuliAbove565 (49999/100000) k) c (F (2 ^ k) L)| ≤ ε * scale k

def BlockReduced565 (b : ℕ) (B : ℕ → ArithmeticFunction ℝ) : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∃ f : ℕ → ℝ, APValid (2^k) L (r3Power J b) b (B (2^k)) f ∧
      ∀ c : ℕ → ℝ, APWindow565 J k c →
        |weightedError (highModuliAbove565 (49999/100000) k) c (apSum L f)| ≤ ε * scale k


def CellTest565 (J k : ℕ) (G : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ ν : ℝ, 333/1000 ≤ ν ∧ ν ≤ 1/2 ∧
    ∀ α β : ℕ → ℝ, APFactor565 J k ν α β → Bins565 (2^k) J ν β →
      ‖hbTest (r4Pairs565 k) (r3S (2^k)) (r3T (2^k)) G α (r3SmallBeta (2^k) β) 1 1‖ ≤ C

variable {α : Type}

def BlockLocal565 (b d : ℕ) (X : ℕ → ℕ → R3Tiles α) : Prop :=
  DirichletGRH → ∀ J : ℕ, ∀ᶠ k : ℕ in atTop,
    let H : ℕ := 2^k
    let P := r3Power J b
    let x := X H (P+2)
    ∀ L : ℕ, Even L → H ≤ 2 * L → L ≤ H →
    ∀ i ∈ apKeep H L P d x, (∃ n ∈ (Ico 1 L).filter Odd, x.wt i n ≠ 0) →
      CellTest565 J k (fun r => apCentered L r (x.wt i))
        ((H:ℝ)/(Real.log H)^r3TestLoss J b d)

theorem reduced_local565 {b d : ℕ} {B : ℕ → ArithmeticFunction ℝ}
    {X : ℕ → ℕ → R3Tiles α} (hd : d ≤ 8)
    (hc : ∀ {H : ℕ}, 1 < H → ∀ W : ℕ, R3Cover565 H W b d (Real.log H) (B H) (X H W))
    (hcount : ∀ H W : ℕ, (X H W).cells.card ≤ (r3Count H W)^d)
    (ht : BlockLocal565 b d X) : BlockReduced565 b B := by
  classical
  intro hg J ε he
  let P := r3Power J b
  let A := r3TestLoss J b d
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hp
  filter_upwards [ht hg J,r3_beta_budget_explicit565 J (r3GridLoss J b d) he,
    hp.eventually (r3_grid_width P),hp.eventually (r3_walls_card565 P),hp.eventually_gt_atTop 1,
    hlog.eventually_ge_atTop 3] with k htest hsum hwidth hw hH hl L heL hHL hLH
  let H := (2:ℕ)^k
  let x := X H (P+2)
  let W := Real.log H
  have hl' : 3 ≤ W := hl
  have hl₀ : 0 < W := by linarith
  have hcov := hc hH (P+2)
  refine ⟨apRetained H L P d x, ap_kept_valid565 hLH hcov hd hw hwidth,fun c hsplit => ?_⟩
  let C := (H:ℝ)/W^A
  let G := hbCost565 J k C + (1+(k:ℝ))^J*C
  have hC : 0 ≤ C := by unfold C; positivity
  have hG : 0 ≤ G := add_nonneg (FIGold.ap_cost_pos565 J k hC) (by positivity)
  have hbound (i : α) (hi : i ∈ apKeep H L P d x) :
      |weightedError (highModuliAbove565 (49999/100000) k) c (fun r => apCentered L r (x.wt i))| ≤ G := by
    by_cases hne : ∃ n ∈ (Ico 1 L).filter Odd, x.wt i n ≠ 0
    · obtain ⟨ν,h₁,h₂,htest'⟩ := htest L heL hHL hLH i hi hne
      exact (hsplit ν h₁ h₂ _ C hC htest').trans
        (le_add_of_nonneg_left (FIGold.ap_cost_pos565 J k hC))
    push Not at hne
    have hz (r : ℕ) : apCentered L r (x.wt i) = 0 :=
      sum_eq_zero fun n hn => by rw [hne n hn,zero_mul]
    simpa only [weightedError,hz,mul_zero,sum_const_zero,abs_zero] using hG
  have hcard : ((apKeep H L P d x).card:ℝ) ≤ W^(r3GridLoss J b d) := by
    have hc₁ : (apKeep H L P d x).card ≤ r3Count H (P+2)^d :=
      (card_filter_le _ _).trans (hcount _ _)
    have hc₂ : ((apKeep H L P d x).card:ℝ) ≤ (r3Count H (P+2):ℝ)^d := by exact_mod_cast hc₁
    exact hc₂.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (r3_count_le hl' (P+2)) d).trans_eq
      (pow_mul W (P+2+2) d).symm)
  exact (FIGold.ap_sum_pieces hbound).trans ((mul_le_mul_of_nonneg_right hcard hG).trans hsum)

theorem joint_estimate565 {J k L : ℕ} {ν C : ℝ} {A B F : ArithmeticFunction ℝ}
    (hLH : L ≤ 2 ^ k) (hν : 333/1000 ≤ ν ∧ ν ≤ 1/2)
    (he : ∀ n ∈ Ioc 0 (2^k), F n = (A + B) n)
    (ha : BlockTest565 J k L ν A (C/2)) (hb : BlockTest565 J k L ν B (C/2)) :
    CellTest565 J k (fun r => apCentered L r F) C := by
  refine ⟨ν,hν.1,hν.2,?_⟩
  intro α β hf hbins
  let T (G : ArithmeticFunction ℝ) := hbTest (r4Pairs565 k) (r3S (2^k)) (r3T (2^k))
    (fun r => apCentered L r G) α (r3SmallBeta (2^k) β) 1 1
  have hsum (r : ℕ) : apCentered L r F = apCentered L r A + apCentered L r B := by
    rw [← FIGold.ap_mesh_add]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp hn).1
    rw [he n (mem_Ioc.mpr ⟨h₁,h₂.le.trans hLH⟩)]
  have hT : T F = T A + T B := by
    simp only [T,hbTest,hsum,mul_add,Complex.ofReal_add,add_mul,sum_add_distrib]
  change ‖T F‖ ≤ C
  rw [hT]
  exact (norm_add_le _ _).trans ((add_le_add (ha α β hf hbins)
    (hb α β hf hbins)).trans_eq (add_halves C))

theorem single_test565 {J P A k L d : ℕ} {p : Fin d → ℕ × ℕ}
    {t : Finset (Fin d)} {j : Fin d}
    (hLH : L ≤ 2 ^ k) (h : BlockCommonAt565 J P A k L) (hd : d = 2 ∨ d = 4)
    (hg : R3Grouping565 (2^k) P univ p t j)
    (hi : (1 + r3Rho (2^k) (P+2)) ^ (2 * (univ : Finset (Fin d)).card) *
      (∏ i ∈ univ, r3Size (2^k) (P+2) (p i)) < L)
    {w : (ℕ → ℝ) → Fin d → ℕ → ℝ}
    (hw : ∀ {f}, R4Kind f → ∀ i, R4Kind (w f i))
    {F : ArithmeticFunction ℝ}
    (he : R4Eq (2^k) F
      (r4Terms (2^k) (P+2) p (w r3Log) (w r3U) + r4Terms (2^k) (P+2) p (w r3U) (w r3Log))) :
    CellTest565 J k (fun r => apCentered L r F)
      (((2^k:ℕ):ℝ)/(Real.log ((2^k:ℕ):ℝ))^A) := by
  have hl := hw (f := r3Log) (.inr (.inr rfl))
  have hu := hw (f := r3U) (.inl rfl)
  unfold r4Terms at he
  rw [r3_group_eq hg.sub,r3_group_eq hg.sub] at he
  exact joint_estimate565 hLH hg.box.exponent he (h d hd p t j hg hi _ _ hl hu) (h d hd p t j hg hi _ _ hu hl)

theorem two_cells565 (h : BlockCommon565) : BlockLocal565 1 4 r3TwoTiles565 := by
  intro hg J
  let P := r3Power J 1
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J P (r3TestLoss J 1 4),hp.eventually (r3_two_grouping565 P),
    hp.eventually_gt_atTop 1] with k htest hgrp hH
  dsimp only
  intro L heL hHL hLH i hi hn
  obtain ⟨hi', hn'⟩ := FIGold.ap_groupable hLH hi hn
  obtain ⟨t,j,ht⟩ := hgrp i hi' hn'
  have hbase : (∏ a, r3Size (2^k) (P+2) (r3TwoKeys i a)) = (r3TwoTiles565 (2^k) (P+2)).base i := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rfl
  refine single_test565 (w := r4w₂) hLH (htest L heL hHL hLH) (.inl rfl) ht ?_ r4_kind₂
    (r4_two_sep565 hH (mem_filter.mp hi).1)
  rw [hbase, card_univ, Fintype.card_fin]
  exact (mem_filter.mp hi).2.2

theorem four_cells565 (h : BlockCommon565) : BlockLocal565 3 8 r3FourTiles565 := by
  intro hg J
  let P := r3Power J 3
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J P (r3TestLoss J 3 8),hp.eventually (r3_four_grouping565 P),
    hp.eventually_gt_atTop 1] with k htest hgrp hH
  dsimp only
  intro L heL hHL hLH i hi hn
  obtain ⟨hi', hn'⟩ := FIGold.ap_groupable hLH hi hn
  obtain ⟨t,j,ht⟩ := hgrp i hi' hn'
  have hbase : (∏ a, r3Size (2^k) (P+2) (r3FourKeys i a)) = (r3FourTiles565 (2^k) (P+2)).base i := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rw [← mul_assoc]
    rfl
  refine single_test565 (w := r4w₄) hLH (htest L heL hHL hLH) (.inr rfl) ht ?_ r4_kind₄
    (r4_four_sep565 hH (mem_filter.mp hi).1)
  rw [hbase, card_univ, Fintype.card_fin]
  exact (mem_filter.mp hi).2.2

/-- The common bilinear bound suffices for both retained products. -/
theorem reduced_of_blocks565 (hc : BlockCommon565) :
    BlockReduced565 1 r3PairClean565 ∧ BlockReduced565 3 r3QuadClean565 :=
  ⟨reduced_local565 (by decide) r3_two_cover565 r3_two_card565 (two_cells565 hc),
    reduced_local565 (by decide) r3_four_cover565 r3_four_card565 (four_cells565 hc)⟩

end WangS1

end
end

section

/-!
Independent right factors in the moving residue argument.
Adapted from the modules APType, APSparse and APClosure of
FouvryIwaniec1983GoldbachUpperBound34over9 and the dyadic closure by
logtrusoul (Apache-2.0, project revision 1ae6af01).
The bound uses the shorter variable's exponent. The dyadic shape
is kept throughout, including after imposing coprimality.
-/

noncomputable section
namespace WangS1
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open scoped ArithmeticFunction.zeta
open private FIGold.ap_centered_add from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.mass_saving from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.weighted_eq_tuples from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.block_large from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
def WindowHigh565 : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∀ c : ℕ → ℝ,
      (∀ r ∈ highModuli565 k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
        APWindow565 J k c →
      |weightedError (largeMods565 k L) c (progressionError L)| ≤ ε * scale k

theorem window_ap_of_reduced565 {b : ℕ} {A B : ℕ → ArithmeticFunction ℝ}
    (hn : ∀ {H : ℕ}, 0 < H → r3Near H (Real.log H) b (A H) (B H))
    (h : BlockReduced565 b B) : BlockSaving565 (fun H L r => apCentered L r (A H)) := by
  intro hg J ε he
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J _ (half_pos he),ht.eventually (ap_eventually_transfer J b (half_pos he)),
    FIGold.moduli_below_target565] with k hk htr hmod L heven hlo hhi c hc
  obtain ⟨f,hf,hw⟩ := hk L heven hlo hhi
  have hL : 0 < L := by
    have hp : 0 < (2:ℕ)^k := by positivity
    omega
  have h₁ := htr L hL hhi _ c _ _ f (hmod L hlo)
    (fun r hr => hc.1 r ((hb_modulus_ranges565 k).2.2 hr)) (hn (by positivity)) hf
  have h₂ := hw c hc.2
  have hsum := (abs_sub_le (weightedError (highModuliAbove565 (49999/100000) k) c
    (fun r => apCentered L r (A (2^k))))
    (weightedError (highModuliAbove565 (49999/100000) k) c (apSum L f)) 0)
  rw [sub_zero,sub_zero] at hsum
  exact hsum.trans ((add_le_add h₁ h₂).trans_eq (by unfold scale; ring))

private lemma window_ap_long_saving (A : ArithmeticFunction ℝ) (B : ℕ → ArithmeticFunction ℝ)
    (ha : R3Increasing A) (hb : ∀ H L, R3Cofactor L (B H) 2) :
    BlockSaving565 (fun H L r => apCentered L r (B H * r3Long565 H A)) := by
  intro _ J ε he
  filter_upwards [r3_typeI_log_saving565 J 1 he] with k hk L hL hlo hle c hc
  have hpos : 0 < L := by
    have h : 0 < (2:ℕ)^k := by positivity
    omega
  have hs : highModuliAbove565 (49999/100000) k ⊆ oddInterval 0 (hbD565 k) := by
    intro r hr
    obtain ⟨hr,ho⟩ := mem_filter.mp hr
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_le _ |>.trans_lt hl,hu⟩,ho⟩
  have hf : R3Pointwise565 k (fun r => apCentered L r (B (2^k) * r3Long565 (2^k) A)) :=
    fun _ hr => FIGold.type_pointwise565 hL hpos hle hr ha (hb _ _)
  simpa only [pow_one,scale] using hk _ hf _ hs c
    (fun r hr => hc.1 r ((hb_modulus_ranges565 k).2.2 hr))

private lemma window_ap_saving_add {F G K : ℕ → ℕ → ℕ → ℝ}
    (he : ∀ H L r, K H L r = F H L r + G H L r)
    (hf : BlockSaving565 F) (hg : BlockSaving565 G) : BlockSaving565 K := by
  intro h J ε hε
  filter_upwards [hf h J _ (half_pos hε), hg h J _ (half_pos hε)] with k hk hk' L hL hlo hle c hc
  let S := highModuliAbove565 (49999/100000) k
  have he' : weightedError S c (K (2^k) L) =
      weightedError S c (F (2^k) L) + weightedError S c (G (2^k) L) := by
    simp only [weightedError, he, mul_add, sum_add_distrib]
  rw [he']
  exact (abs_add_le _ _).trans ((add_le_add (hk L hL hlo hle c hc)
    (hk' L hL hlo hle c hc)).trans_eq (by ring))

theorem window_ap_pair_long565 (hp : BlockSaving565 (fun H L r => apCentered L r (r3Pair565 H))) :
    BlockSaving565 apPair := by
  refine window_ap_saving_add ?_ hp (window_ap_long_saving log r3M r3_log_increasing
    (fun _ L => r3_moebius_cofactor L _ _))
  intro H L r
  unfold apPair r3Pair565 r3L565 r3M
  rw [← FIGold.ap_centered_add, mul_comm _ (r3Long565 H log), ← add_mul, r3Short_add_long565]

/-- The quadruple has two long cases, separated according to the logarithmic factor. -/
theorem window_ap_quad_long565 (hq : BlockSaving565 (fun H L r => apCentered L r (r3Quad565 H))) :
    BlockSaving565 apQuad := by
  have hl := window_ap_long_saving log (fun H => ((ζ : ArithmeticFunction ℝ) * r3M H) * r3M H)
    r3_log_increasing (fun _ L => r3_triple_cofactor r3_zeta_increasing L _)
  have hz := window_ap_long_saving (ζ : ArithmeticFunction ℝ) (fun H => r3Pair565 H * r3M H)
    r3_zeta_increasing FIGold.short_cofactor565
  refine window_ap_saving_add ?_ hq (window_ap_saving_add (fun _ _ _ => rfl) hl hz)
  intro H L r
  let M := r3M H
  change apCentered L r ((log * M) * ((ζ : ArithmeticFunction ℝ) * M)) = _
  rw [← FIGold.ap_centered_add, ← FIGold.ap_centered_add]
  congr 1
  unfold r3Quad565 r3Pair565 r3L565 r3Z565
  calc
    _ = ((r3Short565 H log + r3Long565 H log) * M) * ((ζ : ArithmeticFunction ℝ) * M) := by
      rw [r3Short_add_long565]
    _ = (r3Short565 H log * M) * ((r3Short565 H (ζ : ArithmeticFunction ℝ) +
        r3Long565 H (ζ : ArithmeticFunction ℝ)) * M) +
        (r3Long565 H log * M) * ((ζ : ArithmeticFunction ℝ) * M) := by
      rw [r3Short_add_long565 H (ζ : ArithmeticFunction ℝ), add_mul, add_mul]
    _ = _ := by dsimp [M]; ring

theorem window_high_of_tuples565 (hp : BlockSaving565 apPair) (hq : BlockSaving565 apQuad) : WindowHigh565 := by
  intro hg J ε hε
  have he : 0 < ε / 5 := by positivity
  filter_upwards [hp hg J _ he, hq hg J _ he, FIGold.mass_saving hg J he, small_error hg J _ he,
    eventually_ge_atTop 4] with k h₂ h₄ hm hlo hk
  intro L hL hl hu c hc
  let H : ℕ := 2 ^ k
  let T := highModuliAbove565 (49999 / 100000) k
  let S := T.filter (fun r => Nat.Coprime L r)
  let R := (largeMods565 k L).filter (fun r => ¬ hbT k < r)
  have hs : S ⊆ Ioc 0 L := by
    intro r hr
    have hI := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hr).1).1
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hI.1, hI.2.trans (FIGold.hbD_le_target565 hk hl)⟩
  have hpair : |weightedError T c (apPair H L)| ≤ ε / 5 * scale k := h₂ L hL hl hu c hc
  have hquad : |weightedError T c (apQuad H L)| ≤ ε / 5 * scale k := h₄ L hL hl hu c hc
  have hmass : |weightedError S c (hbMass L)| ≤ ε / 5 * scale k := by
    have hL₂ : 2 ≤ L := by have := FIGold.block_large hk; omega
    exact hm L hL hL₂ hu S c hs
      (fun r hr => hc.1 r ((hb_modulus_ranges565 k).2.2 (mem_filter.mp hr).1))
  have hlow : |weightedError R c (progressionError L)| ≤ ε / 5 * scale k := by
    refine hlo L hL hl hu R c ?_ ?_
    · intro r hr
      obtain ⟨hlarge, ht⟩ := mem_filter.mp hr
      obtain ⟨hhigh, hcop⟩ := mem_filter.mp hlarge
      obtain ⟨hI, ho⟩ := mem_filter.mp hhigh
      exact ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hI).1, ho, hcop, le_of_not_gt ht⟩
    · exact fun r hr => hc.1 r (mem_filter.mp (mem_filter.mp hr).1).1
  have hdecomp : weightedError (largeMods565 k L) c (progressionError L) =
      weightedError S c (progressionError L) + weightedError R c (progressionError L) := by
    have h := sum_filter_add_sum_filter_not (largeMods565 k L) (fun r => hbT k < r)
      (fun r => c r * progressionError L r)
    rw [FIGold.above_eq565] at h
    exact h.symm
  dsimp only [S] at hdecomp
  rw [FIGold.weighted_eq_tuples hu T c] at hdecomp
  rw [hdecomp, abs_le]
  rw [abs_le] at hpair hquad hmass hlow
  dsimp only [S, H] at hpair hquad hmass
  constructor <;> linarith only [hpair.1, hpair.2, hquad.1, hquad.2, hmass.1, hmass.2,
    hlow.1, hlow.2]


theorem distribution_of_good565 (h : AdaptedBound565 goodCost) : WindowHigh565 := by
  obtain ⟨hp,hq⟩ := reduced_of_blocks565 (common_of_mixed565 (adjusted_move565 h))
  exact window_high_of_tuples565
    (window_ap_pair_long565 (window_ap_of_reduced565 (A := r3Pair565) r3_pair_near565 hp))
    (window_ap_quad_long565 (window_ap_of_reduced565 (A := r3Quad565) r3_quad_near565 hq))
end WangS1

end
end

end
