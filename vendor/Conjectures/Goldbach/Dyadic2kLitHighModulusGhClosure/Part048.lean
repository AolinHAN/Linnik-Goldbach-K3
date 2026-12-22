import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part047


/- Source module R14FluxLinear

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Flux
open Complex Filter MeasureTheory Set R9MS BilateralLocal.Petersson
open scoped ComplexConjugate Topology UpperHalfPlane MatrixGroups Pointwise
noncomputable section

variable {N : ℕ} {s : ℂ} {f g : ℍ → ℂ}

private theorem Ambient.partialD (h : Ambient N s f) (z : ℍ) (a : ℂ) :
    DifferentiableAt ℝ (fun x => fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) x a) (z:ℂ) := by
  have ho := isOpen_lt (continuous_const (y:=(0:ℝ))) Complex.continuous_im
  have hc := (h.smooth.fderiv_of_isOpen (m:=1) ho (by norm_num)).clm_apply
      (contDiffOn_const (c:=a))
  exact (hc.differentiableOn_one (z:ℂ) z.im_pos).differentiableAt (ho.mem_nhds z.im_pos)

set_option maxHeartbeats 1000000 in
private theorem linear (hf : Ambient N s f) (hg : Ambient N s g) (c d : ℂ) (z : ℍ) :
    cuspPositiveLaplacianAt (c • f + d • g) z =
      c * cuspPositiveLaplacianAt f z + d * cuspPositiveLaplacianAt g z := by
  let F := f ∘ UpperHalfPlane.ofComplex
  let G := g ∘ UpperHalfPlane.ofComplex
  let H := (c • f + d • g) ∘ UpperHalfPlane.ofComplex
  have hNear : {x : ℂ | 0 < x.im} ∈ 𝓝 (z : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos
  have hFirst (a : ℂ) : (fun x => fderiv ℝ H x a) =ᶠ[𝓝 (z : ℂ)]
      (fun x => c • fderiv ℝ F x a + d • fderiv ℝ G x a) := by
    filter_upwards [hNear] with x hx
    have ha := (isOpen_lt (continuous_const (y:=(0:ℝ))) Complex.continuous_im).mem_nhds hx
    have hF : DifferentiableAt ℝ F x := (hf.smooth.differentiableOn (by norm_num) x hx).differentiableAt ha
    have hG : DifferentiableAt ℝ G x := (hg.smooth.differentiableOn (by norm_num) x hx).differentiableAt ha
    have hFH := (hF.hasFDerivAt.const_smul c).add (hG.hasFDerivAt.const_smul d)
    have hd : fderiv ℝ H x = c • fderiv ℝ F x + d • fderiv ℝ G x := hFH.fderiv
    rw [hd]
    rfl
  have hSecond (a : ℂ) : fderiv ℝ (fun x => fderiv ℝ H x a) z a =
      c • fderiv ℝ (fun x => fderiv ℝ F x a) z a + d • fderiv ℝ (fun x => fderiv ℝ G x a) z a := by
    rw [(hFirst a).fderiv_eq]
    have hF := (hf.partialD z a).hasFDerivAt
    have hG := (hg.partialD z a).hasFDerivAt
    have hSum : HasFDerivAt (fun x => c • fderiv ℝ F x a + d • fderiv ℝ G x a)
        (c • fderiv ℝ (fun x => fderiv ℝ F x a) z + d • fderiv ℝ (fun x => fderiv ℝ G x a) z) z :=
      (hF.const_smul c).add (hG.const_smul d)
    exact congrArg (fun A : ℂ →L[ℝ] ℂ => A a) hSum.fderiv
  change -(z.im ^ 2) • (fderiv ℝ (fun x => fderiv ℝ H x 1) z 1 + fderiv ℝ (fun x => fderiv ℝ H x I) z I) =
    c * (-(z.im ^ 2) • (fderiv ℝ (fun x => fderiv ℝ F x 1) z 1 + fderiv ℝ (fun x => fderiv ℝ F x I) z I)) +
    d * (-(z.im ^ 2) • (fderiv ℝ (fun x => fderiv ℝ G x 1) z 1 + fderiv ℝ (fun x => fderiv ℝ G x I) z I))
  rw [hSecond 1, hSecond I]
  simp only [Complex.real_smul, smul_eq_mul]
  ring

theorem Ambient.linear (hf : Ambient N s f) (hg : Ambient N s g) (c d : ℂ) :
    Ambient N s (c • f + d • g) where
  invariant k z := by simp [hf.invariant k z,hg.invariant k z]
  smooth := (hf.smooth.const_smul c).add (hg.smooth.const_smul d)
  eigen z := by
    rw [R14Flux.linear hf hg c d z,hf.eigen z,hg.eigen z]
    change _ = s*(c*f z + d*g z)
    ring

private theorem linear_control {u v : ℝ → ℝ → ℂ} (A : Column s u) (B : Column s v)
    {M L : ℝ} (hu : Controlled u M) (hv : Controlled v L) (c d : ℂ) :
    Controlled (fun Y X => c*u Y X + d*v Y X) (‖c‖*M + ‖d‖*L) where
  pos := add_nonneg (mul_nonneg (norm_nonneg _) hu.pos) (mul_nonneg (norm_nonneg _) hv.pos)
  mean Y hY := by
    have hc : Continuous (u Y) := continuous_iff_continuousAt.mpr fun X =>
      (A.hx Y hY X).continuousAt
    have hd : Continuous (v Y) := continuous_iff_continuousAt.mpr fun X =>
      (B.hx Y hY X).continuousAt
    rw [intervalIntegral.integral_add (hc.const_mul c |>.intervalIntegrable _ _)
      (hd.const_mul d |>.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      hu.mean Y hY,hv.mean Y hY,mul_zero,mul_zero,zero_add]
  size Y hY X hX := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu.size Y hY X hX) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hv.size Y hY X hX) (norm_nonneg _))
  slope Y hY X hX := by
    have hY' := zero_lt_one.trans_le hY
    have h₁ := A.hy Y hY' X
    have h₂ := B.hy Y hY' X
    have h₃ := hu.slope Y hY X hX
    have h₄ := hv.slope Y hY X hX
    rw [h₁.deriv] at h₃
    rw [h₂.deriv] at h₄
    erw [((h₁.const_mul c).add (h₂.const_mul d)).deriv]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,add_div,mul_div_assoc,mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left h₄ (norm_nonneg _))

variable [NeZero N] {a b u v : Mouth N → ℂ}

theorem Test.linear (hf : Test N s f a b) (hg : Test N s g u v) (c d : ℂ) :
    Test N s (c • f + d • g) (c • a + d • u) (c • b + d • v) where
  ambient := hf.ambient.linear hg.ambient c d
  bound j := by
    obtain ⟨M,hM⟩ := hf.bound j
    obtain ⟨L,hL⟩ := hg.bound j
    refine ⟨‖c‖*M + ‖d‖*L,?_⟩
    have he : rest (scaleCusp j) (c • f + d • g) s ((c • a + d • u) j) ((c • b + d • v) j) =
        fun Y X => c*rest (scaleCusp j) f s (a j) (b j) Y X +
          d*rest (scaleCusp j) g s (u j) (v j) Y X := by
      funext Y X
      simp only [rest,cuspPull,height,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    exact linear_control (hf.ambient.mode.restColumn _ _ _) (hg.ambient.mode.restColumn _ _ _)
      hM hL c d

theorem Test.zero : Test N s 0 0 0 where
  ambient := ⟨fun _ _ => rfl,contDiffOn_const,fun z => by simp [cuspPositiveLaplacianAt, Function.comp_def]⟩
  bound j := by
    refine ⟨0,le_rfl,?_,?_,?_⟩ <;> simp [rest,cuspPull,height]

theorem Test.sum {I : Type*} [Fintype I] {F : I → ℍ → ℂ} {U V : I → Mouth N → ℂ}
    (h : ∀ i, Test N s (F i) (U i) (V i)) (c : I → ℂ) :
    Test N s (∑ i, c i • F i) (∑ i, c i • U i) (∑ i, c i • V i) := by
  classical
  generalize (Finset.univ : Finset I) = S
  induction S using Finset.induction_on with
  | empty => simpa using (Test.zero (N:=N) (s:=s))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    simpa using (h i).linear ih (c i) 1

end
end Goldbach.Dyadic2k.HighModulus.R14Flux
end

/- Source module R14FluxCusps

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Flux
open Function R9MS BilateralLocal.Petersson
open R13Mass (gamma0CuspAt gamma0CuspWidth gamma0CuspAt_eq_iff Gamma0CuspOrbits)
open scoped UpperHalfPlane MatrixGroups
noncomputable section

def tile (N : ℕ) (g : SL(2,ℤ)) : Gamma0VolumeTile N :=
  Quotient.mk (QuotientGroup.rightRel (Gamma0Perm N)) (modularPermHom g)

theorem tile_eq (N : ℕ) (a b : SL(2,ℤ)) :
    tile N a = tile N b ↔ b*a⁻¹ ∈ CongruenceSubgroup.Gamma0 N := by
  rw [← R13Mass.modularPerm_mem_gamma0Perm_iff]
  change _ ↔ modularPermHom (b*a⁻¹) ∈ Gamma0Perm N
  rw [map_mul,map_inv,← QuotientGroup.rightRel_apply]
  exact ⟨Quotient.exact,Quotient.sound⟩

theorem turn_tile (N : ℕ) (a : SL(2,ℤ)) (k : ℕ) :
    (turn N)^[k] (tile N a) = tile N (a * ModularGroup.T^(k:ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply',ih,Nat.cast_succ,zpow_add,zpow_one,←mul_assoc]
    unfold tile
    rw [map_mul modularPermHom _ ModularGroup.T]
    rfl

theorem mouth_shift (N : ℕ) (a : SL(2,ℤ)) (k : ℤ) :
    mouth (tile N (a * ModularGroup.T^k)) = mouth (tile N a) := by
  have h (g : SL(2,ℤ)) (n : ℕ) :
      mouth (tile N (g * ModularGroup.T^(n:ℤ))) = mouth (tile N g) := by
    rw [← turn_tile,mouth_iterate]
  rcases Int.eq_nat_or_neg k with ⟨n,rfl|rfl⟩
  · exact h a n
  · simpa only [zpow_neg,mul_assoc,inv_mul_cancel,mul_one] using
      (h (a*ModularGroup.T^(-(n:ℤ))) n).symm

variable {N : ℕ} [NeZero N]

theorem mouth_eq (a b : SL(2,ℤ)) :
    mouth (tile N a) = mouth (tile N b) ↔ gamma0CuspAt N a = gamma0CuspAt N b := by
  constructor
  · intro h
    have hc : (turn N).SameCycle (tile N b) (tile N a) := Quotient.exact h.symm
    obtain ⟨k,hk⟩ := hc.exists_nat_pow_eq
    have he : (turn N)^[k] (tile N b) = tile N a := by
      rw [← hk]
      clear hk
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply',ih,pow_succ',Equiv.Perm.mul_apply]
    rw [turn_tile] at he
    apply (gamma0CuspAt_eq_iff N a b).mpr
    refine ⟨⟨_,(tile_eq _ _ _).mp he.symm⟩,?_⟩
    change (b⁻¹*(b*ModularGroup.T^(k:ℤ)*a⁻¹)*a : SL(2,ℤ)) 1 0 = 0
    rw [show b⁻¹*(b*ModularGroup.T^(k:ℤ)*a⁻¹)*a=ModularGroup.T^(k:ℤ) by group,
      ModularGroup.coe_T_zpow]
    rfl
  · intro h
    obtain ⟨g,hg⟩ := (gamma0CuspAt_eq_iff N a b).mp h
    obtain ⟨k,hk⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hg
    have hp : modularPermHom (b⁻¹*g.val*a) = modularPermHom (ModularGroup.T^k) := by
      apply Subtype.ext
      apply Equiv.ext
      exact hk
    have hu : tile N (g.val*a) = tile N (b*ModularGroup.T^k) := by
      unfold tile
      rw [map_mul modularPermHom b,←hp,←map_mul,show b*(b⁻¹*g.val*a)=g.val*a by group]
    have hv : tile N a = tile N (g.val*a) := (tile_eq N _ _).mpr
      (by rw [mul_inv_cancel_right];exact g.property)
    rw [hv,hu,mouth_shift]

omit [NeZero N] in
theorem tile_rep (j : Mouth N) : tile N (cuspRep j) = j.out := by
  change Quotient.mk _ (modularPerm (cuspRep j)) = _
  rw [cuspRep_eq]
  exact Quotient.out_eq _

omit [NeZero N] in
theorem mouth_rep (j : Mouth N) : mouth (tile N (cuspRep j)) = j := by
  rw [tile_rep]
  exact Quotient.out_eq _

def cusps (N : ℕ) [NeZero N] : Mouth N ≃ Gamma0CuspOrbits N where
  toFun j := gamma0CuspAt N (cuspRep j)
  invFun j := mouth (tile N (R13Mass.gamma0CuspRepresentative N j))
  left_inv j := by
    change mouth (tile N (R13Mass.gamma0CuspRepresentative N _)) = j
    exact ((mouth_eq _ (cuspRep j)).mpr (R13Mass.gamma0CuspAt_representative N _)).trans
      (mouth_rep j)
  right_inv j := by
    let g := R13Mass.gamma0CuspRepresentative N j
    exact ((mouth_eq _ g).mp (mouth_rep (mouth (tile N g)))).trans
      (R13Mass.gamma0CuspAt_representative N j)

theorem width (j : Mouth N) : spanT j = gamma0CuspWidth N (cuspRep j) := by
  have hu (k : ℕ) : spanT j ∣ k ↔ gamma0CuspWidth N (cuspRep j) ∣ k := by
    rw [spanT,← isPeriodicPt_iff_minimalPeriod_dvd]
    change (turn N)^[k] j.out = j.out ↔ _
    rw [←tile_rep j,turn_tile,eq_comm,tile_eq,
      R13Mass.gamma0_conjugate_translation_mem_iff (NeZero.pos N),Int.natCast_dvd_natCast]
  exact Nat.dvd_antisymm ((hu _).mpr (dvd_refl _)) ((hu _).mp (dvd_refl _))

end
end Goldbach.Dyadic2k.HighModulus.R14Flux
end

/- Source module R14RowsKernel

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.R14
open R10Petersson BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section
variable {N : ℕ} [NeZero N]

theorem freq_match {w : ℕ} {p : Index} {m : ℤ} (hp : pitch w p = N*m) :
    freq N p * w = |(m:ℝ)| := by
  have he := congrArg (fun n : ℤ => |(n:ℝ)|) hp
  simp only [pitch,Int.cast_mul,Int.cast_natCast,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ _)] at he
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [freq,div_mul_eq_mul_div,div_eq_iff hN.ne']
  linear_combination he

theorem mode_match (Φ : Weight N) (t : ℝ) {w : ℕ} (hw : 0 < w) {p : Index} {m : ℤ}
    (hm : m ≠ 0) (hp : pitch w p = N*m) {y : ℝ} (hy : 0 < y) :
    mode Φ (upperFromCoordinates (0,w*y)) (rowParam t) p =
      (factor Φ (rowParam t) p * (Real.sqrt w : ℂ)) * modeKernel t m y := by
  have h : 0 < (w:ℝ)*y := by positivity
  have hm' : (m:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  rw [mode,horo_coor _ h,show (horocyclePoint 0 _ h).re = 0 from rfl,
    show (horocyclePoint 0 _ h).im = w*y from rfl,
    show rowParam t - 1/2 = t*I by unfold rowParam;ring,
    show 2*Real.pi*freq N p*(w*y) = 2*Real.pi*|(m:ℝ)| *y by rw [←freq_match hp]; ring,
    eisensteinBesselK_imaginary t (by positivity),modeKernel,Real.sqrt_mul (by positivity)]
  simp [cuspPhase]
  ring

def projection (Φ : Weight N) (t : ℝ) (w : ℕ) (m : ℤ) :=
  ∑' p : Index, if pitch w p = N*m then factor Φ (rowParam t) p * (Real.sqrt w : ℂ) else 0

theorem raw_width (Φ : Weight N) (t : ℝ) {w : ℕ} (hw : 0 < w)
    (ha : atLevel N (fun z => completed Φ (oldformDilate w hw z) (rowParam t))) :
    rawExpansion (fun z => completed Φ (oldformDilate w hw z) (rowParam t)) (projection Φ t w) t := by
  intro m hm y hy
  have hp := ha.periodic hy
  rw [circleMode_horizontal]
  simp_rw [oldformDilate_coor hw _ hy] at hp ⊢
  have hC := completed_circle Φ (rowParam t) (mul_pos (Nat.cast_pos.mpr hw) hy) w 0
    (by simpa only [add_zero] using hp) hm
  simp only [add_zero] at hC
  rw [hC,projection,←tsum_mul_right]
  apply tsum_congr
  intro p
  by_cases h : pitch w p = N*m
  · rw [ite_eq_left h,ite_eq_left h,mode_match Φ t hw hm h hy]
  · simp [h]

theorem raw_mul {f : ℍ → ℂ} {A : ℤ → ℂ} {t : ℝ} (h : rawExpansion f A t) (b : ℂ) :
    rawExpansion (fun z => b*f z) (fun m => b*A m) t := by
  intro m hm y hy
  rw [horizontal]
  simp_rw [mul_assoc b,integral_const_mul]
  rw [←horizontal,h m hm y hy]

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RowsRaw

-/
section
open Complex MeasureTheory Matrix
open scoped UpperHalfPlane MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R14
open BilateralLocal.Petersson
noncomputable section
variable {r s : ℕ} {a b c d : ℤ}

theorem atkin_dil (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*a*d-(s:ℤ)*b*c=1) :
    ∃ g : SL(2,ℤ), ∀ z : ℍ, dyadicAtkinLehnerGL hr hw • z =
      g • oldformDilate r (Nat.pos_of_ne_zero (by exact_mod_cast hr)) z := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![a,b;(s:ℤ)*c,(r:ℤ)*d]
  have hd : M.det = 1 := by
    rw [Matrix.det_fin_two]
    change a*((r:ℤ)*d)-b*((s:ℤ)*c)=1
    linear_combination hw
  let g : SL(2,ℤ) := ⟨M,hd⟩
  let J : Matrix (Fin 2) (Fin 2) ℤ := !![(r:ℤ),0;0,1]
  have hJ : J.det ≠ 0 := by simpa [J,Matrix.det_fin_two] using hr
  have he : dyadicAtkinLehnerGL hr hw = oldform_realGL M (hd.symm ▸ one_ne_zero) *
      oldform_realGL J hJ := by
    rw [←oldform_realGL_mul]
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change ((dyadicAtkinLehnerMatrix r s a b c d i j : ℤ):ℝ) = (((M*J) i j : ℤ):ℝ)
    fin_cases i <;> fin_cases j <;>
      simp [M,J,dyadicAtkinLehnerMatrix,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  refine ⟨g,fun z => ?_⟩
  have hp : 0 < r := Nat.pos_of_ne_zero (by exact_mod_cast hr)
  have hD : oldform_realGL J hJ • z = oldformDilate r hp z := by
    unfold J
    rw [oldform_realGL_upperTriangular (r:ℤ) 0 1 (by exact_mod_cast hp) (by norm_num)]
    apply UpperHalfPlane.ext
    simp [oldformAffine,oldformDilate]
  rw [he,mul_smul,hD]
  exact oldform_realGL_SL g _

theorem raw_pair [NeZero (r*s)] {Φ : Weight (r*s)} (hi : Invariant Φ) (h : Even Φ)
    (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*a*d-(s:ℤ)*b*c=1) (B : ℝ → ℂ) {t : ℝ} (ht : 0 < t) :
    ∃ A A', rawExpansion (rowFamily Φ B t) A t ∧
      rawExpansion (fun z => rowFamily Φ B t (dyadicAtkinLehnerGL hr hw • z)) A' t := by
  have hpos : 0 < (rowParam t).im := by rwa [row_im]
  have ha : atLevel (r*s) (fun z => completed Φ z (rowParam t)) := by
    simpa only [one_mul] using hi.level h hpos 1
  have hp : 0 < r := Nat.pos_of_ne_zero (by exact_mod_cast hr)
  have ha' : atLevel (r*s) (fun z => completed Φ (dyadicAtkinLehnerGL hr hw • z) (rowParam t)) :=
    dyadicAtkinLehner_preserves_Gamma0 hp.ne' hw (fun z => completed Φ z (rowParam t)) ha
  obtain ⟨g,hg⟩ := atkin_dil hr hw
  have h1 (z : ℍ) : oldformDilate 1 one_pos z = z := by
    apply UpperHalfPlane.ext
    simp [oldformDilate]
  have hL := raw_width Φ t (w:=1) one_pos (by simpa only [h1] using ha)
  simp only [h1] at hL
  simp_rw [hg,completed_act h g _ hpos] at ha'
  have hR := raw_width (translate Φ g) t hp ha'
  refine ⟨_,fun m => B t * projection (translate Φ g) t r m,raw_mul hL (B t),?_⟩
  simp_rw [rowFamily,hg,completed_act h g _ hpos]
  exact raw_mul hR (B t)

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14Wave

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate MatrixGroups Topology
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
noncomputable section
namespace R14
namespace Cusps
open R13Mass Matrix
variable {N : ℕ} 
variable [NeZero N] [Fintype (Label N)]
open scoped Classical
namespace Frame
variable (B : Frame N)

open R9MS
def amp (i : Label N) (t : ℝ) :=
  (R14Mellin.scale:ℂ) * (factor (B.χ i) (rowParam t))⁻¹

def wave (i : Label N) := rowFamily (weight (B.f i)) (B.amp i)

theorem wave_eq (i : Label N) (t : ℝ) (z : ℍ) :
    B.wave i t z = (R14Mellin.scale:ℂ) * B.std i (rowParam t) z := by
  unfold wave rowFamily amp std
  exact mul_assoc _ _ _

theorem amp_meas (i : Label N) : Measurable (B.amp i) := by
  refine measurable_const.mul (Measurable.inv (f:=fun t => factor (B.χ i) (rowParam t)) ?_)
  apply measurable_of_continuousOn_compl_singleton (0:ℝ)
  intro t ht
  have hne : (rowParam t).im ≠ 0 := by rw [row_im];exact ht
  have h : AnalyticAt ℂ (factor (B.χ i)) (rowParam t) :=
    in_analytic (fun _ x => (B.χ i^2) x) _ hne
  exact (h.continuousAt.comp rowParam_diff.continuous.continuousAt).continuousWithinAt

theorem amp_diff (i : Label N) : ContDiffOn ℝ 1 (B.amp i) (Ioi 0) := by
  have h : ContDiffOn ℝ 1 (fun t => factor (B.χ i) (rowParam t)) (Ioi 0) :=
    in_diff (fun _ x => (B.χ i^2) x)
  refine contDiffOn_const.mul (h.inv (fun t ht => factor_ne _ (by simp [rowParam]) ?_))
  intro he
  have hp : 0 < (rowParam t).im := by rw [row_im];exact ht
  rw [he] at hp
  norm_num at hp

theorem wave_meas (i : Label N) : Measurable (Function.uncurry (B.wave i)) :=
  row_measurable _ (B.amp_meas i)

theorem wave_in (i : Label N) {t : ℝ} (ht : 0 < t) (j : Mouth N) :
    rowIn (weight (B.f i)) (B.amp i t) (rowParam t) j =
      (R14Mellin.scale:ℂ) * B.incoming i (rowParam t) (R14Flux.cusps N j) := by
  have he : rowParam t ≠ 1/2 := by
    intro e
    have h := row_im t
    rw [e] at h
    norm_num at h
    linarith
  rw [rowIn,amp,mul_assoc,mul_assoc,← mul_assoc _ (inTerm _ _),R14Flux.width]
  change _ = _ * B.incoming i (rowParam t) (gamma0CuspAt N (cuspRep j))
  rw [← B.in_eq _ _ (by simp [rowParam]) he]
  simp [R14Mellin.width]

theorem wave_gram (i k : Label N) {t : ℝ} (ht : 0 < t) :
    (∑' j : Mouth N, rowIn (weight (B.f k)) (B.amp k t) (rowParam t) j *
      conj (rowIn (weight (B.f i)) (B.amp i t) (rowParam t) j)) =
    (if i=k then 1 else 0 : ℂ) / (2*(Real.pi:ℂ)) := by
  let _ := Fintype.ofEquiv (Label N) (R14Flux.cusps N).symm
  have h (c : Label N) : phase c (rowParam t) * conj (phase c (rowParam t)) = 1 := by
    rw [← Complex.inv_eq_conj (phase_unit c (by simp [rowParam] : (rowParam t).re = 1/2)),
      mul_inv_cancel₀ (phase_ne _ _)]
  have hs : (R14Mellin.scale:ℂ) * R14Mellin.scale = 1/(2*(Real.pi:ℂ)) := by
    exact_mod_cast R14Mellin.scale_sq
  rw [tsum_fintype]
  calc
    _ = ∑ j : Mouth N, ((R14Mellin.scale:ℂ) * R14Mellin.scale) *
          (conj (B.U i (R14Flux.cusps N j)) * B.U k (R14Flux.cusps N j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [B.wave_in _ ht,B.wave_in _ ht,incoming,incoming,map_mul,map_mul,Complex.conj_ofReal]
      linear_combination (R14Mellin.scale:ℂ)^2 * conj (B.U i (R14Flux.cusps N j)) *
        B.U k (R14Flux.cusps N j) * h (R14Flux.cusps N j)
    _ = _ := by
      rw [← Finset.mul_sum,(R14Flux.cusps N).sum_comp
        (fun c => conj (B.U i c)*B.U k c),B.rows,hs]
      ring

theorem wave_pair (i k : Label N) :
    PhysicalPair N (B.wave i) (B.wave k) (if i=k then 1 else 0) := by
  refine ⟨row_local _ (B.amp_meas i) (B.amp_diff i),row_local _ (B.amp_meas k) (B.amp_diff k),
    inferInstance,fun u v hu => ?_⟩
  obtain ⟨P,hP⟩ := row_box (u:=v) (weight_even _) (weight_inv _) (B.amp_diff i) hu (Φ:=weight (B.f i))
  obtain ⟨Q,hQ⟩ := row_box (u:=v) (weight_even _) (weight_inv _) (B.amp_diff k) hu (Φ:=weight (B.f k))
  refine ⟨P,Q,fun t ht => ?_⟩
  simp_rw [fun j => (hP j t ht).1,fun j => (hQ j t ht).1]
  exact B.wave_gram i k (hu.trans_le ht.1)

end Frame
end Cusps
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14RowsStabilizer

-/
section
open MeasureTheory Matrix
open scoped UpperHalfPlane MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R14.Primitive
open R13Mass
noncomputable section
variable {N : ℕ} [NeZero N] (a : SL(2,ℤ))

def lift (q : R14Mellin.Index N a) : SL(2,ℤ) :=
  a⁻¹ * (R14Mellin.rep N a q).val

theorem fix_iff (g : CongruenceSubgroup.Gamma0 N) :
    gamma0PermHom N g ∈ gamma0CuspTranslationGroup N a ↔
      (a⁻¹*g.val*a : SL(2,ℤ)) 1 0 = 0 := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp h
    let k : ℤ := (gamma0CuspWidth N a:ℤ)*j
    have he : modularPerm (a⁻¹*g.val*a) = modularPerm (ModularGroup.T^k) := by
      apply Subtype.ext
      apply Equiv.ext
      intro z
      change (a⁻¹*g.val*a) • z = (ModularGroup.T^k) • z
      rw [mul_smul,mul_smul]
      change a⁻¹ • (gamma0PermHom N g • (a • z)) = _
      rw [←hj,gamma0CuspTranslation_coordinate,inv_smul_smul]
    rcases (modularPerm_eq_iff _ _).mp he with h|h
    · rw [h,ModularGroup.coe_T_zpow]
      rfl
    · rw [h]
      change -((ModularGroup.T^k : SL(2,ℤ)) 1 0) = 0
      rw [ModularGroup.coe_T_zpow]
      simp
  intro h
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := gamma0Cusp_stabilizer_acts_as_translation (NeZero.pos N) a g h
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨j,Subtype.ext (Subtype.ext ?_)⟩
  apply Equiv.ext
  intro z
  change (gamma0CuspTranslation N a ^ j) • z = g.val • z
  apply MulAction.injective (a⁻¹ : SL(2,ℤ))
  dsimp only
  rw [gamma0CuspTranslation_coordinate,←hj,mul_smul,mul_smul,smul_inv_smul]

def part (g : CongruenceSubgroup.Gamma0 N) : R14Mellin.Index N a :=
  Quotient.mk _ (gamma0PermHom N g)

theorem part_iff (q : R14Mellin.Index N a) (g : CongruenceSubgroup.Gamma0 N) :
    q = part a g ↔ ((a⁻¹*g.val)*(lift a q)⁻¹ : SL(2,ℤ)) 1 0 = 0 := by
  have he : Quotient.mk (QuotientGroup.rightRel (gamma0CuspTranslationGroup N a)) q.out = q :=
    Quotient.out_eq q
  nth_rw 1 [←he]
  unfold part
  rw [Quotient.eq,QuotientGroup.rightRel_apply,← R14Mellin.rep_eq N a q,←map_inv,←map_mul,fix_iff]
  change (a⁻¹*(g.val*(R14Mellin.rep N a q).val⁻¹)*a : SL(2,ℤ)) 1 0 = 0 ↔ _
  simp only [lift,dyadicClosureGlobalMulInvRev,inv_inv,mul_assoc]

theorem part_rep (q : R14Mellin.Index N a) : part a (R14Mellin.rep N a q) = q := by
  rw [part,R14Mellin.rep_eq]
  exact Quotient.out_eq q

theorem lift_iff (p q : R14Mellin.Index N a) :
    p = q ↔ (lift a q * (lift a p)⁻¹ : SL(2,ℤ)) 1 0 = 0 := by
  exact (congrArg (p = ·) (part_rep a q).symm).to_iff.trans (part_iff a p _)

theorem lift_cusp (q : R14Mellin.Index N a) :
    gamma0CuspAt N (lift a q)⁻¹ = gamma0CuspAt N a := by
  apply (gamma0CuspAt_eq_iff _ _ _).mpr
  refine ⟨R14Mellin.rep N a q,?_⟩
  rw [lift,mul_inv_cancel]
  simp

theorem lift_exists (g : SL(2,ℤ)) (h : gamma0CuspAt N a = gamma0CuspAt N g⁻¹) :
    ∃ q : R14Mellin.Index N a, (g * (lift a q)⁻¹ : SL(2,ℤ)) 1 0 = 0 := by
  obtain ⟨γ,hγ⟩ := (gamma0CuspAt_eq_iff N a g⁻¹).mp h
  rw [inv_inv] at hγ
  let q := part a γ⁻¹
  have hc := (part_iff a q γ⁻¹).mp rfl
  have hprod : (g*γ.val*a)*((a⁻¹*γ.val⁻¹)*(lift a q)⁻¹) = g*(lift a q)⁻¹ := by group
  refine ⟨q,?_⟩
  rw [←hprod,Cusps.entryMul,hγ,zero_mul,zero_add]
  exact mul_eq_zero_of_right _ hc

end
end Goldbach.Dyadic2k.HighModulus.R14.Primitive
end

/- Source module R14RowsClass

-/
section
open MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R14.Primitive
open R13Mass
noncomputable section
variable {N : ℕ} [NeZero N]

abbrev Offset := {k : ℤ // k ≠ 0}
abbrev Cells (A : Cusps.Label N → SL(2,ℤ)) :=
  Σ c : Cusps.Label N, R14Mellin.Index N (A c) × Offset

def point (A : Cusps.Label N → SL(2,ℤ)) (p : Cells A) : ℤ × ℤ :=
  rowAct (lift (A p.1) p.2.1) (0,p.2.2.val)

theorem horizontal_iff (g h : SL(2,ℤ)) (k l : Offset)
    (he : rowAct g (0,k.val) = rowAct h (0,l.val)) :
    (h*g⁻¹ : SL(2,ℤ)) 1 0 = 0 := by
  have ht := congrArg (rowAct g⁻¹) he.symm
  rw [act_mul,act_mul,mul_inv_cancel,act_one] at ht
  have hc : (0:ℤ) * (h*g⁻¹ : SL(2,ℤ)) 0 0 + l.val * (h*g⁻¹ : SL(2,ℤ)) 1 0 = 0 :=
    congrArg Prod.fst ht
  rw [zero_mul,zero_add] at hc
  exact (mul_eq_zero.mp hc).resolve_left l.property

theorem cusp_eq {g h : SL(2,ℤ)} (N : ℕ) [NeZero N]
    (he : (h*g⁻¹ : SL(2,ℤ)) 1 0 = 0) :
    gamma0CuspAt N g⁻¹ = gamma0CuspAt N h⁻¹ := by
  apply (gamma0CuspAt_eq_iff _ _ _).mpr
  refine ⟨1,?_⟩
  simpa only [inv_inv,Subgroup.coe_one,mul_one] using he

variable (A : Cusps.Label N → SL(2,ℤ)) (ha : ∀ c, gamma0CuspAt N (A c) = c)

include ha in
theorem point_injective : Function.Injective (point A) := by
  rintro ⟨c,p,k⟩ ⟨d,q,l⟩ h
  change rowAct (lift (A c) p) (0,k.val) = rowAct (lift (A d) q) (0,l.val) at h
  have hh := horizontal_iff _ _ _ _ h
  have hc := cusp_eq N hh
  rw [lift_cusp,lift_cusp,ha,ha] at hc
  subst d
  have he := (lift_iff (A c) p q).mpr hh
  subst q
  have hk : k = l := Subtype.ext (congrArg Prod.snd ((rowEquivSL _).injective h))
  subst l
  rfl

theorem gcd_row (p : ℤ × ℤ) (hp : p ≠ (0,0)) :
    ∃ (g : SL(2,ℤ)) (k : ℤ), p = rowAct g (0,k) := by
  have hg : 0 < Int.gcd p.1 p.2 := by
    by_cases h : p.1 = 0
    · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr (fun hd => hp (Prod.ext h hd)))
    exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr h)
  obtain ⟨u,v,hc,hu,hv⟩ := Int.exists_gcd_one hg
  have hc' : ![u,v] ∈ {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} :=
    Int.isCoprime_iff_gcd_eq_one.mpr hc
  obtain ⟨g,_,he⟩ := ModularGroup.bottom_row_surj hc'
  have h₀ : g 1 0 = u := congrFun he 0
  have h₁ : g 1 1 = v := congrFun he 1
  refine ⟨g,Int.gcd p.1 p.2,Prod.ext ?_ ?_⟩
  · simpa only [rowAct,zero_mul,zero_add,h₀,mul_comm] using hu
  · simpa only [rowAct,zero_mul,zero_add,h₁,mul_comm] using hv

include ha in
theorem point_surj (p : ℤ × ℤ) (hp : p ≠ (0,0)) : p ∈ Set.range (point A) := by
  obtain ⟨g,k,hg⟩ := gcd_row p hp
  let c := gamma0CuspAt N g⁻¹
  obtain ⟨q,hq⟩ := lift_exists (A c) g (ha c)
  let t := rowAct (lift (A c) q)⁻¹ p
  have h₀ : t.1 = 0 := by
    unfold t
    rw [hg,act_mul]
    simp [rowAct,hq]
  have he : rowAct (lift (A c) q) (0,t.2) = p := by
    rw [←h₀,Prod.mk.eta]
    unfold t
    rw [act_mul,inv_mul_cancel,act_one]
  have ht : t.2 ≠ 0 := by
    intro hh
    rw [hh] at he
    exact hp (by simpa [rowAct] using he.symm)
  exact ⟨⟨c,q,⟨_,ht⟩⟩,he⟩

end
end Goldbach.Dyadic2k.HighModulus.R14.Primitive
end

/- Source module R14RowsRay

-/
section
open Complex MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R14.Primitive
open R10Petersson R13Mass
noncomputable section
variable {N : ℕ} [NeZero N] {Φ : Weight N} {s : ℂ}

omit [NeZero N] in
theorem term_act (Φ : Weight N) (g : SL(2,ℤ)) (z : ℍ) (s : ℂ) (p : ℤ × ℤ) :
    term Φ z s (rowAct g p) = term (translate Φ g⁻¹) (g • z) s p := by
  rw [term,term,lattice_act,translate_cast,inv_inv]

theorem term_level (hi : Invariant Φ) (a : SL(2,ℤ)) (q : R14Mellin.Index N a)
    (z : ℍ) (s : ℂ) (p : ℤ × ℤ) :
    term Φ z s (rowAct (lift a q) p) =
      term (translate Φ a) (lift a q • z) s p := by
  let g := R14Mellin.rep N a q
  rw [lift,←act_mul,term_act,hi _ ((CongruenceSubgroup.Gamma0 N).inv_mem g.property),
    term_act,inv_inv,mul_smul]

omit [NeZero N] in
theorem zero_term (Φ : Weight N) (z : ℍ) (hs : 1 < s.re) : term Φ z s (0,0) = 0 := by
  have h : s ≠ 0 := by intro he; rw [he,Complex.zero_re] at hs;linarith
  simp [term,eisensteinLatticeTerm,latticeDenominator,Complex.zero_cpow h]

theorem ray (hi : Invariant Φ) (h : Even Φ) (a : SL(2,ℤ)) (q : R14Mellin.Index N a)
    (z : ℍ) (hs : 1 < s.re) :
    Gammaℝ (2*s) * ((1/2:ℂ) *
      ∑' k : Offset, term Φ z s (rowAct (lift a q) (0,k.val))) =
      inTerm (translate Φ a) s * ((lift a q • z).im:ℂ)^s := by
  simp_rw [term_level hi]
  rw [←row_zero (h.translate a) _ hs]
  have hh : Function.support (fun n : ℤ => term (translate Φ a) (lift a q • z) s (0,n)) ⊆
      Set.range (Subtype.val : Offset → ℤ) := by
    intro n hn
    exact ⟨⟨n,fun he => hn (he.symm ▸ zero_term _ _ hs)⟩,rfl⟩
  rw [Function.Injective.tsum_eq Subtype.val_injective hh]

theorem E_eq (a : SL(2,ℤ)) (z : ℍ) (s : ℂ) :
    (R14Mellin.width N a:ℂ)^s * R14Mellin.E N a s z =
      ∑' q : R14Mellin.Index N a, ((lift a q • z).im:ℂ)^s := by
  unfold R14Mellin.E R14Mellin.P incompleteEisensteinAtCusp
  rw [←tsum_mul_left]
  apply tsum_congr
  intro q
  have he : rightCosetRep (gamma0CuspTranslationGroup N a) q =
      gamma0PermHom N (R14Mellin.rep N a q) := (R14Mellin.rep_eq N a q).symm
  rw [he]
  let w := lift a q • z
  change (R14Mellin.width N a:ℂ)^s *
    (((a⁻¹ • ((R14Mellin.rep N a q).val • z)).im / R14Mellin.width N a : ℝ):ℂ)^s = _
  have hw := R14Mellin.width_pos N a
  rw [←mul_smul,←lift,Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg
    w.im_pos.le hw.le,mul_div_cancel₀ _ (Complex.cpow_ne_zero_iff.mpr
      (.inl (Complex.ofReal_ne_zero.mpr hw.ne')))]

end
end Goldbach.Dyadic2k.HighModulus.R14.Primitive
end

/- Source module R14RowsInitial

-/
section
open Complex MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R14
open R10Petersson R13Mass Primitive
noncomputable section
variable {N : ℕ} [NeZero N]

theorem completed_initial [Fintype (Cusps.Label N)] {Φ : Weight N}
    (hi : Invariant Φ) (h : Even Φ) (A : Cusps.Label N → SL(2,ℤ))
    (ha : ∀ c, gamma0CuspAt N (A c) = c) (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    completed Φ z s = ∑ c, inTerm (translate Φ (A c)) s * (R14Mellin.width N (A c):ℂ)^s *
      R14Mellin.E N (A c) s z := by
  have he : Function.support (term Φ z s) ⊆ Set.range (point A) := by
    intro p hp
    exact point_surj A ha p fun e => hp (e.symm ▸ zero_term _ _ hs)
  have hi' := point_injective A ha
  have hs' : Summable (fun p : Cells A => term Φ z s (point A p)) :=
    (summable_term Φ z hs).of_norm.comp_injective hi'
  rw [completed_eq h _ hs,full,←hi'.tsum_eq he,hs'.tsum_sigma,tsum_fintype,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [(hs'.sigma_factor c).tsum_prod,mul_assoc (inTerm _ _),E_eq,
    ←tsum_mul_left,←tsum_mul_left,←tsum_mul_left]
  exact tsum_congr fun q => ray hi h _ q _ hs

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RowsInverse

-/
section
open MeasureTheory
open scoped UpperHalfPlane MatrixGroups ComplexConjugate Classical
namespace Goldbach.Dyadic2k.HighModulus.R14.Cusps.Frame
open R13Mass
noncomputable section
variable {N : ℕ} [NeZero N] [Fintype (Label N)]

theorem frame_sum (B : Frame N) (i : Label N) (A : Label N → SL(2,ℤ))
    (ha : ∀ c, gamma0CuspAt N (A c) = c) (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    B.std i s z = ∑ c, B.incoming i s c * R14Mellin.E N (A c) s z := by
  rw [std,completed_initial (weight_inv _) (weight_even _) A ha z hs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have he : s ≠ 1/2 := by intro e; rw [e] at hs; norm_num at hs
  rw [←mul_assoc,←mul_assoc,B.in_eq _ _ (by linarith) he,ha]

theorem frame_reconstruct (B : Frame N) (F : Label N → ℂ) (s : ℂ) (c : Label N) :
    (∑ i, B.dual i s c * ∑ d, B.incoming i s d * F d) = F c := by
  simp_rw [Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,B.mixed]
  simp

theorem initial (B : Frame N) (g : SL(2,ℤ)) (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    R14Mellin.E N g s z =
      ∑ i, B.dual i s (gamma0CuspAt N g) * B.std i s z := by
  let c := gamma0CuspAt N g
  let A (d : Label N) := if d = c then g else rep d
  have ha (d : Label N) : gamma0CuspAt N (A d) = d := by
    unfold A
    split
    · exact Eq.symm ‹_›
    · exact gamma0CuspAt_representative _ _
  simp_rw [B.frame_sum _ A ha z hs]
  rw [B.frame_reconstruct (fun d => R14Mellin.E N (A d) s z)]
  simp [A,c]

end
end Goldbach.Dyadic2k.HighModulus.R14.Cusps.Frame
end

/- Source module R14RowsCusp

-/
section
open Complex MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R14
open R14Mellin R13Mass
noncomputable section
variable {N : ℕ} [NeZero N] {Φ : Weight N} {s : ℂ}

theorem completed_cusp_of_act (hi : Invariant Φ)
    (ha : ∀ (g : SL(2,ℤ)) (z : ℍ), completed Φ (g • z) s = completed (translate Φ g) z s)
    (g : SL(2,ℤ)) {y : ℝ} (hy : 0 < y) :
    mean N g (fun z => completed Φ z s) y =
      inTerm (translate Φ g) s * (R14Mellin.width N g:ℂ)^s * (y:ℂ)^s +
      outTerm (translate Φ g) s * (R14Mellin.width N g:ℂ)^(1-s) * (y:ℂ)^(1-s) := by
  have hw := R14Mellin.width_pos N g
  have hp := mul_pos hw hy
  have hi' : ∀ (γ : Gamma0Perm N) (z : ℍ), completed Φ (γ • z) s = completed Φ z s := by
    rintro ⟨_,γ,hγ,rfl⟩ z
    exact (ha γ z).trans (by rw [hi γ hγ])
  have hper := gamma0_cuspWidth_periodic (f:=fun z => completed Φ z s) hi' g hp
  let F (x : ℝ) := completed Φ (g • upperFromCoordinates (x,R14Mellin.width N g*y)) s
  have hF : Function.Periodic (fun x => F (R14Mellin.width N g*x)) 1 := by
    intro x
    dsimp only
    rw [mul_add,mul_one]
    exact hper (R14Mellin.width N g*x)
  have he : mean N g (fun z => completed Φ z s) y = ∫ x in (0:ℝ)..1, F (R14Mellin.width N g*x) := by
    rw [intervalIntegral.integral_comp_mul_left F hw.ne',mul_zero,mul_one,
      intervalIntegral.integral_of_le hw.le,← integral_Ico_eq_integral_Ioc,
      Complex.real_smul,Complex.ofReal_inv]
    rfl
  rw [he]
  change (∫ x in (0:ℝ)..1, completed Φ (g • BilateralLocal.Petersson.upperFromCoordinates
    ((gamma0CuspWidth N g:ℝ)*x,R14Mellin.width N g*y)) s) = _
  simp_rw [ha]
  have hper' : Function.Periodic (fun x : ℝ => completed (translate Φ g)
      (BilateralLocal.Petersson.upperFromCoordinates ((gamma0CuspWidth N g:ℝ)*x+0,R14Mellin.width N g*y)) s) 1 := by
    simp_rw [add_zero,←ha]
    exact hF
  have hmean := completed_mean (translate Φ g) s hp (gamma0CuspWidth_pos (NeZero.pos N) g) 0 hper'
  simp only [add_zero] at hmean
  rw [hmean,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hw.le hy.le,
    Complex.mul_cpow_ofReal_nonneg hw.le hy.le,mul_assoc,mul_assoc (outTerm _ _)]

theorem completed_cusp (hi : Invariant Φ) (h : Even Φ) (g : SL(2,ℤ))
    (hs : 0 < s.im) {y : ℝ} (hy : 0 < y) :
    mean N g (fun z => completed Φ z s) y =
      inTerm (translate Φ g) s * (R14Mellin.width N g:ℂ)^s * (y:ℂ)^s +
      outTerm (translate Φ g) s * (R14Mellin.width N g:ℂ)^(1-s) * (y:ℂ)^(1-s) :=
  completed_cusp_of_act hi (fun a z => completed_act h a z hs) g hy

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RowsLinear

-/
section
open Complex MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R14
open R13Mass
noncomputable section
variable {N : ℕ} [NeZero N] {s : ℂ}

def Transforms (Φ : Weight N) (s : ℂ) :=
  ∀ (g : SL(2,ℤ)) (z : ℍ), completed Φ (g • z) s = completed (translate Φ g) z s

theorem transforms_initial {Φ : Weight N} (h : Even Φ) (hs : 1 < s.re) : Transforms Φ s := by
  intro g z
  rw [completed_eq h _ hs,completed_eq (h.translate g) _ hs,full_act]

theorem Transforms.cont {Φ : Weight N} (h : Transforms Φ s) (g : SL(2,ℤ)) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ => completed Φ (g • upperFromCoordinates (x,y)) s) := by
  have ht : Continuous (fun x : ℝ => tail (translate Φ g)
      (BilateralLocal.Petersson.upperFromCoordinates (x,y)) s) := by
    simpa using tail_horo_cont (translate Φ g) s hy 1 0
  change Continuous (fun x : ℝ => completed Φ
    (g • BilateralLocal.Petersson.upperFromCoordinates (x,y)) s)
  simp_rw [h g,completed_horo _ _ hy]
  exact continuous_const.add ht

theorem mean_combination {ι : Type} [Fintype ι] (Φ : ι → Weight N) (a : ι → ℂ)
    (h : ∀ i, Transforms (Φ i) s) (g : SL(2,ℤ)) {y : ℝ} (hy : 0 < y) :
    R14Mellin.mean N g (fun z => ∑ i, a i * completed (Φ i) z s) y =
      ∑ i, a i * R14Mellin.mean N g (fun z => completed (Φ i) z s) y := by
  have hw := R14Mellin.width_pos N g
  have hi (i : ι) (_ : i ∈ Finset.univ) : IntegrableOn (fun x : ℝ =>
      a i * completed (Φ i) (g • upperFromCoordinates (x,R14Mellin.width N g*y)) s)
      (Ico (0:ℝ) (R14Mellin.width N g)) := by
    exact ((continuous_const.mul ((h i).cont g (mul_pos hw hy))).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ico_subset_Icc_self
  unfold R14Mellin.mean
  rw [integral_finsetSum _ hi,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,mul_left_comm]

theorem mean_smul (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (f : ℍ → ℂ) (a : ℂ) (y : ℝ) :
    R14Mellin.mean N g (fun z => a * f z) y = a * R14Mellin.mean N g f y := by
  rw [R14Mellin.mean,R14Mellin.mean,integral_const_mul,mul_left_comm]

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RowsDiag

-/
section
open MeasureTheory
open scoped UpperHalfPlane MatrixGroups ComplexConjugate Classical
namespace Goldbach.Dyadic2k.HighModulus.R14.Cusps.Frame
open R13Mass
noncomputable section
variable {N : ℕ} [NeZero N] [Fintype (Label N)] {s : ℂ}

theorem std_mean_of_act (B : Frame N) (i : Label N) (g : SL(2,ℤ))
    (h : Transforms (weight (B.f i)) s) (hr : 1/2 ≤ s.re) (he : s ≠ 1/2)
    {y : ℝ} (hy : 0 < y) :
    R14Mellin.mean N g (B.std i s) y =
      B.incoming i s (gamma0CuspAt N g) * (y:ℂ)^s +
      B.outgoing i s g * (y:ℂ)^(1-s) := by
  unfold std
  rw [mean_smul,completed_cusp_of_act (weight_inv _) h g hy,← B.in_eq g i hr he,outgoing]
  ring

theorem std_mean (B : Frame N) (i : Label N) (g : SL(2,ℤ)) (hs : 0 < s.im)
    (hr : 1/2 ≤ s.re) {y : ℝ} (hy : 0 < y) :
    R14Mellin.mean N g (B.std i s) y =
      B.incoming i s (gamma0CuspAt N g) * (y:ℂ)^s +
      B.outgoing i s g * (y:ℂ)^(1-s) :=
  B.std_mean_of_act i g (fun a z => completed_act (weight_even _) a z hs)
    hr (by intro h; rw [h] at hs;norm_num at hs) hy

theorem diag_initial (B : Frame N) (g : SL(2,ℤ)) (hs : 1 < s.re) {y : ℝ} (hy : 0 < y) :
    R14Mellin.mean N g (R14Mellin.E N g s) y = (y:ℂ)^s + B.diag g s * (y:ℂ)^(1-s) := by
  let c := gamma0CuspAt N g
  have ht (i : Label N) := transforms_initial (weight_even (B.f i)) hs
  have he : s ≠ 1/2 := by intro e; rw [e] at hs;norm_num at hs
  have hmean : R14Mellin.mean N g (R14Mellin.E N g s) y =
      ∑ i, B.dual i s c * R14Mellin.mean N g (B.std i s) y := by
    have hE : R14Mellin.E N g s = (fun z => ∑ i, B.dual i s c * B.std i s z) :=
      funext (fun z => B.initial g z hs)
    rw [hE]
    unfold std
    simp_rw [←mul_assoc]
    rw [mean_combination _ _ ht g hy]
    exact Finset.sum_congr rfl fun i _ => by rw [mean_smul,mul_assoc]
  rw [hmean,diag]
  simp_rw [fun i => B.std_mean_of_act i g (ht i) (by linarith) he hy,mul_add,←mul_assoc]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,B.mixed]
  simp [c]

end
end Goldbach.Dyadic2k.HighModulus.R14.Cusps.Frame
end

/- Source module R14WaveBuild

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate MatrixGroups Topology
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
noncomputable section
namespace R14
namespace Cusps
open R13Mass Matrix
variable {N : ℕ} 
variable [NeZero N] [Fintype (Label N)]
open scoped Classical
namespace Frame
variable (B : Frame N)

theorem wave_mean (i : Label N) (g : SL(2,ℤ)) {t : ℝ} (ht : 0 < t) {y : ℝ} (hy : 0 < y) :
    R14Mellin.mean N g (B.wave i t) y =
    (R14Mellin.scale:ℂ) *
      (B.incoming i (R14Mellin.unit t) (gamma0CuspAt N g) * (y:ℂ)^R14Mellin.unit t +
       B.outgoing i (R14Mellin.unit t) g * (y:ℂ)^(1-R14Mellin.unit t)) := by
  have he : rowParam t = R14Mellin.unit t := by simp [rowParam,R14Mellin.unit,R14Mellin.line]
  have h : B.wave i t = fun z => (R14Mellin.scale:ℂ)*B.std i (rowParam t) z := funext (B.wave_eq i t)
  rw [h,mean_smul,B.std_mean i g (by rwa [row_im]) (by simp [rowParam]) hy,he]

theorem wave_base (hN : Odd N) (i : Label N) (t : ℝ) (ht : 0 < t) :
    R8Spectrum.R8Induced N t (B.wave i t) := (B.mode i).base hN _ ht

theorem waves {r s : ℕ} [NeZero (r*s)] [Fintype (Label (r*s))]
    (D : Frame (r*s)) (hr : (r:ℤ) ≠ 0) {b d : ℤ}
    (hw : (r:ℤ)*1*d-(s:ℤ)*b*1=1) (hN : Odd (r*s)) :
    ∀ H : (C : Type) → [Fintype C] → (C → ℝ → ℍ → ℂ) → Prop, H _ D.wave →
      ∃ V : Waves hr hw, let _ := V.finiteC
                         H _ V.F := by
  intro H hD
  choose! A A' h using fun i t ht => raw_pair (weight_inv (D.f i)) (weight_even _) hr hw (D.amp i) (t:=t) ht
  let V : Waves hr hw := {
    C := Label (r*s)
    finiteC := inferInstance
    nonempty := ⟨gamma0CuspAt (r*s) 1⟩
    F := D.wave
    A := A
    A' := A'
    base := D.wave_base hN
    left := fun i t ht => (h i t ht).1
    right := fun i t ht => (h i t ht).2
    physical := by
      intro i j
      have hp := D.wave_pair i j
      split_ifs at hp ⊢ <;> first | exact hp | contradiction
  }
  exact ⟨V,hD⟩

end Frame
end Cusps
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14Cancel

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate MatrixGroups Topology
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
noncomputable section
namespace R14
namespace Cusps
open R13Mass Matrix
variable {N : ℕ} 

variable [NeZero N]

  
def stripL (A : ZMod N → ℂ) (s : ℂ) :=
  (s-1) * (s * ZMod.completedLFunction₀ A s - (N:ℂ)^(-s) * A 0)
    + s * ((N:ℂ)^(-s) * ∑ j, A j)

  
def stripOne (A : ZMod N → ℂ) (s : ℂ) :=
  (s-1) * ZMod.completedLFunction₀ A s + (N:ℂ)^(-s) * ∑ j, A j

theorem pow_neg_an (N : ℕ) [NeZero N] (s : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => (N:ℂ)^(-w)) s := by
  simp_rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N:ℂ) ≠ 0)]
  exact (analyticAt_const.mul analyticAt_id.neg).cexp

theorem stripL_an (A : ZMod N → ℂ) (s : ℂ) : AnalyticAt ℂ (stripL A) s := by
  have h := (ZMod.differentiable_completedLFunction₀ A).analyticAt s
  have hw := pow_neg_an N s
  exact ((analyticAt_id.sub analyticAt_const).mul
    ((analyticAt_id.mul h).sub (hw.mul analyticAt_const))).add
    (analyticAt_id.mul (hw.mul analyticAt_const))

theorem stripOne_an (A : ZMod N → ℂ) (s : ℂ) : AnalyticAt ℂ (stripOne A) s :=
  ((analyticAt_id.sub analyticAt_const).mul
    ((ZMod.differentiable_completedLFunction₀ A).analyticAt s)).add
    ((pow_neg_an N s).mul analyticAt_const)

theorem stripL_eq (A : ZMod N → ℂ) {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    stripL A s = s * (s-1) * ZMod.completedLFunction A s := by
  rw [stripL,ZMod.completedLFunction_eq]
  have hh : 1-s ≠ 0 := sub_ne_zero.mpr h₁.symm
  field_simp
  ring

theorem stripOne_eq (A : ZMod N → ℂ) (ha : A 0 = 0) {s : ℂ} (h₁ : s ≠ 1) :
    stripOne A s = (s-1)*ZMod.completedLFunction A s := by
  rw [stripOne,ZMod.completedLFunction_eq,ha,mul_zero,zero_div,sub_zero]
  have hh : 1-s ≠ 0 := sub_ne_zero.mpr h₁.symm
  field_simp
  ring

theorem primary_ne (χ : DirichletCharacter ℂ N) (hc : χ^2 = 1) {s : ℂ} (hs : 1/2 ≤ s.re) :
    stripL (⇑(χ^2)) (2*s) ≠ 0 := by
  have hr : 1 ≤ (2*s).re := by simp; linarith
  have h₀ : 2*s ≠ 0 := by intro h; rw [h] at hr;norm_num at hr
  by_cases he : 2*s = 1
  · rw [he,hc,stripL,sub_self,zero_mul,zero_add,one_mul,MulChar.sum_one_eq_card_units]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne N))))
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [stripL_eq _ h₀ he]
  exact mul_ne_zero (mul_ne_zero h₀ (sub_ne_zero.mpr he))
    (DirichletCharacter.completedLFunction_ne_zero_of_one_le_re (χ^2) (.inr he) hr)

theorem regular_ne (χ : DirichletCharacter ℂ N) (hc : χ^2 ≠ 1) {s : ℂ} (hs : 1/2 ≤ s.re) :
    factor χ s ≠ 0 := by
  apply DirichletCharacter.completedLFunction_ne_zero_of_one_le_re _ (.inl hc)
  simp
  linarith

end Cusps
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14Quotient

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate MatrixGroups Topology
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
noncomputable section
namespace R14
namespace Cusps
open R13Mass Matrix
variable {N : ℕ} 

variable [NeZero N]
open scoped Classical

 
 
def regRatio (χ : DirichletCharacter ℂ N) (A : ZMod N → ℂ) (s : ℂ) :=
  if χ^2 = 1 then s * stripL A (2*s-1) / stripL (⇑(χ^2)) (2*s)
  else (stripOne A (2*s-1) / 2) / factor χ s

theorem regRatio_an (χ : DirichletCharacter ℂ N) (A : ZMod N → ℂ)
    {s : ℂ} (hs : 1/2 ≤ s.re) : AnalyticAt ℂ (regRatio χ A) s := by
  have ht : AnalyticAt ℂ (fun w : ℂ => 2*w) s := analyticAt_const.mul analyticAt_id
  have hu : AnalyticAt ℂ (fun w : ℂ => 2*w-1) s := ht.sub analyticAt_const
  unfold regRatio
  by_cases hc : χ^2 = 1
  · simp only [if_pos hc]
    exact (analyticAt_id.mul ((stripL_an A _).comp hu)).div
      ((stripL_an (⇑(χ^2)) _).comp ht) (primary_ne χ hc hs)
  simp only [if_neg hc]
  have ha : AnalyticAt ℂ (factor χ) s :=
    ((DirichletCharacter.differentiable_completedLFunction hc).analyticAt _).comp ht
  exact (((stripOne_an A _).comp hu).div analyticAt_const (two_ne_zero (α:=ℂ))).div ha
    (regular_ne χ hc hs)

theorem regRatio_eq (χ : DirichletCharacter ℂ N) (A : ZMod N → ℂ)
    (ha : χ^2 ≠ 1 → A 0 = 0) {s : ℂ} (h₀ : s ≠ 0) (hh : s ≠ 1/2) (h₁ : s ≠ 1) :
    regRatio χ A s = (s-1) * ((factor χ s)⁻¹ * ZMod.completedLFunction A (2*s-1)) := by
  have e : 2*s ≠ 1 := fun h => hh (by linear_combination h/2)
  have u : 2*s-1 ≠ 0 := sub_ne_zero.mpr e
  have v : 2*s-1 ≠ 1 := fun h => h₁ (by linear_combination h/2)
  unfold regRatio
  split
  · rw [stripL_eq A u v,stripL_eq _ (mul_ne_zero two_ne_zero h₀) e]
    change _ / (2*s*(2*s-1)*factor χ s) = _
    by_cases hf : factor χ s = 0
    · simp [hf]
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h₀) u) hf)).mpr
    field_simp
    ring
  · rename_i hc
    rw [stripOne_eq A (ha hc) v,div_eq_mul_inv]
    ring

theorem Mode.avg_zero {χ : DirichletCharacter ℂ N} {f : Label N → ℂ}
    (h : Mode χ f) (g : SL(2,ℤ)) (hc : χ^2 ≠ 1) : avg (translate (weight f) g) 0 = 0 := by
  simp only [avg,h.at_cusp,← Finset.sum_mul,MulChar.sum_eq_zero_of_ne_one hc,zero_mul,zero_div]

end Cusps
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14RegReflection

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Filter MeasureTheory
open scoped Topology UpperHalfPlane MatrixGroups ComplexConjugate
noncomputable section
variable {N : ℕ} [NeZero N]

namespace R14Mellin

theorem E_conj (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (s : ℂ) (z : ℍ) :
    E N g (conj s) z = conj (E N g s z) := by
  obtain ⟨w,rfl⟩ := MulAction.surjective g z
  rw [E,E,P_chart,P_chart,Complex.conj_tsum]
  exact tsum_congr fun q => (cpow_conjugate (ht_pos N g q w).le s).symm

theorem mean_E_conj (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (s : ℂ) (y : ℝ) :
    mean N g (E N g (conj s)) y = conj (mean N g (E N g s) y) := by
  rw [mean,mean,map_mul,map_inv₀,Complex.conj_ofReal,←integral_conj]
  simp_rw [E_conj]

end R14Mellin

namespace R14

theorem analytic_reflect {f : ℂ → ℂ} {s : ℂ} (h : AnalyticAt ℂ f (conj s)) :
    AnalyticAt ℂ (conj ∘ f ∘ conj) s := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at h ⊢
  filter_upwards [Complex.continuous_conj.continuousAt.eventually h] with z hz
  simpa only [starRingEnd_self_apply] using hz.conj_conj

theorem upper_reflect {f : ℂ → ℂ}
    (h : ∀ z : ℂ, 1/2 ≤ z.re → z ≠ 1/2 → z ≠ 1 → AnalyticAt ℂ f z)
    (he : ∀ z : ℂ, 1 < z.re → f (conj z) = conj (f z))
    {s : ℂ} (hr : 1/2 ≤ s.re) (hi : 0 < s.im) : f (conj s) = conj (f s) := by
  let S := {z : ℂ | 1/2 ≤ z.re} ∩ {z : ℂ | 0 < z.im}
  have hc : Convex ℝ S := (convex_halfSpace_re_ge _).inter (convex_halfSpace_im_gt _)
  have hf : AnalyticOnNhd ℂ f S := by
    intro z hz
    have hp : 0 < z.im := hz.2
    apply h z hz.1 <;> intro e <;> rw [e] at hp <;> norm_num at hp
  have hg : AnalyticOnNhd ℂ (conj ∘ f ∘ conj) S := by
    intro z hz
    have hp : (conj z).im < 0 := by rw [Complex.conj_im];exact neg_neg_of_pos hz.2
    apply analytic_reflect
    apply h _ (by rw [Complex.conj_re]; exact hz.1) <;> intro e <;> rw [e] at hp <;> norm_num at hp
  let a : ℂ := 2 + Complex.I
  have ha : a ∈ S := by norm_num [S,a]
  have hb : 1 < a.re := by norm_num [a]
  have he' : f =ᶠ[𝓝 a] (conj ∘ f ∘ conj) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hb)] with z hz
    simp only [Function.comp_apply,he z hz,starRingEnd_self_apply]
  have hx : f s = conj (f (conj s)) :=
    hf.eqOn_of_preconnected_of_eventuallyEq hg hc.isPreconnected ha he' (show s ∈ S from ⟨hr,hi⟩)
  rw [hx,starRingEnd_self_apply]

namespace Cusps.Frame
variable [Fintype (Label N)] (B : Frame N) (g : SL(2,ℤ))

theorem diag_conj_initial {s : ℂ} (hs : 1 < s.re) :
    B.diag g (conj s) = conj (B.diag g s) := by
  have hb : 1 < (conj s).re := by rwa [Complex.conj_re]
  have he := R14Mellin.mean_E_conj N g s 1
  rw [B.diag_initial g hb zero_lt_one,B.diag_initial g hs zero_lt_one] at he
  simpa only [Complex.ofReal_one,Complex.one_cpow,map_add,map_one,mul_one,add_right_inj] using he

theorem diag_conj
    (h : ∀ s : ℂ, 1/2 ≤ s.re → s ≠ 1/2 → s ≠ 1 → AnalyticAt ℂ (B.diag g) s)
    {s : ℂ} (hr : 1/2 ≤ s.re) (hi : 0 < s.im) :
    B.diag g (conj s) = conj (B.diag g s) :=
  upper_reflect h (fun _ hs => B.diag_conj_initial g hs) hr hi

end Cusps.Frame
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14RegResidue

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14.Cusps.Frame
open Set Filter MeasureTheory R13Mass
open scoped Topology UpperHalfPlane MatrixGroups ComplexConjugate Classical
noncomputable section
variable {N : ℕ} [NeZero N]

theorem analytic_factor_at (χ : DirichletCharacter ℂ N) {s : ℂ}
    (h₀ : s ≠ 0) (h₁ : s ≠ 1/2) : AnalyticAt ℂ (factor χ) s := by
  have ha : AnalyticAt ℂ (ZMod.completedLFunction (fun x => (χ^2) x)) (2*s) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have h₀' : 2*s ≠ 0 := mul_ne_zero (by norm_num) h₀
    have h₁' : 2*s ≠ 1 := fun e => h₁ ((eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mpr ((mul_comm _ _).trans e))
    filter_upwards [isOpen_ne.mem_nhds h₀',isOpen_ne.mem_nhds h₁'] with v hv hv'
    exact ZMod.differentiableAt_completedLFunction _ v (.inl hv) (.inl hv')
  have hm : AnalyticAt ℂ (fun v : ℂ => 2*v) s := analyticAt_const.mul analyticAt_id
  exact ha.comp hm

theorem analytic_real_power {y : ℝ} (hy : 0 < y) (s : ℂ) :
    AnalyticAt ℂ (fun v : ℂ => (y:ℂ)^v) s := by
  simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')]
  exact (analyticAt_const.mul analyticAt_id).cexp

theorem analytic_phase_at (c : Label N) (s : ℂ) : AnalyticAt ℂ (phase c) s :=
  (analytic_real_power (width_pos c) s).div analyticAt_const
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (width_pos c)).ne')

variable [Fintype (Label N)] (B : Frame N)

theorem analytic_dual_at (i c : Label N) (s : ℂ) :
    AnalyticAt ℂ (fun z => B.dual i z c) s := by
  have ha : AnalyticAt ℂ (fun _ : ℂ => conj (B.U i c)) s := analyticAt_const
  simpa only [Pi.div_def,dual] using ha.div (analytic_phase_at c s) (phase_ne c s)

def regularTail (g : SL(2,ℤ)) (z : ℍ) (s : ℂ) :=
  ∑ i, B.dual i s (gamma0CuspAt N g) * ((factor (B.χ i) s)⁻¹ *
    tail (translate (weight (B.f i)) g) z s)

theorem regularTail_one (g : SL(2,ℤ)) (z : ℍ) : AnalyticAt ℂ (B.regularTail g z) 1 := by
  unfold regularTail
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have h : AnalyticAt ℂ (factor (B.χ i)) 1 :=
    analytic_factor_at _ one_ne_zero (by norm_num)
  exact (B.analytic_dual_at i _ _).mul
    ((h.inv (factor_ne _ (by norm_num) (by norm_num))).mul (tail_analytic _ _ _))

theorem initial_chart (g : SL(2,ℤ)) (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    let y := z.im / R14Mellin.width N g
    R14Mellin.E N g s (g • z) = (y:ℂ)^s + B.diag g s * (y:ℂ)^(1-s) +
      B.regularTail g z s := by
  intro y
  have hw := R14Mellin.width_pos N g
  have hy : 0 < y := div_pos z.im_pos hw
  have he : s ≠ 1/2 := by intro e;rw [e] at hs;norm_num at hs
  have hx (i : Label N) : B.std i s (g • z) =
      B.incoming i s (gamma0CuspAt N g) * (y:ℂ)^s + B.outgoing i s g * (y:ℂ)^(1-s) +
        (factor (B.χ i) s)⁻¹ * tail (translate (weight (B.f i)) g) z s := by
    rw [std,transforms_initial (weight_even _) hs g z,completed,
      ← B.in_eq g i (by linarith) he,outgoing]
    have hc (u : ℂ) : (z.im:ℂ)^u = (R14Mellin.width N g:ℂ)^u * (y:ℂ)^u := by
      rw [← Complex.mul_cpow_ofReal_nonneg hw.le hy.le,←Complex.ofReal_mul,
        show R14Mellin.width N g * y = z.im from mul_div_cancel₀ _ hw.ne']
    rw [hc,hc]
    ring
  rw [B.initial g _ hs,diag,regularTail]
  simp_rw [hx,mul_add,← mul_assoc]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,B.mixed]
  simp

theorem residue (g : SL(2,ℤ)) {R : ℂ}
    (h : Tendsto (fun t : ℝ => ((t:ℂ)-1)*B.diag g (t:ℂ)) (𝓝[>] 1) (𝓝 R)) (z : ℍ) :
    Tendsto (fun t : ℝ => ((t:ℂ)-1)*R14Mellin.E N g (t:ℂ) z) (𝓝[>] 1) (𝓝 R) := by
  obtain ⟨w,rfl⟩ := MulAction.surjective g z
  let y := w.im/R14Mellin.width N g
  have hy : 0 < y := div_pos w.im_pos (R14Mellin.width_pos N g)
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa only [Complex.ofReal_one] using
      (Complex.continuous_ofReal.continuousWithinAt (x:=(1:ℝ)) (s:=Ioi 1)).tendsto
  have hz : Tendsto (fun t : ℝ => (t:ℂ)-1) (𝓝[>] 1) (𝓝 0) := by
    simpa only [sub_self] using ht.sub_const (1:ℂ)
  have hz' : Tendsto (fun t : ℝ => 1-(t:ℂ)) (𝓝[>] 1) (𝓝 0) := by
    simpa only [sub_self] using ht.const_sub (1:ℂ)
  have hv := (hz.mul ((analytic_real_power hy 1).continuousAt.tendsto.comp ht)).add
    (h.mul ((analytic_real_power hy 0).continuousAt.tendsto.comp hz'))
  have hu := hv.add (hz.mul ((B.regularTail_one g w).continuousAt.tendsto.comp ht))
  simp only [zero_mul,Complex.cpow_zero,mul_one,zero_add,add_zero,Function.comp_def] at hu
  apply hu.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hr : 1 < (t:ℂ).re := ht'
  rw [B.initial_chart g w hr]
  change _ = ((t:ℂ)-1)*((y:ℂ)^(t:ℂ)+B.diag g (t:ℂ)*(y:ℂ)^(1-(t:ℂ)) + B.regularTail g w (t:ℂ))
  ring

end
end Goldbach.Dyadic2k.HighModulus.R14.Cusps.Frame
end

/- Source module R14RowsCut

-/
section
open MeasureTheory Filter Set
open scoped UpperHalfPlane MatrixGroups Topology ENNReal
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
noncomputable section

def cut (t y : ℝ) : ℂ := if y ≤ 1 then ((t:ℂ)-1)*(y:ℂ)^(t:ℂ) else 0

theorem cut_nonneg {t y : ℝ} (ht : 1 < t) (hy : 0 < y) : 0 ≤ (cut t y).re := by
  rw [cut]
  split
  · rw [←Complex.ofReal_cpow hy.le,←Complex.ofReal_one,←Complex.ofReal_sub,
      ←Complex.ofReal_mul,Complex.ofReal_re]
    exact mul_nonneg (sub_nonneg.mpr ht.le) (Real.rpow_nonneg hy.le _)
  exact le_rfl

theorem cut_mass {t : ℝ} (ht : 1 < t) :
    (∫ y in Ioi (0:ℝ), (y^2)⁻¹ • cut t y) = 1 := by
  have he : (∫ y in Ioi (0:ℝ), (y^2)⁻¹ • cut t y) =
      ∫ y in Ioi (0:ℝ), (Iic (1:ℝ)).indicator (fun y : ℝ =>
        ((t:ℂ)-1)*(y:ℂ)^((t:ℂ)-2)) y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hn : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
    by_cases h : y ≤ 1
    · rw [Set.indicator_of_mem (mem_Iic.mpr h),cut,ite_eq_left h,Complex.real_smul,
        Complex.ofReal_inv,Complex.ofReal_pow,Complex.cpow_sub _ _ hn,Complex.cpow_two]
      ring
    simp [cut,h]
  have hr : -1 < ((t:ℂ)-2).re := by simp;linarith
  have hn : (t:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.ne')
  rw [he,setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,integral_const_mul,
    ←intervalIntegral.integral_of_le zero_le_one,integral_cpow (Or.inl hr),
    show (t:ℂ)-2+1 = t-1 by ring,Complex.ofReal_zero,Complex.zero_cpow hn,
    Complex.ofReal_one,Complex.one_cpow,sub_zero,mul_div_cancel₀ _ hn]

theorem cut_rescale {t w : ℝ} (ht : 1 < t) (hw : 0 < w) :
    w • (∫ y in Ioi (0:ℝ), (y^2)⁻¹ • cut t (y/w)) = 1 := by
  let H (y : ℝ) := (y^2)⁻¹ • cut t (y/w)
  have hh : (∫ y in Ioi (0:ℝ), H y) = w • ∫ y in Ioi (0:ℝ), H (w*y) := by
    rw [integral_comp_mul_left_Ioi H 0 hw,mul_zero,smul_smul,mul_inv_cancel₀ hw.ne',one_smul]
  change w • (∫ y in Ioi (0:ℝ), H y) = 1
  rw [hh,←integral_smul,←integral_smul,←cut_mass ht]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only [H]
  rw [mul_div_cancel_left₀ _ hw.ne',smul_smul,smul_smul,←sq,mul_pow,
    mul_inv,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hw.ne'),one_mul]

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14RowsStrip

-/
section
open MeasureTheory Filter Set
open scoped UpperHalfPlane MatrixGroups Topology ENNReal Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open R13Mass
open BilateralLocal.Petersson (levelMeasure)
noncomputable section

theorem strip_integral (w : ℝ) (hw : 0 < w) (V : ℝ → ℂ) :
    (∫ z in UpperHalfPlane.re ⁻¹' Ico (0:ℝ) w, V z.im) =
      w • (∫ y in Ioi (0:ℝ), (y^2)⁻¹ • V y) := by
  let D := Ico (0:ℝ) w
  have he : upperCoordinates '' (UpperHalfPlane.re ⁻¹' D) = D ×ˢ Ioi (0:ℝ) := by
    ext p
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz,z.im_pos⟩
    · rintro ⟨hx,hy⟩
      exact ⟨⟨⟨p.1,p.2⟩,hy⟩,hx,rfl⟩
  let G (y : ℝ) := (y^2)⁻¹ • V y
  have hh : (∫ x in D, (1:ℂ)) = w := by
    simp [D,Measure.real,ENNReal.toReal_ofReal hw.le,Complex.real_smul]
  change (∫ z in UpperHalfPlane.re ⁻¹' D, V z.im) = w • (∫ y in Ioi (0:ℝ), G y)
  rw [hyperbolic_setIntegral_coordinates (UpperHalfPlane.continuous_re.measurable measurableSet_Ico),
    he,Complex.real_smul,←hh,Measure.volume_eq_prod,←Measure.prod_restrict,
    ← integral_prod_mul (fun _ : ℝ => (1:ℂ)) G]
  apply integral_congr_ae
  have hmem : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict D).prod (volume.restrict (Ioi (0:ℝ))),
      p ∈ D ×ˢ Ioi (0:ℝ) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioi)
  filter_upwards [hmem] with p hp
  have h : 0 < p.2 := hp.2
  rw [one_mul,coordinateIntegrand,upperFromCoordinates,
    UpperHalfPlane.ofComplex_apply_of_im_pos (z:=⟨p.1,p.2⟩) h]
  rfl

variable (N : ℕ) [NeZero N] (A : SL(2,ℤ))

theorem strip_cut {t : ℝ} (ht : 1 < t) :
    (∫ z in gamma0CuspFullStrip N A, cuspHeightSeed A (fun y => cut t (y / width N A)) z) = 1 := by
  let S := UpperHalfPlane.re ⁻¹' Ico (0:ℝ) (width N A)
  let g := modularPerm A
  have hS : g • S = gamma0CuspFullStrip N A := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      change A⁻¹ • (modularPerm A • p) ∈ cuspWidthStrip N A 0
      rw [modularPerm_smul,inv_smul_smul]
      exact ⟨p.im_pos,hp⟩
    intro hz
    change A⁻¹ • z ∈ cuspWidthStrip N A 0 at hz
    refine ⟨A⁻¹ • z,hz.2,?_⟩
    change modularPerm A • (A⁻¹ • z) = z
    rw [modularPerm_smul,smul_inv_smul]
  have hEmb := (MeasurableEquiv.smul g : ℍ ≃ᵐ ℍ).measurableEmbedding
  have hMap : MeasurePreserving (fun x : ℍ => g • x) (volume.restrict S)
      (volume.restrict (g • S)) := (measurePreserving_smul g volume).restrict_image_emb hEmb S
  rw [← hS,←hMap.integral_comp hEmb]
  have he (z : ℍ) : cuspHeightSeed A (fun y => cut t (y/width N A)) (g • z) =
      cut t (z.im/width N A) := by
    rw [cuspHeightSeed,show g • z = A • z from rfl,inv_smul_smul]
  change (∫ z in S, cuspHeightSeed A (fun y => cut t (y/width N A)) (g • z)) = 1
  simp_rw [he]
  exact (strip_integral _ (width_pos N A) (fun y => cut t (y/width N A))).trans
    (cut_rescale ht (width_pos N A))

theorem cut_unfold {t : ℝ} (ht : 1 < t) :
    Integrable (P N A (cut t)) (levelMeasure N) ∧ (∫ z, P N A (cut t) z ∂levelMeasure N) = 1 := by
  let V (y : ℝ) := cut t (y/width N A)
  have hh := strip_cut N A ht
  have hi : IntegrableOn (cuspHeightSeed A V) (gamma0CuspFullStrip N A) volume := by
    by_contra h
    exact one_ne_zero (hh.symm.trans (integral_undef h))
  have hi' : IntegrableOn (fun z => cuspHeightSeed A V z * star (1:ℂ))
      (gamma0CuspFullStrip N A) volume := by simpa only [star_one,mul_one] using hi
  have h := poincare_unfold_integrable_integral (gamma0_isFundamentalDomain N)
    (gamma0CuspTranslationGroup N A) (gamma0CuspFullStrip_isFundamentalDomain N A)
    _ (rightCosetRep_bijective _) _ (fun _ => (1:ℂ)) (cuspHeightSeed_invariant N A V)
    (fun _ _ => rfl) hi'
  simp only [star_one,mul_one] at h
  exact ⟨h.1,h.2.trans hh⟩

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14RowsLimit

-/
section
open MeasureTheory Filter Set
open scoped UpperHalfPlane MatrixGroups Topology ENNReal
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
noncomputable section
variable (N : ℕ) [NeZero N] (A : SL(2,ℤ))

theorem cut_re {t : ℝ} (ht' : 1 < t) (z : ℍ) : 0 ≤ (P N A (cut t) z).re := by
  let w := A⁻¹ • z
  have he : z = A • w := (smul_inv_smul A z).symm
  rw [he,P_chart]
  by_cases h : Summable (fun q => cut t (ht N A q w))
  · rw [Complex.re_tsum h]
    exact tsum_nonneg fun q => cut_nonneg ht' (ht_pos N A q w)
  rw [tsum_eq_zero_of_not_summable h]
  exact le_rfl

theorem ht_summable_cpow (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun q => (ht N A q z:ℂ)^s) := by
  have h := (R10Petersson.summable_norm_eisensteinLatticeTerm z hs).of_norm.comp_injective
    (row_injective N A)
  refine (h.div_const ((width N A:ℂ)^s)).congr fun q => ?_
  dsimp only [Function.comp_apply,ht]
  rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg (UpperHalfPlane.im_pos _).le
    (width_pos N A).le,ModularGroup.im_smul_eq_div_normSq,R10Petersson.modular_denominator]
  rfl

theorem ht_above (z : ℍ) :
    ∃ S : Finset (Index N A), ∀ q ∉ S, ht N A q z ≤ 1 := by
  have he : ∀ᶠ q in cofinite, ht N A q z ≤ 1 := by
    filter_upwards [(ht_summable N A z).tendsto_cofinite_zero.eventually_le_const zero_lt_one]
      with q hq
    nlinarith
  have hf : Set.Finite {q | ¬ ht N A q z ≤ 1} := he
  exact ⟨hf.toFinset,by simp⟩

theorem cut_limit_chart {z : ℍ} {R : ℂ}
    (h : Tendsto (fun t : ℝ => ((t:ℂ)-1)*E N A (t:ℂ) (A • z)) (𝓝[>] 1) (𝓝 R)) :
    Tendsto (fun t : ℝ => P N A (cut t) (A • z)) (𝓝[>] 1) (𝓝 R) := by
  obtain ⟨S,hS⟩ := ht_above N A z
  let D (q : Index N A) (t : ℝ) :=
    if ht N A q z ≤ 1 then (0:ℂ) else ((t:ℂ)-1)*(ht N A q z:ℂ)^(t:ℂ)
  have hD (q : Index N A) : Tendsto (D q) (𝓝[>] 1) (𝓝 0) := by
    unfold D
    by_cases hq : ht N A q z ≤ 1
    · simpa only [ite_eq_left hq] using (tendsto_const_nhds (x:=(0:ℂ)) (f:=𝓝[>] (1:ℝ)))
    have hn : (ht N A q z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos N A q z).ne'
    have hc : Continuous (fun t : ℝ => ((t:ℂ)-1)*(ht N A q z:ℂ)^(t:ℂ)) := by
      simp_rw [Complex.cpow_def_of_ne_zero hn]
      fun_prop
    simpa [hq,ContinuousWithinAt] using (hc.continuousAt (x:=1)).continuousWithinAt (s:=Ioi 1)
  have hDs : Tendsto (fun t => ∑ q ∈ S, D q t) (𝓝[>] 1) (𝓝 0) := by
    simpa using tendsto_finsetSum S (fun q _ => hD q)
  refine (show Tendsto (fun t : ℝ => ((t:ℂ)-1)*E N A (t:ℂ) (A • z) - ∑ q ∈ S, D q t)
      (𝓝[>] 1) (𝓝 R) by simpa using h.sub hDs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hz (q : Index N A) (hq : q ∉ S) : D q t = 0 := ite_eq_left (hS q hq)
  have hs := (ht_summable_cpow N A z (s:=(t:ℂ)) ht').mul_left ((t:ℂ)-1)
  have hz' : (∑' q, D q t) = ∑ q ∈ S, D q t := tsum_eq_sum hz
  have hds : Summable (fun q => D q t) := summable_of_ne_finset_zero hz
  rw [E,P_chart,P_chart,←tsum_mul_left,←hz',←hs.tsum_sub hds]
  exact tsum_congr fun q => by unfold cut D;split <;> simp

theorem cut_limit (z : ℍ) {R : ℂ}
    (h : Tendsto (fun t : ℝ => ((t:ℂ)-1)*E N A (t:ℂ) z) (𝓝[>] 1) (𝓝 R)) :
    Tendsto (fun t : ℝ => P N A (cut t) z) (𝓝[>] 1) (𝓝 R) := by
  rw [←smul_inv_smul A z] at h ⊢
  exact cut_limit_chart N A h

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14RowsFatou

-/
section
open MeasureTheory Filter Set
open scoped UpperHalfPlane MatrixGroups Topology ENNReal
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open BilateralLocal.Petersson (levelMeasure)
noncomputable section

theorem residue_le (N : ℕ) [NeZero N] (A : SL(2,ℤ)) {R : ℂ}
    (h : ∀ z, Tendsto (fun t : ℝ => ((t:ℂ)-1)*E N A (t:ℂ) z) (𝓝[>] 1) (𝓝 R)) :
    R.re * (levelMeasure N).real univ ≤ 1 := by
  let μ := levelMeasure N
  let f (t : ℝ) (z : ℍ) : ℝ≥0∞ := if 1 < t then ENNReal.ofReal (P N A (cut t) z).re else 0
  have hm (t : ℝ) : AEMeasurable (f t) μ := by
    unfold f
    by_cases ht : 1 < t
    · simp only [ite_eq_left ht]
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        (cut_unfold N A ht).1.re.aestronglyMeasurable.aemeasurable
    simp only [ite_eq_right ht]
    exact aemeasurable_const
  have hf (z : ℍ) : Tendsto (fun t => f t z) (𝓝[>] 1) (𝓝 (ENNReal.ofReal R.re)) := by
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Complex.continuous_re.continuousAt.tendsto.comp (cut_limit N A z (h z)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ite_eq_left ht).symm
  have hi : Tendsto (fun t => ∫⁻ z, f t z ∂μ) (𝓝[>] 1) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 1 < t := ht
    obtain ⟨hint,he⟩ := cut_unfold N A ht'
    simp only [f,ite_eq_left ht']
    change 1 = ∫⁻ z, ENNReal.ofReal (RCLike.re (P N A (cut t) z)) ∂levelMeasure N
    rw [←ofReal_integral_eq_lintegral_ofReal hint.re (Eventually.of_forall (cut_re N A ht')),
      integral_re hint,he,RCLike.re_to_complex,Complex.one_re,ENNReal.ofReal_one]
  have he : ENNReal.ofReal R.re * μ univ ≤ 1 := by
    rw [←lintegral_const]
    calc
      _ = ∫⁻ z, liminf (fun t => f t z) (𝓝[>] 1) ∂μ :=
        lintegral_congr fun z => (hf z).liminf_eq.symm
      _ ≤ _ := (lintegral_liminf_le' (u:=𝓝[>] (1:ℝ)) hm).trans_eq hi.liminf_eq
  have hreal := ENNReal.toReal_mono ENNReal.one_ne_top he
  rw [ENNReal.toReal_mul,ENNReal.toReal_one] at hreal
  have hx : R.re ≤ (ENNReal.ofReal R.re).toReal := by
    by_cases hR : 0 ≤ R.re
    · exact (ENNReal.toReal_ofReal hR).ge
    exact (le_of_not_ge hR).trans ENNReal.toReal_nonneg
  exact (mul_le_mul_of_nonneg_right hx ENNReal.toReal_nonneg).trans hreal

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R13ContSchur

-/
section
open MeasureTheory Set Filter
open scoped ENNReal UpperHalfPlane ComplexConjugate InnerProductSpace Topology
namespace Goldbach.Dyadic2k.HighModulus.R13
open BilateralLocal BilateralLocal.Petersson
noncomputable section

structure Schur {X : Type} [MeasurableSpace X] (μ : Measure X)
    (K : X → X → ℂ) (M : ℝ) : Prop where
  joint : Measurable (Function.uncurry K)
  symm : ∀ x y, K x y = K y x
  row : ∀ x, ∃ B : ℝ, ∀ y, ‖K x y‖ ≤ B
  pos : 0 ≤ M
  mass : ∀ x, (∫ y, ‖K x y‖ ∂μ) = M

def smoothRow {X : Type} [MeasurableSpace X] (μ : Measure X)
    (K : X → X → ℂ) (f : X → ℂ) (x : X) : ℂ := ∫ y, K x y * f y ∂μ

namespace Schur

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {K : X → X → ℂ} {M : ℝ} {f : X → ℂ} (h : Schur μ K M)

include h
theorem meas [SFinite μ] (hf : Measurable f) :
    Measurable (smoothRow μ K f) :=
  ((h.joint.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable

variable [IsFiniteMeasure μ]

theorem int (x : X) : Integrable (K x) μ := by
  obtain ⟨B,hB⟩ := h.row x
  exact (integrable_const B).mono' h.joint.of_uncurry_left.aestronglyMeasurable
    (Eventually.of_forall hB)

theorem bounded {A : ℝ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ A) (x : X) :
    ‖smoothRow μ K f x‖ ≤ M * A := by
  have hi := (h.int x).mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hb)
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono hi.norm ((h.int x).norm.mul_const A) (fun y => ?_)).trans ?_
  · change ‖K x y * f y‖ ≤ ‖K x y‖ * A
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _)
  · rw [integral_mul_const,h.mass]

theorem product {g : X → ℝ} (hg : Measurable g) (hi : Integrable g μ) :
    Integrable (fun p : X × X => ‖K p.1 p.2‖ * g p.2) (μ.prod μ) := by
  apply (integrable_prod_iff' (h.joint.norm.mul (hg.comp measurable_snd)).aestronglyMeasurable).mpr
  constructor
  · refine Eventually.of_forall fun y => ?_
    simp only [Function.uncurry,Function.comp_def,Pi.mul_apply,h.symm _ y]
    exact (h.int y).norm.mul_const _
  · simp only [Function.uncurry,Function.comp_def,Pi.mul_apply,norm_mul,norm_norm,integral_mul_const]
    have he (y) : (∫ x, ‖K x y‖ ∂μ) = M := by
      simp_rw [h.symm _ y,h.mass]
    simp_rw [he]
    exact hi.norm.const_mul M

theorem point (hf : Measurable f) (hi : MemLp f 2 μ) (x : X) :
    ‖smoothRow μ K f x‖^2 ≤ M * (∫ y, ‖K x y‖ * ‖f y‖^2 ∂μ) := by
  let D (y : X) := ‖K x y‖
  let E (y : X) := ‖K x y‖ * ‖f y‖^2
  obtain ⟨B,hB⟩ := h.row x
  have he : Integrable E μ :=
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hi).bdd_mul
      (h.int x).norm.aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [norm_norm]
        exact hB y)
  have hm : Measurable (fun y => K x y * f y) := h.joint.of_uncurry_left.mul hf
  have hp (y : X) : 0 ≤ E y := by unfold E; positivity
  have hq := integrated_majorant (D:=D) (E:=E) (h.int x).norm he
    (fun y => norm_nonneg _) hp (h.mass x).le le_rfl zero_le_one hm.aestronglyMeasurable
    (Eventually.of_forall fun y => by
      simp only [D,E,one_mul,norm_mul,Real.sqrt_mul (norm_nonneg _),
        Real.sqrt_sq (norm_nonneg _),← mul_assoc,Real.mul_self_sqrt (norm_nonneg _),le_refl])
  have hh := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_integral_le_integral_norm _).trans hq.2) 2
  rw [one_mul,mul_pow,Real.sq_sqrt h.pos,Real.sq_sqrt (integral_nonneg hp)] at hh
  exact hh

theorem estimate (hf : Measurable f) (hi : MemLp f 2 μ) :
    MemLp (smoothRow μ K f) 2 μ ∧
    (∫ x, ‖smoothRow μ K f x‖^2 ∂μ) ≤ M^2 * (∫ x, ‖f x‖^2 ∂μ) := by
  have h₂ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hi
  have hj := h.product (hf.norm.pow_const 2) h₂
  have hn := (h.meas hf).norm.pow_const 2
  have hu := hj.integral_prod_left.const_mul M
  have hm : Integrable (fun x => ‖smoothRow μ K f x‖^2) μ :=
    hu.mono' hn.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h.point hf hi x)
  refine ⟨(memLp_two_iff_integrable_sq_norm (h.meas hf).aestronglyMeasurable).mpr hm,
    (integral_mono hm hu (h.point hf hi)).trans ?_⟩
  rw [integral_const_mul,integral_integral_swap
    (f := fun x y => ‖K x y‖ * ‖f y‖^2) hj]
  have he (y) : (∫ x, ‖K x y‖ ∂μ) = M := by
    simp_rw [h.symm _ y,h.mass]
  simp_rw [integral_mul_const,he,integral_const_mul]
  exact le_of_eq (by ring)

theorem norm_bound {P Q : Lp ℂ 2 μ} (hf : Measurable f) (hp : (P : X → ℂ) =ᵐ[μ] f)
    (hq : (Q : X → ℂ) =ᵐ[μ] smoothRow μ K f) : ‖Q‖ ≤ M * ‖P‖ := by
  have hb := (h.estimate hf ((Lp.memLp P).ae_eq hp)).2
  rw [← (norm_sq_of_ae P hp).2,← (norm_sq_of_ae Q hq).2,← mul_pow] at hb
  exact le_of_sq_le_sq hb (mul_nonneg h.pos (norm_nonneg _))

omit [IsFiniteMeasure μ] in
theorem action_sub {g : X → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
    smoothRow μ K (f-g) = smoothRow μ K f - smoothRow μ K g := by
  funext x
  obtain ⟨B,hB⟩ := h.row x
  have hi := h.joint.of_uncurry_left (x:=x)
  simp only [smoothRow,Pi.sub_apply,mul_sub]
  exact integral_sub (hf.bdd_mul hi.aestronglyMeasurable (Eventually.of_forall hB))
    (hg.bdd_mul hi.aestronglyMeasurable (Eventually.of_forall hB))

end Schur
end
end Goldbach.Dyadic2k.HighModulus.R13
end

/- Source module R13ContLimit

-/
section
open MeasureTheory Set Filter
open scoped ENNReal UpperHalfPlane ComplexConjugate InnerProductSpace Topology
namespace Goldbach.Dyadic2k.HighModulus.R13
open BilateralLocal.Petersson
noncomputable section

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {K : X → X → ℂ} {M : ℝ} {f : X → ℂ}

theorem bounded_approx (hf : Measurable f) (P : Lp ℂ 2 μ) (hp : (P : X → ℂ) =ᵐ[μ] f) :
    ∃ (f' : ℕ → X → ℂ) (P' : ℕ → Lp ℂ 2 μ), Tendsto P' atTop (𝓝 P) ∧
      ∀ n, Measurable (f' n) ∧ (∀ x, ‖f' n x‖ ≤ n) ∧ (P' n : X → ℂ) =ᵐ[μ] f' n := by
  let S (n : ℕ) := {x | ‖f x‖ ≤ n}
  have hs (n : ℕ) : MeasurableSet (S n) := measurableSet_le hf.norm measurable_const
  let g (n) := (S n).indicator f
  have hm (n) : Measurable (g n) := hf.indicator (hs n)
  have hi (n) : MemLp (g n) 2 μ := ((Lp.memLp P).ae_eq hp).indicator ((hs n).nullMeasurableSet)
  let Q (n) := (hi n).toLp (g n)
  have hQ (n) : (Q n : X → ℂ) =ᵐ[μ] g n := (hi n).coeFn_toLp
  refine ⟨g,Q,?_,fun n => ⟨hm n,?_,hQ n⟩⟩
  · let R (n : ℕ) (x : X) := ‖g n x - f x‖^2
    have hR : Tendsto (fun n => ∫ x, R n x ∂μ) atTop (𝓝 0) := by
      rw [← integral_zero X ℝ (μ:=μ)]
      apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖^2)
        (fun n => ((hm n).sub hf).norm.pow_const 2 |>.aestronglyMeasurable)
        (norm_sq_of_ae P hp).1
      · intro n
        filter_upwards with x
        dsimp only [R,g]
        by_cases hx : x ∈ S n <;> simp [hx,Real.norm_of_nonneg (sq_nonneg _)]
      · filter_upwards with x
        apply tendsto_const_nhds.congr'
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖f x‖)]
          with n hn
        simp [g,show x ∈ S n from hn]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hh := hR.sqrt
    rw [Real.sqrt_zero] at hh
    refine hh.congr (fun n => ?_)
    have he : ((Q n-P : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] (g n-f) :=
      (Lp.coeFn_sub _ _).trans ((hQ n).sub hp)
    change Real.sqrt (∫ x, ‖(g n-f) x‖^2 ∂μ) = _
    rw [← (norm_sq_of_ae _ he).2,Real.sqrt_sq (norm_nonneg _)]
  · intro x
    by_cases hx : x ∈ S n
    · unfold g
      rw [indicator_of_mem hx]
      exact hx
    · simp [g,hx]

theorem ae_limit_mul {U V : Lp ℂ 2 μ} {u v : ℕ → Lp ℂ 2 μ}
    (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V)) (a : X → ℂ)
    (he : ∀ n, ∀ᵐ x ∂μ, v n x = a x * u n x) :
    ∀ᵐ x ∂μ, V x = a x * U x := by
  obtain ⟨b,hb,hu'⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hv' : Tendsto (v ∘ b) atTop (𝓝 V) := hv.comp hb.tendsto_atTop
  obtain ⟨c,hc,hv''⟩ := (tendstoInMeasure_of_tendsto_Lp hv').exists_seq_tendsto_ae
  filter_upwards [hu',hv'',ae_all_iff.mpr he] with x hx hy hxy
  have h : Tendsto (fun n => a x * u (b (c n)) x) atTop (𝓝 (a x * U x)) :=
    (hx.comp hc.tendsto_atTop).const_mul _
  exact tendsto_nhds_unique hy (h.congr (fun n => (hxy _).symm))

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  [IsFiniteMeasure μ]

theorem Schur.transport (h : Schur μ K M)
    (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (a : Ω → ℂ)
    (hA : ∀ g : X → ℂ, Measurable g → (∃ B : ℝ, ∀ x, ‖g x‖ ≤ B) →
      ∀ U V : Lp ℂ 2 μ, (U : X → ℂ) =ᵐ[μ] g → (V : X → ℂ) =ᵐ[μ] smoothRow μ K g →
        ∀ᵐ i ∂ν, A V i = a i * A U i)
    (hf : Measurable f) {P Q : Lp ℂ 2 μ} (hp : (P : X → ℂ) =ᵐ[μ] f)
    (hq : (Q : X → ℂ) =ᵐ[μ] smoothRow μ K f) :
    ∀ᵐ i ∂ν, A Q i = a i * A P i := by
  obtain ⟨g,U,hu,hg⟩ := bounded_approx hf P hp
  have hi (n) := (Lp.memLp (U n)).ae_eq (hg n).2.2
  have hm (n) := (h.estimate (hg n).1 (hi n)).1
  let V (n) := (hm n).toLp _
  have he (n) : (V n : X → ℂ) =ᵐ[μ] smoothRow μ K (g n) := (hm n).coeFn_toLp
  have hv : Tendsto V atTop (𝓝 Q) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hh := (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul M
    rw [mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun n => norm_nonneg _) (fun n => ?_)
    apply h.norm_bound (P := U n - P) ((hg n).1.sub hf)
      ((Lp.coeFn_sub _ _).trans ((hg n).2.2.sub hp))
    rw [h.action_sub ((hi n).integrable (by norm_num))
      (((Lp.memLp P).ae_eq hp).integrable (by norm_num))]
    exact (Lp.coeFn_sub _ _).trans ((he n).sub hq)
  exact ae_limit_mul (A.continuous.continuousAt.tendsto.comp hu)
    (A.continuous.continuousAt.tendsto.comp hv) a
    (fun n => hA _ (hg n).1 ⟨n,(hg n).2.1⟩ _ _ (hg n).2.2 (he n))

end
end Goldbach.Dyadic2k.HighModulus.R13
end

/- Source module R13ContTransfer

-/
section
open MeasureTheory Set Filter
open scoped ENNReal UpperHalfPlane ComplexConjugate InnerProductSpace Topology
namespace Goldbach.Dyadic2k.HighModulus.R13
open BilateralLocal.Petersson R9MS
noncomputable section

variable {N : ℕ} [NeZero N] {K : ℍ → ℍ → ℂ} {M : ℝ}
  {F G : ℍ → ℂ} {a : ℂ}

theorem Schur.coefficient (h : Schur (levelMeasure N) K M)
    (hf : Measurable F) (hi : Integrable F (levelMeasure N))
    (hF : ∀ z, coeff N (K z) F = a * conj (F z))
    (hG : Measurable G) (hb : ∃ A : ℝ, ∀ z, ‖G z‖ ≤ A) :
    coeff N (smoothRow (levelMeasure N) K G) F = a * coeff N G F := by
  let μ := levelMeasure N
  let _ := r12_spec_level_finite N
  obtain ⟨A,hA⟩ := hb
  let R (z w : ℍ) := K z w * G w * conj (F z)
  have hm : Measurable (Function.uncurry R) := (h.joint.mul (hG.comp measurable_snd)).mul
    (Complex.continuous_conj.measurable.comp (hf.comp measurable_fst))
  have hr : Integrable (Function.uncurry R) (μ.prod μ) := by
    apply ((h.product hf.norm hi.norm).swap.const_mul A).mono' hm.aestronglyMeasurable
    filter_upwards with p
    change ‖K p.1 p.2 * G p.2 * conj (F p.1)‖ ≤ A * (‖K p.2 p.1‖ * ‖F p.1‖)
    rw [norm_mul,norm_mul,Complex.norm_conj,h.symm p.2 p.1,← mul_assoc A,mul_comm A]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hA _) (norm_nonneg _)) (norm_nonneg _)
  calc
    _ = ∫ z, ∫ w, R z w ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [smoothRow,← integral_mul_const]
    _ = ∫ w, ∫ z, R z w ∂μ ∂μ := integral_integral_swap hr
    _ = _ := by
      rw [coeff,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with w
      have he (z : ℍ) : R z w = G w * (K w z * conj (F z)) := by
        unfold R
        rw [h.symm]
        ring
      simp_rw [he]
      rw [integral_const_mul]
      change G w * coeff N (K w) F = _
      rw [hF]
      ring

omit [NeZero N] in
theorem Schur.eigen (hK : ∀ z w, conj (K z w) = K z w)
    (hF : ∀ z, coeff N (K z) F = a * conj (F z)) :
    smoothRow (levelMeasure N) K F = conj a • F := by
  funext z
  have h := congrArg (starRingEnd ℂ) (hF z)
  rw [coeff,← integral_conj,map_mul,starRingEnd_self_apply] at h
  simp only [map_mul,hK,starRingEnd_self_apply] at h
  exact h

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {B : Ω → ℍ → ℂ}
    (J : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (levelMeasure N))
    (hJ : ∀ G : ℍ → ℂ, Measurable G → (∃ A : ℝ, ∀ z, ‖G z‖ ≤ A) →
      ∀ P : Lp ℂ 2 (levelMeasure N), (P : ℍ → ℂ) =ᵐ[levelMeasure N] G →
      (J.toContinuousLinearMap.adjoint P : Ω → ℂ) =ᵐ[ν] fun i => coeff N G (B i))

include hJ in
theorem adjoint_eigen (h : Schur (levelMeasure N) K M)
    (hK : ∀ z w, conj (K z w) = K z w)
    (hF : ∀ z, coeff N (K z) F = a * conj (F z))
    (hf : Measurable F) {P : Lp ℂ 2 (levelMeasure N)}
    (hp : (P : ℍ → ℂ) =ᵐ[levelMeasure N] F) (m : Ω → ℂ)
    (hm : ∀ᵐ i ∂ν, Measurable (B i) ∧ Integrable (B i) (levelMeasure N) ∧
      ∀ z, coeff N (K z) (B i) = m i * conj (B i z)) :
    ∀ᵐ i ∂ν, conj a = m i ∨ J.toContinuousLinearMap.adjoint P i = 0 := by
  let _ := r12_spec_level_finite N
  let A := J.toContinuousLinearMap.adjoint
  have hA : ∀ g : ℍ → ℂ, Measurable g → (∃ C : ℝ, ∀ z, ‖g z‖ ≤ C) →
      ∀ U V : Lp ℂ 2 (levelMeasure N), (U : ℍ → ℂ) =ᵐ[levelMeasure N] g →
        (V : ℍ → ℂ) =ᵐ[levelMeasure N] smoothRow (levelMeasure N) K g →
          ∀ᵐ i ∂ν, A V i = m i * A U i := by
    intro g hg hC U V hu hv
    have hb : ∃ C : ℝ, ∀ z, ‖smoothRow (levelMeasure N) K g z‖ ≤ C := by
      obtain ⟨C,hC⟩ := hC
      exact ⟨M*C,h.bounded hg hC⟩
    filter_upwards [hJ _ hg hC _ hu,hJ _ (h.meas hg) hb _ hv,hm] with i hi hj hi'
    exact hj.trans ((h.coefficient hi'.1 hi'.2.1 hi'.2.2 hg hC).trans (congrArg (m i * ·) hi.symm))
  have hQ : ((conj a • P : Lp ℂ 2 (levelMeasure N)) : ℍ → ℂ) =ᵐ[levelMeasure N]
      smoothRow (levelMeasure N) K F := by
    rw [Schur.eigen hK hF]
    exact (Lp.coeFn_smul _ _).trans (hp.const_smul _)
  have h' := h.transport A m hA hf hp hQ
  rw [map_smul] at h'
  filter_upwards [h',Lp.coeFn_smul (conj a) (A P)] with i hi hi'
  rw [hi',Pi.smul_apply,smul_eq_mul] at hi
  exact or_iff_not_imp_right.mpr (fun hx => mul_right_cancel₀ hx hi)

end
end Goldbach.Dyadic2k.HighModulus.R13
end

/- Source module R13ContNarrow

-/
section
open MeasureTheory Set Filter
open scoped ENNReal UpperHalfPlane ComplexConjugate InnerProductSpace Topology
namespace Goldbach.Dyadic2k.HighModulus.R13
open BilateralLocal.Petersson R9MS R13Narrow
noncomputable section

variable {N : ℕ} {T : ℝ}

theorem narrow_real (N : ℕ) (T : ℝ) (z w : ℍ) :
    (‖r11SpecOrbit N (r13Narrow T) z w‖ : ℂ) = r11SpecOrbit N (r13Narrow T) z w := by
  let f (γ : Gamma0Perm N) := r13Narrow T ((r11SpecD (γ • w) z-1)/2)
  have he (γ) : (‖f γ‖ : ℂ) = f γ := by
    unfold f r13Narrow
    by_cases h : ((r11SpecD (γ • w) z-1)/2) ∈ Icc 0 ((r13Radius T)^2) <;> simp [h]
  have hs : ((∑' γ, ‖f γ‖ : ℝ) : ℂ) = r11SpecOrbit N (r13Narrow T) z w := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr he
  rw [← hs,Complex.norm_real,Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]

theorem narrow_schur (N : ℕ) [NeZero N] (hT : 0 ≤ T) :
    ∃ M, Schur (levelMeasure N) (r11SpecOrbit N (r13Narrow T)) M := by
  let k := r13Narrow T
  have hk : R12SpecDecay k := r13_narrow_decay hT
  have he (z : ℍ) : (∫ w, ‖r11SpecOrbit N k z w‖ ∂levelMeasure N) =
      (r12Abel k (Complex.I/2)).re := by
    rw [← R13Spec.constant N hk z]
    have hm : (∫ w, (‖r11SpecOrbit N k z w‖ : ℂ) ∂levelMeasure N) =
        ∫ w, r11SpecOrbit N k z w ∂levelMeasure N :=
      integral_congr_ae (Eventually.of_forall (narrow_real N T z))
    rw [← hm,integral_complex_ofReal,Complex.ofReal_re]
  refine ⟨_,r12_spec_joint N hk,r12_spec_orbit_symm N k,fun x => ?_,?_,he⟩
  · obtain ⟨B,_,hB⟩ := r12_spec_sup N hk (isCompact_singleton (x:=x))
    exact ⟨B,hB _ (mem_singleton _)⟩
  · rw [← he UpperHalfPlane.I]
    exact integral_nonneg fun _ => norm_nonneg _

theorem narrow_fold_real (T t u : ℝ) :
    fold T (t:ℂ) u = Real.cos (2*t*u) * (2*Real.sqrt ((r13Radius T)^2-Real.sinh u ^ 2)) := by
  simp [fold_eq]

private theorem small_angle {u b : ℝ} (hT : 0 ≤ T) (_hb : 0 ≤ b) (hb' : b ≤ T)
    (hu : |u| ≤ r13Radius T) : 2*b*|u| ≤ Real.pi := by
  apply le_trans (b:=2*T*r13Radius T)
  · gcongr
  · rw [r13Radius,← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]

private theorem real_cos_abs {a : ℝ} (ha : 0 ≤ a) (u : ℝ) :
    Real.cos (2*a*u) = Real.cos (2*a*|u|) := by
  rw [← Real.cos_abs (2*a*u), abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*a)]

theorem narrow_decreasing (hT : 0 ≤ T) :
    StrictAntiOn (fun t : ℝ => (r12Abel (r13Narrow T) (t:ℂ)).re) (Icc 0 T) := by
  intro a ha b hb hab
  have h₁ := integral_fold hT (a:ℂ)
  have h₂ := integral_fold hT (b:ℂ)
  let L (u : ℝ) := fold T (a:ℂ) u - fold T (b:ℂ) u
  have hc : Continuous L := by
    unfold L
    simp_rw [narrow_fold_real]
    fun_prop
  have hn (u : ℝ) : 0 ≤ L u := by
    rcases le_or_gt |u| (r13Radius T) with hu|hu
    · unfold L
      rw [narrow_fold_real,narrow_fold_real,real_cos_abs ha.1,real_cos_abs hb.1,
        sub_nonneg]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.cos_le_cos_of_nonneg_of_le_pi
      · exact mul_nonneg (mul_nonneg (by norm_num) ha.1) (abs_nonneg _)
      · exact small_angle hT hb.1 hb.2 hu
      · gcongr
    · have hnu : r13Radius T < |-u| := by rwa [abs_neg]
      simp only [L,fold,zero hT _ hu,zero hT _ hnu,sub_self,le_refl]
  let u := r13Radius T/4
  have hd := r13_radius_pos hT
  have hu : 0 < u := by unfold u; positivity
  have hv : |u| ≤ r13Radius T := by rw [abs_of_pos hu]; unfold u; linarith
  have hpos : 0 < L u := by
    have hs := pow_le_pow_left₀ (abs_nonneg _)
      (sinh_small hT (show |u| ≤ r13Radius T/4 from (abs_of_pos hu).le)) 2
    rw [sq_abs] at hs
    have h₀ : 0 < (r13Radius T)^2 - Real.sinh u ^ 2 := by nlinarith
    unfold L
    rw [narrow_fold_real,narrow_fold_real,real_cos_abs ha.1,real_cos_abs hb.1,sub_pos]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    exact Real.cos_lt_cos_of_nonneg_of_le_pi
      (mul_nonneg (mul_nonneg (by norm_num) ha.1) (abs_nonneg _))
      (small_angle hT hb.1 hb.2 hv)
      (mul_lt_mul_of_pos_right (by linarith) (abs_pos.mpr hu.ne'))
  have hi : 0 < ∫ u, L u := integral_pos_of_integrable_nonneg_ne_zero hc
    (h₁.1.sub h₂.1) hn hpos.ne'
  unfold L at hi
  rw [integral_sub h₁.1 h₂.1] at hi
  change (r12Abel (r13Narrow T) (b:ℂ)).re < (r12Abel (r13Narrow T) (a:ℂ)).re
  rw [← h₂.2,← h₁.2]
  linarith

end
end Goldbach.Dyadic2k.HighModulus.R13
end

/- Source module R13ContOmega

-/
section
open MeasureTheory Set Filter
open scoped ENNReal UpperHalfPlane ComplexConjugate InnerProductSpace Topology
namespace Goldbach.Dyadic2k.HighModulus.R13
open BilateralLocal.Petersson R9MS
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N : ℕ} [NeZero N]
    {B : Ω → ℍ → ℂ}
    (J : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (levelMeasure N))
    (hJ : ∀ G : ℍ → ℂ, Measurable G → (∃ A : ℝ, ∀ z, ‖G z‖ ≤ A) →
      ∀ P : Lp ℂ 2 (levelMeasure N), (P : ℍ → ℂ) =ᵐ[levelMeasure N] G →
      (J.toContinuousLinearMap.adjoint P : Ω → ℂ) =ᵐ[ν] fun i => coeff N G (B i))
    (q : R9Plane ν) (hB : ∀ b : q.C, ∃ k, PhysicalPair N (q.family B b) (q.family B b) k)
    (u : Ω → ℝ) (hu : ∀ b t, 0 < t → u (q.e b t) = t) (huM : Measurable u)

include hu huM in
theorem plane_null (x : ℝ) : ∀ᵐ i ∂ν, u i ≠ x := by
  have hm : MeasurableSet {i | ¬u i ≠ x} := by
    simp only [not_not]
    exact measurableSet_eq_fun huM measurable_const
  rw [ae_iff,q.push,Measure.sum_apply _ hm]
  apply ENNReal.tsum_eq_zero.mpr
  intro b
  rw [Measure.map_apply (q.measAxis b) hm,Measure.restrict_apply (hm.preimage (q.measAxis b))]
  apply measure_mono_null _ (measure_singleton x)
  intro t ht
  have he : u (q.e b t) = x := not_not.mp ht.1
  exact (hu b t ht.2).symm.trans he

include hu huM in
theorem multiplier_null {T : ℝ} (hT : 0 ≤ T) (a : ℂ) :
    ∀ᵐ i ∂ν, u i ∈ Icc 0 T → a ≠ r12Abel (r13Narrow T) (u i:ℂ) := by
  by_cases h : ∃ x ∈ Icc (0:ℝ) T, a = r12Abel (r13Narrow T) (x:ℂ)
  · obtain ⟨x,hx,ha⟩ := h
    filter_upwards [plane_null q u hu huM x] with i hi
    intro hi' he
    exact hi ((narrow_decreasing hT).injOn hi' hx (congrArg Complex.re (he.symm.trans ha)))
  · exact Eventually.of_forall fun i hi he => h ⟨_,hi,he⟩

def CommonEigen (N : ℕ) (F : ℍ → ℂ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ a : ℂ, ∀ z, coeff N (r11SpecOrbit N (r13Narrow T) z) F = a * conj (F z)

include hJ hB hu huM in
theorem adjoint_zero_eigen {F : ℍ → ℂ} (hf : Measurable F) (he : CommonEigen N F)
    {P : Lp ℂ 2 (levelMeasure N)} (hP : (P : ℍ → ℂ) =ᵐ[levelMeasure N] F) :
    J.toContinuousLinearMap.adjoint P = 0 := by
  let U := J.toContinuousLinearMap.adjoint P
  have hh (j : ℕ) : ∀ᵐ i ∂ν.restrict (q.D j), U i = 0 := by
    let T := q.hi j
    have hT : 0 ≤ T := by unfold T R9Plane.hi; positivity
    obtain ⟨M,hk⟩ := narrow_schur N hT
    obtain ⟨a,hf'⟩ := he T hT
    let m (i : Ω) := r12Abel (r13Narrow T) (u i:ℂ)
    have hm : ∀ᵐ i ∂ν, Measurable (B i) ∧ Integrable (B i) (levelMeasure N) ∧
         ∀ z, coeff N (r11SpecOrbit N (r13Narrow T) z) (B i) = m i * conj (B i z) := by
      filter_upwards [q.full] with i hi
      obtain ⟨b,t,ht,rfl⟩ := hi
      obtain ⟨_,hb⟩ := hB b
      refine ⟨hb.1.meas.of_uncurry_left (x:=t), hb.integrable ht,fun z => ?_⟩
      unfold m
      rw [hu b t ht]
      exact R13Spec.physical (r13_narrow_decay hT) hb ht z
    have hK (z w) : conj (r11SpecOrbit N (r13Narrow T) z w) = r11SpecOrbit N (r13Narrow T) z w := by
      rw [← narrow_real N T z w,Complex.conj_ofReal]
    have ht := adjoint_eigen J hJ hk hK hf' hf hP m hm
    filter_upwards [ae_restrict_of_ae ht, ae_restrict_of_ae (multiplier_null q u hu huM hT (conj a)),
      ae_restrict_mem (q.meas j)] with i h₁ h₂ h₃
    apply h₁.resolve_left (h₂ ?_)
    obtain ⟨t,ht,rfl⟩ := h₃
    have ht' := (q.pos j).trans_le ht.1
    rw [hu _ _ ht']
    exact ⟨ht'.le,ht.2⟩
  have ha : ∀ᵐ i ∂ν, ∀ j, i ∈ q.D j → U i = 0 :=
    ae_all_iff.mpr fun j => (ae_restrict_iff' (q.meas j)).mp (hh j)
  apply Lp.ext
  filter_upwards [ha,q.cover,Lp.coeFn_zero ℂ 2 ν] with i hi hc hz
  obtain ⟨j,hj⟩ := hc
  exact (hi j hj).trans hz.symm

include hJ hB hu huM in
theorem orth_cont_eigen {F : ℍ → ℂ} (hf : Measurable F) (he : CommonEigen N F)
    {P : Lp ℂ 2 (levelMeasure N)} (hP : (P : ℍ → ℂ) =ᵐ[levelMeasure N] F)
    (U : Lp ℂ 2 ν) : ⟪J U,P⟫_ℂ = 0 := by
  have h₀ := adjoint_zero_eigen J hJ q hB u hu huM hf he hP
  exact (J.toContinuousLinearMap.adjoint_inner_right U P).symm.trans (by rw [h₀,inner_zero_right])

end
end Goldbach.Dyadic2k.HighModulus.R13
end

/- Source module R13ContOrth

-/
section
open MeasureTheory Set Filter
open scoped ENNReal UpperHalfPlane ComplexConjugate InnerProductSpace Topology
namespace Goldbach.Dyadic2k.HighModulus.R13
open BilateralLocal.Petersson R9MS R13Mass
noncomputable section

variable {N : ℕ} [NeZero N]

theorem common_one (N : ℕ) [NeZero N] : CommonEigen N (fun _ => 1) := by
  intro T hT
  refine ⟨r12Abel (r13Narrow T) (Complex.I/2),fun z => ?_⟩
  simpa only [coeff,map_one,mul_one] using R13Spec.constant N (r13_narrow_decay hT) z

theorem common_cusp (B : HilbertBasis (CuspMaassIndex N) ℂ (cuspMassSubmodule N))
    (hB : ∀ j, B j ∈ cuspResolventEigenspace N j.1.val)
    (j : CuspMaassIndex N) (f : CuspMaassRepresentative N (j.1.val⁻¹-1) (B j)) :
    CommonEigen N f.value := by
  let _ : IsFiniteMeasure (cuspDomainMeasure N) := r12_spec_level_finite N
  have hi : Integrable f.value (levelMeasure N) := f.smooth.memLp.integrable (by norm_num)
  intro T hT
  by_cases h : ∃ t : ℝ, j.1.val⁻¹ - 1 = 1/4 + (t:ℂ)^2
  · obtain ⟨t,ht⟩ := h
    refine ⟨_,R13Spec.ordinary (r13_narrow_decay hT) f.smooth.invariant hi
      (u:=t) f.contDiff_chart (fun w => ?_)⟩
    rw [← ht]
    exact f.laplacian w
  · obtain ⟨t,ht,he⟩ := exceptional_parameter B hB ⟨j,h⟩
    refine ⟨_,R13Spec.exceptional (r13_narrow_decay hT) f.smooth.invariant hi
      ⟨ht.1.le,ht.2.le⟩ f.contDiff_chart (fun w => ?_)⟩
    change j.1.val⁻¹-1 = _ at he
    rw [← he]
    exact f.laplacian w

theorem orth_cusp_of_eigen {P : Lp ℂ 2 (levelMeasure N)}
    (h : ∀ {F : ℍ → ℂ}, Measurable F → CommonEigen N F →
      ∀ {Q : Lp ℂ 2 (levelMeasure N)}, (Q : ℍ → ℂ) =ᵐ[levelMeasure N] F → ⟪P,Q⟫_ℂ = 0) :
    P ∈ (cuspMassSubmodule N)ᗮ := by
  let K := cuspMassSubmodule N
  let P' : cuspDomainLp N := P
  let Q := K.orthogonalProjectionOnto P'
  obtain ⟨B,hB⟩ := exists_cuspMaassHilbertBasis N
  have hCoef (i : CuspMaassIndex N) : ⟪Q,B i⟫_ℂ = 0 := by
    let f := point (N:=N) i.1.property ⟨B i,hB i⟩
    refine Eq.trans (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ P') ?_
    exact h f.smooth.continuous.measurable (common_cusp B hB i f) f.ae_eq_domain
  have hQ : Q = 0 := by
    have hh := (B.hasSum_inner_mul_inner Q Q).tsum_eq
    simp only [hCoef,zero_mul,tsum_zero] at hh
    exact inner_self_eq_zero.mp hh.symm
  have hZero : K.starProjection P' = 0 := congrArg (fun k : K => (k : cuspDomainLp N)) hQ
  exact K.starProjection_apply_eq_zero_iff.mp hZero

variable {r s : ℕ} [NeZero (r*s)] {b d ε : ℤ} {hr' : (r:ℤ) ≠ 0}
    {hw : (r:ℤ)*1*d-(s:ℤ)*b*1=1}

theorem orth_of_pair (D : R9System r s ε) (hp : let _ := D.mΩ; D.w.PairInput PhysicalPair) :
    OrthWaves D := by
  let _ := D.mΩ
  intro J hJ
  have hh := @orth_cont_eigen D.Ω _ D.p.ν (r*s) _ D.w.F J hJ D.w.q
    (fun c => ⟨_,hp c c⟩) D.p.u (fun c t ht => (D.w.axis c t ht).1) D.p.mu
  exact ⟨fun U => orth_cusp_of_eigen (fun hf he _ hQ => hh hf he hQ U),
    fun U => hh measurable_const (common_one (r*s)) (oneVec_ae (r*s)) U⟩

theorem orth_waves (V : Waves hr' hw) (hr : Odd r) (hs : Odd s) (he : |ε|=1) :
    OrthWaves ((V.maass hr hs).system hr hs he) :=
  orth_of_pair _ ((V.maass hr hs).pair hr hs he)

end
end Goldbach.Dyadic2k.HighModulus.R13
end

/- Source module R14Energy

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS R12
open scoped MatrixGroups Topology
namespace R13

open R13Mass

def Tests : Prop :=
  ∀ r s : ℕ, Odd r → Odd s → r.Coprime s → ∀ [NeZero (r*s)],
    ∃ (b d : ℤ) (hr' : (r:ℤ) ≠ 0) (hw : (r:ℤ)*1*d-(s:ℤ)*b*1=1)
      (V : Waves hr' hw), let _ := V.finiteC
      ChannelEnergy (r*s) V.F

theorem Tests.waves (h : Tests) : WaveInputs := by
  intro r s hr hs hc h0
  obtain ⟨b,d,hr',hw,V,hV⟩ := h r s hr hs hc
  exact ⟨b,d,hr',hw,V,fun ε he => complete_of_tests V hr hs he (orth_waves V hr hs he)
    (energy_of_channel _ hr hs he hV)⟩

end R13

theorem frozen_of_test_energy (hl : R13Transfer) (ht : R13.Tests) : Frozen :=
  frozen_of_wave_resolution hl ht.waves

theorem frozen_of_test_energy_local (hl : R9Local) (ht : R13.Tests) : Frozen :=
  frozen_of_wave_resolution_local hl ht.waves
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14MellinWeak

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open Filter MeasureTheory Set R13Mass
open BilateralLocal.Petersson (levelMeasure)
open scoped Topology ContDiff ComplexConjugate UpperHalfPlane MatrixGroups
noncomputable section

variable {C : Type} [Fintype C]

structure WeakDiagonal (N : ℕ) [NeZero N] (A : SL(2, ℤ)) (φ : ℂ → ℂ) (R : ℂ) : Prop where
  pole : Pole φ R
  cap : R.re * (levelMeasure N).real univ ≤ 1
  growth : Growth φ 2
  reflection : ∀ t : ℝ, 0 < t → φ (unit (-t)) = conj (φ (unit t))
  initial : ∀ t : ℝ, ∀ y : ℝ, 0 < y →
    mean N A (E N A (line 2 t)) y = (y:ℂ)^line 2 t + φ (line 2 t)*(y:ℂ)^(1-line 2 t)

structure WeakChannel (N : ℕ) [NeZero N] (F : C → ℝ → ℍ → ℂ) : Prop where
  measurable : ∀ i, Measurable (Function.uncurry (F i))
  continuous : ∀ i t, 0 < t → Continuous (F i t)
  invariant : ∀ i t, 0 < t → ∀ (g : Gamma0Perm N) z, F i t (g • z) = F i t z
  at_cusp : ∀ A : SL(2, ℤ), ∃ (φ : ℂ → ℂ) (u v : C → ℝ → ℂ) (R : ℂ), WeakDiagonal N A φ R ∧
    Incoming u v φ ∧ ∀ i t, 0 < t → ∀ y : ℝ, 0 < y →
      mean N A (F i t) y =
        (scale:ℂ) * (u i t * (y:ℂ)^unit t + v i t * (y:ℂ)^(1-unit t))

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14Pole

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate MatrixGroups Topology
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
noncomputable section
namespace R14
namespace Cusps
open R13Mass Matrix
variable {N : ℕ} 
variable [NeZero N] [Fintype (Label N)]
open scoped Classical
namespace Frame
variable (B : Frame N)

variable (g : SL(2,ℤ))

def regular (s : ℂ) := ∑ i, B.dual i s (gamma0CuspAt N g) *
  (regRatio (B.χ i) (avg (translate (weight (B.f i)) g)) s * (R14Mellin.width N g:ℂ)^(1-s))

def scatt (s : ℂ) := B.regular g s / (s-1)

theorem regular_at {s : ℂ} (hs : 1/2 ≤ s.re) : AnalyticAt ℂ (B.regular g) s := by
  unfold regular
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have ha : AnalyticAt ℂ (fun w : ℂ => 1-w) s := analyticAt_const.sub analyticAt_id
  exact (B.analytic_dual_at i _ _).mul ((regRatio_an _ _ hs).mul
    ((analytic_real_power (R14Mellin.width_pos N g) (1-s)).comp ha))

theorem regular_eq {s : ℂ} (h₀ : s ≠ 0) (hh : s ≠ 1/2) (h₁ : s ≠ 1) :
    B.regular g s = (s-1)*B.diag g s := by
  rw [regular,diag,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [regRatio_eq _ _ ((B.mode i).avg_zero g) h₀ hh h₁,outgoing,outTerm]
  ring

theorem scatt_eq {s : ℂ} (h₀ : s ≠ 0) (hh : s ≠ 1/2) (h₁ : s ≠ 1) :
    B.scatt g s = B.diag g s := by
  rw [scatt,B.regular_eq g h₀ hh h₁,mul_div_cancel_left₀ _ (sub_ne_zero.mpr h₁)]

theorem analytic_diag (s : ℂ) (hs : 1/2 ≤ s.re) (hh : s ≠ 1/2) (h₁ : s ≠ 1) :
    AnalyticAt ℂ (B.diag g) s := by
  have h₀ : s ≠ 0 := by intro e;rw [e] at hs; norm_num at hs
  have h : AnalyticAt ℂ (B.scatt g) s :=
    (B.regular_at g hs).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr h₁)
  apply h.congr
  filter_upwards [eventually_ne_nhds h₀,eventually_ne_nhds hh,eventually_ne_nhds h₁] with w h0 h2 h1
  exact B.scatt_eq g h0 h2 h1

theorem scatt_pole : R14Mellin.Pole (B.scatt g) (B.regular g 1) := by
  refine ⟨B.regular g,fun _ hs => B.regular_at g hs,rfl,fun s hs => ?_⟩
  rw [scatt,mul_div_cancel₀ _ (sub_ne_zero.mpr hs)]

theorem regular_limit :
    Tendsto (fun t : ℝ => ((t:ℂ)-1)*B.diag g (t:ℂ)) (𝓝[>] 1) (𝓝 (B.regular g 1)) := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (x:=(1:ℝ)) (s:=Ioi 1)).tendsto
  apply ((B.regular_at g (s:=1) (by norm_num)).continuousAt.tendsto.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hp : 1 < t := ht'
  apply B.regular_eq
  all_goals intro h; have he := congrArg Complex.re h;norm_num at he;linarith

open BilateralLocal.Petersson in
theorem regular_cap : (B.regular g 1).re * (levelMeasure N).real univ ≤ 1 :=
  R14Mellin.residue_le N g (B.residue g (B.regular_limit g))
end Frame
end Cusps
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14FluxGram

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Flux
open R9MS Complex
open R14Mellin (delta unit)
open scoped UpperHalfPlane ComplexConjugate Classical
noncomputable section

theorem polarized (a b : ℂ) :
    2 * (conj a * b) = ((‖a+b‖^2:ℝ):ℂ) + I*((‖I*a+b‖^2:ℝ):ℂ)
      - (1+I)*(((‖a‖^2:ℝ):ℂ)+((‖b‖^2:ℝ):ℂ)) := by
  apply Complex.ext <;>
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.ofReal_im,Complex.ofReal_re,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.one_re,Complex.one_im,Complex.conj_re,Complex.conj_im,
      Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat] <;> ring

theorem polarized_sum {J : Type} [Fintype J] (a b : J → ℂ) :
    2 * (∑ j, conj (a j) * b j) =
      ((∑ j, ‖(1:ℂ)*a j+(1:ℂ)*b j‖^2:ℝ):ℂ) + I*((∑ j, ‖I*a j+(1:ℂ)*b j‖^2:ℝ):ℂ)
      - (1+I)*(((∑ j, ‖a j‖^2:ℝ):ℂ)+((∑ j, ‖b j‖^2:ℝ):ℂ)) := by
  simp only [one_mul,Complex.ofReal_sum,← Finset.sum_add_distrib,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => polarized _ _

variable {N : ℕ} [NeZero N] {s : ℂ} {f g : ℍ → ℂ} {a b u v : Mouth N → ℂ}
  [Fintype (Mouth N)]

theorem Test.gram (hf : Test N s f a b) (hg : Test N s g u v)
    (hs : s.re = 1/2) (ht : s.im ≠ 0) :
    (∑ j, conj (b j) * v j) = ∑ j, conj (a j) * u j := by
  have h (c d : ℂ) := (hf.linear hg c d).conserve hs ht
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
  apply mul_left_cancel₀ (two_ne_zero (α:=ℂ))
  rw [polarized_sum,polarized_sum a u,h,h,hf.conserve hs ht,hg.conserve hs ht]

theorem transpose_unit {J K : Type} [Fintype J] [Fintype K] (U : J → K → ℂ)
    (hcard : Fintype.card J = Fintype.card K)
    (hU : ∀ j k, ∑ i, conj (U i j) * U i k = delta j k) :
    ∀ i l, ∑ j, conj (U i j) * U l j = delta i l := by
  let A : Matrix K J ℂ := Matrix.of fun j i => conj (U i j)
  let B : Matrix J K ℂ := Matrix.of U
  have ha : A*B = 1 := by
    ext j k
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact hU j k
  have hb := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard.symm)).mp ha
  intro i l
  have hc := congrArg (fun M : Matrix J J ℂ => M l i) hb
  simp only [Matrix.mul_apply,Matrix.one_apply,A,B,Matrix.of_apply] at hc
  simp_rw [mul_comm (U l _) _] at hc
  simpa only [delta,eq_comm] using hc

variable {J : Type} [Fintype J]

theorem outgoing {F : J → ℍ → ℂ} {U V : J → Mouth N → ℂ}
    (hs : s.re = 1/2) (ht : s.im ≠ 0) (h : ∀ i, Test N s (F i) (U i) (V i))
    (hcard : Fintype.card J = Fintype.card (Mouth N))
    (hU : ∀ j k, ∑ i, conj (U i j) * U i k = delta j k) :
    ∀ j k, ∑ i, conj (V i j) * V i k = delta j k := by
  have hu := transpose_unit U hcard hU
  exact transpose_unit (fun j i => V i j) hcard.symm
    (fun i l => ((h i).gram (h l) hs ht).trans (hu i l))

theorem incoming (j₀ : Mouth N)
    {F : ℂ → J → ℍ → ℂ} {U V : ℂ → J → Mouth N → ℂ} {φ : ℂ → ℂ}
    (h : ∀ s : ℂ, 0<s.im → ∀ i, Test N s (F s i) (U s i) (V s i))
    (hcard : Fintype.card J = Fintype.card (Mouth N))
    (hU : ∀ t : ℝ, 0<t → ∀ j k, ∑ i, conj (U (unit t) i j) * U (unit t) i k = delta j k)
    (hφ : ∀ t : ℝ, 0<t → ∑ i, conj (U (unit t) i j₀) * V (unit t) i j₀ = φ (unit t)) :
    R14Mellin.Incoming (fun i t => U (unit t) i j₀) (fun i t => V (unit t) i j₀) φ where
  in_norm t ht := by simpa [delta] using hU t ht j₀ j₀
  out_norm t ht := by
    have hi : 0 < (unit t).im := by simpa [unit] using ht
    have hr : (unit t).re = 1/2 := by simp [unit]
    simpa [delta] using outgoing hr hi.ne' (h (unit t) hi) hcard (hU t ht) j₀ j₀
  pair := hφ

end
end Goldbach.Dyadic2k.HighModulus.R14Flux
end

/- Source module R14FluxMixed

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Flux
open R9MS
open R14Mellin (delta unit)
open scoped UpperHalfPlane ComplexConjugate Classical
noncomputable section

variable {N : ℕ} [NeZero N] {J : Type} [Fintype J]

theorem mixed_test (j₀ : Mouth N) {F : J → ℍ → ℂ} {U V : J → Mouth N → ℂ} {s : ℂ}
    (c : J → ℂ) (h : ∀ i, Test N s (F i) (U i) (V i))
    (hU : ∀ j, ∑ i, c i * U i j = delta j j₀) :
    Test N s (fun z => ∑ i, c i * F i z) (fun j => delta j j₀)
      (fun j => ∑ i, c i * V i j) := by
  have hu : (∑ i, c i • U i) = fun j => delta j j₀ := by
    funext j
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hU j
  have hv : (∑ i, c i • V i) = fun j => ∑ i, c i * V i j := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hf : (∑ i, c i • F i) = fun z => ∑ i, c i * F i z := by
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [←hf,←hu,←hv]
  exact Test.sum h c

theorem mixed_growth (j₀ : Mouth N)
    {F : ℂ → J → ℍ → ℂ} {U V : ℂ → J → Mouth N → ℂ} {φ : ℂ → ℂ}
    (c : ℂ → J → ℂ)
    (h : ∀ s : ℂ, 0<s.im → ∀ i, Test N s (F s i) (U s i) (V s i))
    (hU : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 2 → 1 ≤ s.im →
      ∀ j, ∑ i, c s i * U s i j = delta j j₀)
    (hφ : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 2 → 1 ≤ s.im →
      ∑ i, c s i * V s i j₀ = φ s)
    (hc : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 2 → 1 ≤ s.im → φ (conj s) = conj (φ s)) :
    R14Mellin.Growth φ 2 := by
  apply growth_of_reflection j₀ j₀ _ hc
  intro s h₀ h₁ ht
  exact ⟨_,_,mixed_test j₀ (c s) (h s (by linarith)) (hU s h₀ h₁ ht),hφ s h₀ h₁ ht⟩

end
end Goldbach.Dyadic2k.HighModulus.R14Flux
end

/- Source module R14FluxLabel

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14
open R9MS R13Mass R14Flux
open scoped UpperHalfPlane MatrixGroups ComplexConjugate Classical
noncomputable section
variable {N : ℕ} [NeZero N] {g h : SL(2,ℤ)}

omit [NeZero N] in
theorem translate_product (Φ : Weight N) (g h : SL(2,ℤ)) :
    translate Φ (g*h) = translate (translate Φ g) h := by
  funext x y
  simp only [translate,mul_inv_rev,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
    Fin.sum_univ_two,Int.cast_add,Int.cast_mul]
  congr 1 <;> ring

theorem avg_translation (Φ : Weight N) (k : ℤ) :
    avg (translate Φ (ModularGroup.T^k)) = avg Φ := by
  funext x
  unfold avg
  congr 1
  have ht (y : ZMod N) : translate Φ (ModularGroup.T^k) x y = Φ x (-x*k+y) := by
    simp only [translate]
    rw [← dyadicClosureGlobalZpowNeg, ModularGroup.coe_T_zpow]
    simp
  simp_rw [ht]
  exact Equiv.sum_comp (Equiv.addLeft (-x*k)) (Φ x)

theorem avg_equiv {Φ : Weight N} (hΦ : Invariant Φ)
    (he : gamma0CuspAt N g = gamma0CuspAt N h) :
    avg (translate Φ g) = avg (translate Φ h) := by
  have hc : (turn N).SameCycle (tile N g) (tile N h) :=
    Quotient.exact ((mouth_eq _ _).mpr he)
  obtain ⟨k,hk⟩ := hc.exists_nat_pow_eq
  have hu : (turn N)^[k] (tile N g) = tile N h := by
    rw [← hk]
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,pow_succ',Equiv.Perm.mul_apply]
  rw [turn_tile,tile_eq] at hu
  let p := g * ModularGroup.T^(k:ℤ)
  have hh : translate Φ h = translate Φ p := by
    calc
      _ = translate Φ (h*p⁻¹*p) := by rw [inv_mul_cancel_right]
      _ = _ := by rw [translate_product,hΦ _ hu]
  rw [hh,show p = g * ModularGroup.T^(k:ℤ) from rfl,translate_product,avg_translation]

namespace Cusps.Frame
variable [Fintype (Label N)] (B : Frame N)
theorem outgoing_equiv (i : Label N) (s : ℂ) (he : gamma0CuspAt N g = gamma0CuspAt N h) :
    B.outgoing i s g = B.outgoing i s h := by
  rw [outgoing,outgoing,outTerm,outTerm,avg_equiv (weight_inv _) he,
    ←width_chart g,←width_chart h,he]

theorem diag_equiv (he : gamma0CuspAt N g = gamma0CuspAt N h) : B.diag g = B.diag h := by
  funext s
  simp_rw [diag,he,B.outgoing_equiv _ _ he]

end Cusps.Frame
end
end Goldbach.Dyadic2k.HighModulus.R14
end

