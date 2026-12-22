import K3.Quadrature.Tiling

/-! # The six support types and the remaining atomic term -/

/-! Fubini on the free coordinates. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


variable {n : ℕ}

theorem cube_cons (x : ℝ) (y : Space n) :
    Fin.cons x y ∈ cube (n+1) ↔ x ∈ Set.Icc 0 1 ∧ y ∈ cube n := by
  simp only [cube,Set.mem_Icc,Pi.le_def,Pi.zero_apply,Pi.one_apply,
    Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  tauto

theorem peel_cube {f : Space (n+1) → ℝ} (hf : Nice f) :
    ∫ x in cube (n+1), f x = ∫ a, ∫ x in cube n, f (Fin.cons a x) ∂volume ∂unit := by
  have hm : MeasurableSet (cube (n+1)) := measurableSet_Icc
  let _ : IsFiniteMeasure (volume.restrict (cube (n+1))) :=
    isFiniteMeasure_restrict.mpr (by rw [cube_measure];simp)
  have hi : IntegrableOn f (cube (n+1)) := hf.integrable _
  rw [← integral_indicator hm,peel_integral (hi.integrable_indicator hm),unit,
    ← integral_indicator measurableSet_Icc]
  congr 1
  funext a
  by_cases ha : a ∈ Set.Icc (0:ℝ) 1
  · rw [Set.indicator_of_mem ha,← integral_indicator (s:=cube n) measurableSet_Icc]
    congr 1
    funext y
    by_cases hy : y ∈ cube n
    · rw [Set.indicator_of_mem ((cube_cons a y).mpr ⟨ha,hy⟩),Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem (fun h => hy ((cube_cons a y).mp h).2),
        Set.indicator_of_notMem hy]
  · rw [Set.indicator_of_notMem ha]
    apply integral_eq_zero_of_ae
    filter_upwards with y
    exact Set.indicator_of_notMem (fun h => ha ((cube_cons a y).mp h).1) _

theorem nice_cons {f : Space (n+1) → ℝ} (hf : Nice f) (x : ℝ) :
    Nice (fun y : Space n => f (Fin.cons x y)) := by
  apply hf.comp
  refine Measurable.of_eval fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero];exact measurable_const
  · simp only [Fin.cons_succ];exact measurable_pi_apply _

theorem cube_one {f : Space 1 → ℝ} (hf : Nice f) :
    ∫ x in cube 1, f x = ∫ x, f ![x] ∂unit := by
  rw [peel_cube hf]
  congr 1
  funext x
  have he : (fun y : Space 0 => f (Fin.cons x y)) = fun _ => f ![x] := by
    funext y;congr 1;ext j;fin_cases j;rfl
  rw [he,setIntegral_const,measureReal_def,cube_measure]
  simp

theorem cube_two {f : Space 2 → ℝ} (hf : Nice f) :
    ∫ x in cube 2, f x = ∫ x, ∫ y, f ![x,y] ∂unit ∂unit := by
  rw [peel_cube hf]
  congr 1
  funext x
  rw [cube_one (nice_cons hf x)]
  rfl

theorem cube_three {f : Space 3 → ℝ} (hf : Nice f) :
    ∫ x in cube 3, f x = ∫ x, ∫ y, ∫ z, f ![x,y,z] ∂unit ∂unit ∂unit := by
  rw [peel_cube hf]
  congr 1
  funext x
  rw [cube_two (nice_cons hf x)]
  rfl

end K3.Gram.Grid
end

/-! The three line types, the two triangle types and the single
tetrahedral type. The dependent coordinate is written last. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


def plusD (p : ℕ) := density (threshold p) 1
def minusD (p : ℕ) := density (threshold p) (-1)

theorem line {f : Space 2 → ℝ} (hf : Nice f) :
    onSection 1 f = ∫ x, f ![x,1-x] ∂unit := by
  rw [onSection,cube_one (hf.comp (seal_cont 1).measurable)]
  congr 1
  funext x
  apply congrArg f
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [seal_end,Fin.sum_univ_one];rfl
  · rw [seal_first];fin_cases i;rfl

theorem triangle {f : Space 3 → ℝ} (hf : Nice f) :
    onSection 2 f = ∫ x, ∫ y, f ![x,y,1-(x+y)] ∂unit ∂unit := by
  rw [onSection,cube_two (hf.comp (seal_cont 2).measurable)]
  congr 1
  funext x
  congr 1
  funext y
  apply congrArg f
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [seal_end,Fin.sum_univ_two];rfl
  · rw [seal_first];fin_cases i <;> rfl

theorem tetrahedron {f : Space 4 → ℝ} (hf : Nice f) :
    onSection 3 f = ∫ x, ∫ y, ∫ z, f ![x,y,z,1-(x+y+z)] ∂unit ∂unit ∂unit := by
  rw [onSection,cube_three (hf.comp (seal_cont 3).measurable)]
  congr 1
  funext x
  congr 1
  funext y
  congr 1
  funext z
  apply congrArg f
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [seal_end,Fin.sum_univ_three];rfl
  · rw [seal_first];fin_cases i <;> rfl

variable {p : ℕ}

theorem lines (hp : 60 ≤ p) (i : ℕ) :
    integralType i p 1 0 = (∫ x, minusD p x * (minusD p (1-x) *
      (cStar i x*cStar i (1-x))) ∂unit) ∧
    integralType i p 1 1 = -(∫ x, minusD p x * (plusD p (1-x) *
      (cStar i x*cStar i 0)) ∂unit) ∧
    integralType i p 1 2 = (∫ x, plusD p x * (plusD p (1-x) *
      (cStar i x*cStar i x)) ∂unit) := by
  have hn : Dim 1 := ⟨le_rfl,by decide⟩
  simp only [integralType,line (integrand_nice hn hp _ _),← integral_neg]
  refine ⟨?_,?_,?_⟩ <;> congr 1 <;> funext x <;>
    rw [integrand,productAt,Fin.prod_univ_two] <;>
    norm_num [signedDensity,polarity,plus,faceCost,Fin.ofNat,minusD,plusD] <;> ring

theorem triangles (hp : 60 ≤ p) (i : ℕ) :
    integralType i p 2 0 = (∫ x, minusD p x * (∫ y, minusD p y * (plusD p (1-(x+y)) *
      (cStar i x*cStar i y)) ∂unit) ∂unit) ∧
    integralType i p 2 1 = -(∫ x, plusD p x * (∫ y, minusD p y * (plusD p (1-(x+y)) *
      (cStar i x*cStar i (x+y))) ∂unit) ∂unit) := by
  have hn : Dim 2 := ⟨by decide,by decide⟩
  simp only [integralType,triangle (integrand_nice hn hp _ _),← integral_neg,← integral_const_mul]
  constructor <;> congr 1 <;> funext x <;> congr 1 <;> funext y <;>
    rw [integrand,productAt,Fin.prod_univ_three] <;>
    norm_num [signedDensity,polarity,plus,faceCost,Fin.ofNat,minusD,plusD] <;> ring

theorem solid (hp : 60 ≤ p) (i : ℕ) :
    integralType i p 3 0 =
      ∫ s, plusD p s * (∫ x, minusD p x * (∫ y, minusD p y *
        (plusD p (1-(s+x+y)) * (cStar i (s+x)*cStar i (s+y))) ∂unit) ∂unit) ∂unit := by
  have hn : Dim 3 := ⟨by decide,le_rfl⟩
  simp only [integralType,tetrahedron (integrand_nice hn hp _ _),← integral_const_mul]
  congr 1
  funext s
  congr 1
  funext x
  congr 1
  funext y
  rw [integrand,productAt,Fin.prod_univ_four]
  norm_num [signedDensity,polarity,plus,faceCost,Fin.ofNat,minusD,plusD]
  ring

end K3.Gram.Grid
end

/-! Expand the atom in each class. Group the remaining terms by
the number of free coordinates. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


def atoms (P M : ℝ → ℝ) (f : Test) :=
  tip both P f 0 + tip fst M f 0 + tip snd M f 0 + tip neither P f 0

def edges (P M : ℝ → ℝ) (f : Test) :=
  shift both P (tip fst M f) 0 + shift both P (tip snd M f) 0 +
  shift both P (tip neither P f) 0 + shift fst M (tip snd M f) 0 +
  shift fst M (tip neither P f) 0 + shift snd M (tip neither P f) 0

def planes (P M : ℝ → ℝ) (f : Test) :=
  shift both P (shift fst M (tip snd M f)) 0 +
  shift both P (shift fst M (tip neither P f)) 0 +
  shift both P (shift snd M (tip neither P f)) 0 +
  shift fst M (shift snd M (tip neither P f)) 0

def body (P M : ℝ → ℝ) (f : Test) :=
  shift both P (shift fst M (shift snd M (tip neither P f))) 0

theorem shift_add {d : State} {q : ℝ → ℝ} {f g : Test}
    (hd : d.1=1) (hq : Nice q) (hf : Nice f) (hg : Nice g) :
    shift d q (fun x => f x + g x) = fun x => shift d q f x + shift d q g x :=
  (shift_linear hd hq).add hf hg

theorem by_support {P M : ℝ → ℝ} {f : Test} (hp : Nice P) (hm : Nice M) (hf : Nice f) :
    sectionSum P M f 0 = atoms P M f + edges P M f + planes P M f + body P M f := by
  let u := tip snd M f
  let v := tip neither P f
  let X := shift fst M
  let Y := shift snd M
  have hu : Nice u := tip_nice hm hf _
  have hv : Nice v := tip_nice hp hf _
  have hw : Nice (Y v) := shift_nice hm hv _
  have hl : Linear X := shift_linear (d:=fst) rfl hm
  have ht : Nice (tip fst M f) := tip_nice hm hf _
  simp only [sectionSum,lift,atoms,edges,planes,body]
  rw [shift_add (d:=fst) rfl hm hu (hv.add hw),shift_add (d:=fst) rfl hm hv hw]
  rw [shift_add (d:=both) rfl hp ht
      ((hu.add (hv.add hw)).add ((hl.nice hu).add ((hl.nice hv).add (hl.nice hw)))),
    shift_add (d:=both) rfl hp (hu.add (hv.add hw))
      ((hl.nice hu).add ((hl.nice hv).add (hl.nice hw))),
    shift_add (d:=both) rfl hp hu (hv.add hw),shift_add (d:=both) rfl hp hv hw,
    shift_add (d:=both) rfl hp (hl.nice hu) ((hl.nice hv).add (hl.nice hw)),
    shift_add (d:=both) rfl hp (hl.nice hv) (hl.nice hw)]
  simp only [u,v,X,Y]
  ring

end K3.Gram.Grid
end

/-! One- and two-coordinate supports. A singleton in either
subset would give a score at 1, outside its support. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


variable {p i : ℕ}

theorem at_one (hi : i < 104) : cStar i 1 = 0 :=
  cStar_out (by rw [meshH];linarith only [(t_range hi).2])

theorem atoms_eq (hi : i < 104) (p : ℕ) :
    atoms (plusD p) (minusD p) (scorePair i) = sectionTerm i p 0 := by
  simp only [atoms,sectionTerm,ite_true,tip,scorePair,move,both,fst,snd,neither,
    Prod.smul_fst,Prod.smul_snd,Prod.fst_zero,smul_eq_mul,mul_zero,mul_one,
    zero_add,add_zero,sub_zero,at_one hi,zero_mul,plusD]
  ring

theorem edges_eq (hi : i < 104) (hp : 60 ≤ p) :
    edges (plusD p) (minusD p) (scorePair i) = sectionTerm i p 1 := by
  rw [sectionTerm,ite_eq_right (by decide),dimensionSum]
  obtain ⟨h0,h1,h2⟩ := lines hp i
  simp only [show 4-1=3 by rfl,sum_range_succ,sum_range_zero,zero_add,h0,h1,h2,edges,shift,
    tip,scorePair,move,both,fst,snd,neither,Prod.snd_add,Prod.fst_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,mul_one,
    zero_add,add_zero,add_sub_cancel,at_one hi,zero_mul,integral_zero]
  simp only [mul_comm (cStar i 0),mult,signed]
  norm_num
  ring

theorem body_eq (hp : 60 ≤ p) (i : ℕ) :
    body (plusD p) (minusD p) (scorePair i) = sectionTerm i p 3 := by
  rw [sectionTerm,ite_eq_right (by decide),dimensionSum]
  simp only [show 4-3=1 by rfl,sum_range_succ,sum_range_zero,zero_add,solid hp i,body,shift,
    tip,scorePair,move,both,fst,snd,neither,Prod.snd_add,Prod.fst_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,mul_one,
    zero_add,add_zero,mult,show ¬0=1 by decide,ite_false,Int.cast_one,one_mul]

end K3.Gram.Grid
end

/-! If the common class is present but the outside class is
absent, both scores cannot lie below (1+t)/2. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


variable {i p : ℕ}

theorem no_outside (hp : 60 ≤ p) (ht : meshT i ≤ threshold p) :
    shift both (plusD p) (shift fst (minusD p) (tip snd (minusD p) (scorePair i))) 0 = 0 := by
  rw [shift]
  apply integral_eq_zero_of_ae
  filter_upwards with s
  by_cases hs : threshold p ≤ s
  · apply mul_eq_zero_of_right
    rw [shift]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    simp only [tip,scorePair,move,both,fst,snd,Prod.snd_add,Prod.fst_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,mul_one,
    zero_add,add_zero,Pi.zero_apply]
    rcases le_total (meshH i) (s+x) with hx|hx
    · rw [cStar_out hx,zero_mul,mul_zero,mul_zero]
    · have he : meshH i ≤ s+(1-(s+x)) := by unfold meshH at *;linarith
      rw [cStar_out he,mul_zero,mul_zero,mul_zero]
  · rw [plusD,(density_dde (threshold_low hp) _).off (fun h => hs h.1),zero_mul,Pi.zero_apply]

theorem planes_eq (hp : 60 ≤ p) (ht : meshT i ≤ threshold p) :
    planes (plusD p) (minusD p) (scorePair i) = sectionTerm i p 2 := by
  rw [sectionTerm,ite_eq_right (by decide),dimensionSum,planes,no_outside hp ht]
  obtain ⟨h0,h1⟩ := triangles hp i
  simp only [show 4-2=2 by rfl,sum_range_succ,sum_range_zero,zero_add,h0,h1,shift,
    tip,scorePair,move,both,fst,snd,neither,Prod.snd_add,Prod.fst_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,mul_one,
    zero_add,add_zero,mul_comm (cStar i (_+_)) (cStar i _)]
  norm_num [mult,signed]
  ring

theorem exact_support (hi : i < 104) (hp : 60 ≤ p) (ht : meshT i ≤ threshold p) :
    J i (threshold p) = ∑ n ∈ range 4, sectionTerm i p n := by
  have hP : Nice (plusD p) := (density_dde (threshold_low hp) 1).nice
  have hM : Nice (minusD p) := (density_dde (threshold_low hp) (-1)).nice
  change sectionSum (plusD p) (minusD p) (scorePair i) 0 = _
  rw [by_support hP hM (score_nice _),atoms_eq hi,edges_eq hi hp,planes_eq hp ht,body_eq hp]
  simp only [sum_range_succ,sum_range_zero,zero_add]

end K3.Gram.Grid
end
