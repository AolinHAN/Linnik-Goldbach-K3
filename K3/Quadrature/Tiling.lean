import K3.Quadrature.SimplexRule
import Mathlib.MeasureTheory.Function.Jacobian

/-! # From the cube to the supported faces of a section -/

/-! Each affine map is a translated unimodular map followed by
scaling by 1/800. The last coordinate is omitted. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


def edge (n a : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun j i => (col n a j i.succ:ℤ) - col n a j 0

def jac (n a : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (1/800:ℝ) • (edge n a).map (fun x => (x:ℝ))

def affine {n : ℕ} (a : ℕ) (b : Tuple n) (x : Space n) : Space n :=
  fun j => point (b j) (mix n a (bary x) j)

def region {n : ℕ} (a : ℕ) (b : Tuple n) := affine a b '' simplex n

variable {n a : ℕ}

theorem edge_unimodular (ha : Piece n a) : |(edge n a).det| = 1 := by
  rcases ha with ⟨⟨hl,hr⟩,ha⟩
  interval_cases n
  · change a < 1 at ha
    interval_cases a;rw [Matrix.det_fin_one];decide +kernel
  · change a < 2 at ha
    interval_cases a <;> rw [Matrix.det_fin_two] <;> decide +kernel
  · change a < 6 at ha
    interval_cases a <;> rw [Matrix.det_fin_three] <;> decide +kernel

theorem jac_det (ha : Piece n a) : |(jac n a).det| = (1:ℝ)/800^n := by
  rw [jac,Matrix.det_smul,← Int.cast_det,abs_mul,abs_pow,← Int.cast_abs,
    edge_unimodular ha,Int.cast_one,mul_one,Fintype.card_fin,abs_of_pos (by norm_num),
    div_pow,one_pow]

def origin (a : ℕ) (b : Tuple n) : Space n := fun j => point (b j) (col n a j 0)

theorem affine_eq (a : ℕ) (b : Tuple n) (x : Space n) :
    affine a b x = origin a b + (jac n a).mulVec x := by
  funext j
  rw [affine,Pi.add_apply,origin,point,point,mix,Fin.sum_univ_succ]
  simp only [bary,Fin.cons_zero,Fin.cons_succ,jac,Matrix.mulVec,dotProduct,Matrix.smul_apply,
    Matrix.map_apply,edge,Matrix.of_apply,smul_eq_mul,Int.cast_sub,Int.cast_natCast]
  simp only [mul_sub,sub_mul,sum_sub_distrib,sum_mul,mul_assoc,← mul_sum]
  simp only [mul_comm (col _ _ _ _:ℝ),← sum_mul]
  ring

theorem affine_injective (ha : Piece n a) (b : Tuple n) : Function.Injective (affine a b) := by
  have hd : (jac n a).det ≠ 0 := abs_ne_zero.mp (by rw [jac_det ha];positivity)
  have he := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det (jac n a)).mpr (isUnit_iff_ne_zero.mpr hd))
  intro x y h
  rw [affine_eq,affine_eq] at h
  exact he (add_left_cancel h)

def differential (n a : ℕ) := LinearMap.toContinuousLinearMap (jac n a).toLin'

theorem affine_deriv (a : ℕ) (b : Tuple n) (x : Space n) :
    HasFDerivAt (affine a b) (differential n a) x := by
  rw [show affine a b = fun y => origin a b + differential n a y by
    funext y;rw [affine_eq];rfl]
  exact (differential n a).hasFDerivAt.const_add _

theorem region_meas (ha : Piece n a) (b : Tuple n) : MeasurableSet (region a b) :=
  (room_open n 1).measurableSet.image_of_continuousOn_injOn
    (fun x _ => (affine_deriv a b x).continuousAt.continuousWithinAt)
    (affine_injective ha b).injOn

theorem region_integral (ha : Piece n a) (b : Tuple n) (f : Space n → ℝ) :
    (∫ x in region a b, f x) = (1/800^n:ℝ) * ∫ x in simplex n, f (affine a b x) := by
  rw [region,simplex,integral_image_eq_integral_abs_det_fderiv_smul (f':=fun _ => differential n a)
    volume (room_open _ _).measurableSet (fun x _ => (affine_deriv a b x).hasFDerivWithinAt)
    (affine_injective ha b).injOn]
  have hd : |(differential n a).det| = (1:ℝ)/800^n := by
    change |(jac n a).toLin'.det| = _
    rw [LinearMap.det_toLin',jac_det ha]
  simp only [hd,smul_eq_mul,integral_const_mul]

end K3.Gram.Grid
end

/-! The integer parts of the free coordinates recover the grid
box. The sum of the fractional parts and the two score carries
then recover the subsimplex. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


variable {n a d : ℕ} {b c : Tuple n} {x y : Space n}

theorem separate {x y : ℝ} {b c : ℕ} (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (hy : y ∈ Set.Ioo (0:ℝ) 1) (h : (b:ℝ)+x = c+y) : b=c := by
  rcases lt_trichotomy b c with e|e|e
  · linarith only [h,hx.2,hy.1,show (b:ℝ)+1 ≤ c by exact_mod_cast e]
  · exact e
  · linarith only [h,hx.1,hy.2,show (c:ℝ)+1 ≤ b by exact_mod_cast e]

theorem recover_integer (ha : Piece n a) (hd : Piece n d) (hx : x ∈ simplex n)
    (hy : y ∈ simplex n) (h : affine a b x = affine d c y) :
    b=c ∧ ∀ j : Fin n, mix n a (bary x) j = mix n d (bary y) j := by
  have hh (j : Fin n) : (b j:ℝ)+mix n a (bary x) j = c j+mix n d (bary y) j := by
    have he := congrFun h j
    rw [affine,affine,point,point,div_left_inj₀ (by norm_num)] at he
    exact he
  have hc : b=c := funext fun j => separate
    (ha.inside (interior_bary hx) j.castSucc) (hd.inside (interior_bary hy) j.castSucc) (hh j)
  subst c
  exact ⟨rfl,fun j => add_left_cancel (hh j)⟩

theorem recover_total (ha : Piece n a) (hd : Piece n d) (hx : x ∈ simplex n)
    (hy : y ∈ simplex n)
    (h : ∀ j : Fin n, mix n a (bary x) j = mix n d (bary y) j) :
    carry n a = carry n d := by
  have he := ha.total (interior_bary hx)
  have hf := hd.total (interior_bary hy)
  rw [Fin.sum_univ_castSucc] at he hf
  have hg : ∑ j : Fin n, mix n a (bary x) j.castSucc = ∑ j : Fin n, mix n d (bary y) j.castSucc :=
    sum_congr rfl fun j _ => h j
  have hu := ha.inside (interior_bary hx) (Fin.last n)
  have hv := hd.inside (interior_bary hy) (Fin.last n)
  exact (separate hv hu (by linarith only [he,hf,hg]))

theorem same_axis {u v : ℕ} {t s : ℝ} (ht : t ∈ Set.Ioo (u:ℝ) (u+1))
    (hs : s ∈ Set.Ioo (v:ℝ) (v+1)) (he : t=s) : u=v :=
  separate (x:=t-u) (y:=s-v)
    ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    ⟨by linarith only [hs.1],by linarith only [hs.2]⟩ (by linarith only [he])

theorem recover_piece (ha : Piece n a) (hd : Piece n d) (hx : x ∈ simplex n)
    (hy : y ∈ simplex n)
    (h : ∀ j : Fin n, mix n a (bary x) j = mix n d (bary y) j) : a=d := by
  have he := recover_total ha hd hx hy h
  have hu := ha.2
  have hv := hd.2
  obtain ⟨hl,hr⟩ := ha.1
  interval_cases n
  · change a < 1 at hu;change d < 1 at hv;omega
  · simp only [carry,show ¬ 2=1 by decide,ite_false,ite_true] at he
    omega
  · obtain ⟨ha₁,ha₂⟩ := ha.axes (interior_bary hx) rfl
    obtain ⟨hd₁,hd₂⟩ := hd.axes (interior_bary hy) rfl
    have h1 := same_axis ha₁ hd₁ (congrArg₂ (· + ·) (h 0) (h 1))
    have h2 := same_axis ha₂ hd₂ (congrArg₂ (· + ·) (h 0) (h 2))
    change a < 6 at hu
    change d < 6 at hv
    have hz : ∀ i j : Fin 6, carry 3 i = carry 3 j →
        axisX i = axisX j → axisY i = axisY j → i.val = j.val := by decide +kernel
    exact hz ⟨a,hu⟩ ⟨d,hv⟩ he h1 h2

end K3.Gram.Grid
end

/-! Disjointness and total volume give coverage up to a null set.
No value on a shared face enters the quadrature argument. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


def cube (n : ℕ) : Set (Space n) := Set.Icc 0 1
def parts (n : ℕ) := range (vertices n).length ×ˢ box n
def tile {n : ℕ} (j : ℕ × Tuple n) := region j.1 j.2

variable {n : ℕ} {j : ℕ × Tuple n}

theorem part_spec (hn : Dim n) (hj : j ∈ parts n) : Piece n j.1 ∧ j.2 ∈ box n :=
  ⟨⟨hn,mem_range.mp (mem_product.mp hj).1⟩,(mem_product.mp hj).2⟩

theorem tile_meas (hn : Dim n) : ∀ j ∈ parts n, MeasurableSet (tile j) :=
  fun _ hj => region_meas (part_spec hn hj).1 _

theorem tile_le (hn : Dim n) (hj : j ∈ parts n) : tile j ⊆ cube n := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨ha,hb⟩ := part_spec hn hj
  have he (i : Fin n) := ha.inside (interior_bary hx) i.castSucc
  exact ⟨fun i => point_nonneg _ (he i).1.le,
    fun i => point_below (in_box.mp hb i) (he i).2.le⟩

theorem disjoint_tiles (hn : Dim n) : (↑(parts n) : Set (ℕ × Tuple n)).PairwiseDisjoint tile := by
  intro j hj k hk hne
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
  have ha := (part_spec hn hj).1
  have hd := (part_spec hn hk).1
  obtain ⟨hc,hh⟩ := recover_integer hd ha hy hx h
  exact hne (Prod.ext (recover_piece hd ha hy hx hh) hc).symm

theorem volume_tile (hn : Dim n) (hj : j ∈ parts n) :
    volume.real (tile j) = (1:ℝ)/800^n * (1/n.factorial) := by
  have he := region_integral (part_spec hn hj).1 j.2 (fun _ => 1)
  simpa only [tile,setIntegral_const,smul_eq_mul,mul_one,simplex_volume] using he

theorem parts_count (hn : Dim n) : (parts n).card = n.factorial*800^n := by
  have ht : (vertices n).length = n.factorial := by
    rcases hn with ⟨hl,hr⟩;interval_cases n <;> decide
  rw [parts,card_product,card_range,ht,box,Fintype.card_piFinset]
  simp only [card_range,prod_const,card_univ,Fintype.card_fin]

theorem cube_measure (n : ℕ) : volume (cube n) = 1 := by
  rw [cube,Real.volume_Icc_pi]
  simp

theorem tiling (hn : Dim n) :
    (⋃ j ∈ parts n, tile j) =ᵐ[volume] cube n := by
  have hs : (⋃ j ∈ parts n, tile j) ⊆ cube n := Set.iUnion₂_subset (fun _ hj => tile_le hn hj)
  have hm := MeasurableSet.biUnion (parts n).countable_toSet (tile_meas hn)
  have hf : volume (cube n) < ⊤ := by rw [cube_measure];simp
  have he : volume.real (⋃ j ∈ parts n, tile j) = 1 := by
    rw [measureReal_biUnion_finset (disjoint_tiles hn) (tile_meas hn)
      (fun _ hj => ((measure_mono (tile_le hn hj)).trans_lt hf).ne),
      sum_congr rfl (fun _ hj => volume_tile hn hj),sum_const,nsmul_eq_mul,parts_count hn]
    push_cast
    have := Nat.factorial_pos n
    field_simp
  apply ae_eq_of_subset_of_measure_ge hs _ hm.nullMeasurableSet hf.ne
  rw [← ENNReal.toReal_le_toReal hf.ne ((measure_mono hs).trans_lt hf).ne,cube_measure,
    ENNReal.toReal_one]
  exact he.ge

theorem cube_integral (hn : Dim n) {f : Space n → ℝ} (hf : Nice f) :
    ∫ x in cube n, f x =
      ∑ a ∈ range (vertices n).length, ∑ b ∈ box n,
        (1/800^n:ℝ) * ∫ x in simplex n, f (affine a b x) := by
  have hi (j) (hj : j ∈ parts n) : IntegrableOn f (tile j) := by
    have ht : volume (tile j) < ⊤ := (measure_mono (tile_le hn hj)).trans_lt measure_Icc_lt_top
    let _ : IsFiniteMeasure (volume.restrict (tile j)) := isFiniteMeasure_restrict.mpr ht.ne
    exact hf.integrable _
  rw [← setIntegral_congr_set (tiling hn),integral_biUnion_finset _ (tile_meas hn)
    (disjoint_tiles hn) hi,parts,sum_product]
  exact sum_congr rfl fun a ha => sum_congr rfl fun b _ =>
    region_integral ⟨hn,mem_range.mp ha⟩ b f

end K3.Gram.Grid
end

/-! Recover the dependent coordinate from the equation of the
section. The free integer parts suffice to determine its cell. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


def closeLast {n : ℕ} (x : Space n) : Space (n+1) := Fin.snoc x (1-∑ j, x j)
def forget {n : ℕ} (p : ℕ) (b : Tuple (n+1)) : Tuple n := fun j => p+b j.castSucc

variable {n a p : ℕ} {x : Space n} {b c : Tuple (n+1)}

theorem seal_first (x : Space n) (j : Fin n) : closeLast x j.castSucc = x j :=
  Fin.snoc_castSucc _ _ _

theorem seal_end (x : Space n) : closeLast x (Fin.last n) = 1-∑ j, x j :=
  Fin.snoc_last _ _

theorem seal_cont (n : ℕ) : Continuous (closeLast (n:=n)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [seal_end];fun_prop
  · simp only [seal_first];fun_prop

theorem seal_total (x : Space n) : ∑ i, closeLast x i = 1 := by
  rw [Fin.sum_univ_castSucc,seal_end]
  simp only [seal_first,add_sub_cancel]

theorem site_total (ha : Piece n a) (hb : b ∈ faces p n a)
    {y : Space (n+1)} (hy : Interior y) :
    ∑ i, site p n a b y i = 1 := by
  simp only [site,point,← sum_div,sum_add_distrib,ha.total hy,← Nat.cast_sum]
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← Nat.cast_add,
    show (n+1)*p+(∑ i, b i)+carry n a=800 by have := mem_faces.mp hb;omega]
  norm_num

theorem restrict_site (ha : Piece n a) (hb : b ∈ faces p n a) (hx : x ∈ simplex n) :
    closeLast (affine a (forget p b) x) = site p n a b (bary x) := by
  have he := site_total ha hb (interior_bary hx)
  rw [Fin.sum_univ_castSucc] at he
  have ht : ∑ j, affine a (forget p b) x j =
      ∑ j : Fin n, site p n a b (bary x) j.castSucc := rfl
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [seal_end,ht];linarith only [he]
  · rw [seal_first];rfl

theorem forget_inj (p n a : ℕ) :
    Set.InjOn (forget (n:=n) p) ↑(faces p n a) := by
  intro b hb c hc he
  have hh (j : Fin n) : b j.castSucc = c j.castSucc := Nat.add_left_cancel (congrFun he j)
  have ht : ∑ j, b j = ∑ j, c j := Nat.add_left_cancel
    ((mem_faces.mp hb).trans (mem_faces.mp hc).symm)
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc c,
    sum_congr rfl (fun j _ => hh j)] at ht
  exact funext (fun i => Fin.lastCases (motive:=fun i => b i=c i) (Nat.add_left_cancel ht) hh i)

theorem forget_box (p n a : ℕ) : Set.MapsTo (forget (n:=n) p) ↑(faces p n a) ↑(box n) :=
  fun _ hb => in_box.mpr fun j => faces_lt hb j.castSucc

end K3.Gram.Grid
end

/-! A simplex outside the list of compositions contributes
nothing, since one density is below its threshold. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


variable {n a p : ℕ} {x : Space n} {d : Tuple n}

theorem missing_last (ha : Piece n a) (hx : x ∈ simplex n)
    (h : threshold p ≤ closeLast (affine a d x) (Fin.last n)) :
    p + carry n a + ∑ j, d j ≤ 800 := by
  have he := ha.total (interior_bary hx)
  have hl := (ha.inside (interior_bary hx) (Fin.last n)).2
  rw [Fin.sum_univ_castSucc] at he
  simp only [threshold,seal_end,affine,point,← sum_div,sum_add_distrib] at h
  have ht : (p:ℝ)+carry n a+(∑ j, (d j:ℝ)) < 801 := by
    simp only [Fin.val_castSucc] at he
    linarith only [he,hl,h]
  have hu : p + carry n a + ∑ j, d j < 801 := by exact_mod_cast ht
  exact Nat.le_of_lt_succ hu

theorem in_image (ha : Piece n a) (hx : x ∈ simplex n)
    (h : ∀ i, threshold p ≤ closeLast (affine a d x) i) :
    d ∈ forget p '' (↑(faces p n a) : Set (Tuple (n+1))) := by
  have h1 (j : Fin n) : p ≤ d j := by
    by_contra! g
    have hh := h j.castSucc
    rw [seal_first,affine] at hh
    exact (point_lt g (ha.inside (interior_bary hx) j.castSucc).2).not_ge hh
  have h2 := missing_last ha hx (h _)
  let e := fun j => d j - p
  let l := 800 - (p + carry n a + ∑ j, d j)
  let b : Tuple (n+1) := Fin.snoc e l
  have hu (j : Fin n) : p + b j.castSucc = d j := by
    simp only [b,Fin.snoc_castSucc,e,Nat.add_sub_of_le (h1 j)]
  refine ⟨b,?_,funext hu⟩
  rw [mem_coe,mem_faces,Fin.sum_univ_castSucc]
  have ht := sum_congr (s₁:=univ) rfl (fun j _ => hu j)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
  rw [show b (Fin.last n) = l by rw [show b = Fin.snoc e l from rfl,Fin.snoc_last],
    add_mul,one_mul]
  change n*p + (∑ j : Fin n, b j.castSucc) = ∑ j, d j at ht
  unfold l
  omega

def Supported {n : ℕ} (p : ℕ) (f : Space (n+1) → ℝ) :=
  ∀ x, f x ≠ 0 → ∀ i, threshold p ≤ x i

def onSection (n : ℕ) (f : Space (n+1) → ℝ) :=
  ∫ x in cube n, f (closeLast x)

theorem decompose_section (hn : Dim n) {f : Space (n+1) → ℝ}
    (hf : Nice f) (hp : Supported p f) :
    onSection n f = (∑ a ∈ range (vertices n).length, ∑ b ∈ faces p n a,
      average n (fun y => f (site p n a b y))) / (800^n*n.factorial) := by
  rw [onSection,cube_integral hn (hf.comp (seal_cont n).measurable),sum_div]
  refine sum_congr rfl fun a ha => ?_
  have h : Piece n a := ⟨hn,mem_range.mp ha⟩
  rw [sum_div]
  symm
  apply sum_of_injOn (forget p) (forget_inj p n a) (forget_box p n a)
  · intro d _ hd
    have he (x : Space n) (hx : x ∈ simplex n) : f (closeLast (affine a d x)) = 0 := by
      by_contra g
      exact hd (in_image h hx (hp _ g))
    rw [simplex,setIntegral_congr_fun (room_open n 1).measurableSet he,integral_zero,mul_zero]
  · intro b hb
    rw [average,simplex,setIntegral_congr_fun (room_open n 1).measurableSet
      (fun x hx => congrArg f (restrict_site h hb hx))]
    have := Nat.factorial_pos n
    field_simp

end K3.Gram.Grid
end

/-! Constant score on each open tile. In the second planar type
the complement 1−z uses the reversed score vector. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


def faceCost (i n q : ℕ) (x : Space (n+1)) :=
  let u := x 0
  let v := x (Fin.ofNat _ 1)
  let w := x (Fin.ofNat _ 2)
  match n with
  | 1 => cStar i u * cStar i (if q=0 then v else if q=1 then 0 else u)
  | 2 => cStar i u * cStar i (if q=0 then v else 1-w)
  | _ => cStar i (u+v) * cStar i (u+w)

variable {i p n a : ℕ} {b : Tuple (n+1)} {y : Space (n+1)} {v w : ℝ}

theorem c_point (i j : ℕ) (hv : v ∈ Set.Ico (0:ℝ) 1) :
    cStar i (point j v) = (cNum i j:ℝ)/CF := by
  have he : ⌊800 * point j v⌋₊ = j := by
    rw [point,Nat.floor_eq_iff (by have := hv.1;positivity)]
    constructor <;> linarith only [hv.1,hv.2]
  rw [cStar,ite_eq_right (point_nonneg _ hv.1).not_gt,he]
  norm_num [CF]

theorem c_first (i : ℕ) : cStar i 0 = (cNum i 0:ℝ)/CF := by
  simpa only [point,Nat.cast_zero,zero_add,zero_div] using
    c_point i 0 (v:=0) ⟨le_rfl,zero_lt_one⟩

theorem c_rev (i : ℕ) {j : ℕ} (hj : j < 800) (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    cStar i (1-point j v) = (cNum i (799-j):ℝ)/CF := by
  rw [show 1-point j v = point (799-j) (1-v) by
    rw [point,point,Nat.cast_sub (by omega)];push_cast;ring]
  exact c_point _ _ ⟨sub_nonneg.mpr hv.2.le,by linarith only [hv.1]⟩

theorem c_axis (i j k : ℕ) {l : ℕ} (h : v+w ∈ Set.Ioo (l:ℝ) (l+1)) :
    cStar i (point j v + point k w) = (cNum i (j+k+l):ℝ)/CF := by
  rw [show point j v + point k w = point (j+k+l) (v+w-l) by unfold point;push_cast;ring]
  exact c_point _ _ ⟨sub_nonneg.mpr h.1.le,by linarith only [h.2]⟩

theorem score_fixed (ha : Piece n a) (hb : b ∈ faces p n a) (hy : Interior y) (i q : ℕ) :
    faceCost i n q (site p n a b y) = (cost i p n a q b:ℝ)/CF^2 := by
  have he (j : Fin (n+1)) :
      cStar i (site p n a b y j) = (cNum i (p+b j):ℝ)/CF :=
    c_point _ _ ⟨(ha.inside hy j).1.le,(ha.inside hy j).2⟩
  obtain ⟨hl,hr⟩ := ha.1
  interval_cases n
  · simp only [faceCost,cost]
    split_ifs <;> rw [he] <;> first | rw [he];push_cast;ring | rw [c_first];push_cast;ring |
      push_cast;ring
  · simp only [faceCost,cost]
    split
    · rw [he,he,Nat.cast_mul];ring
    · rw [he,site,c_rev i (faces_lt hb _) (ha.inside hy _),Nat.cast_mul];ring
  · have hx := ha.axes hy rfl
    simp only [faceCost,cost,site]
    rw [Nat.cast_mul,sq,← div_mul_div_comm]
    exact congrArg₂ (· * ·) (c_axis i (p+b 0) (p+b 1) hx.1)
      (c_axis i (p+b 0) (p+b 2) hx.2)

end K3.Gram.Grid
end

/-! Each support type contributes a sum of simplex averages
with a common denominator. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


def integrand (i p n q : ℕ) (x : Space (n+1)) := faceCost i n q x * productAt p n q x
def integralType (i p n q : ℕ) := onSection n (integrand i p n q)
def dimensionSum (i p n : ℕ) := ∑ q ∈ range (4-n), (mult false q:ℝ)*integralType i p n q
def sectionTerm (i p n : ℕ) :=
  if n=0 then (cStar i 0)^2 * density (threshold p) 1 1 else dimensionSum i p n
def sectionVolume (n : ℕ) := (800:ℝ)^n*n.factorial

variable {n a p : ℕ} {b : Tuple (n+1)}

theorem faceCost_nice (hn : Dim n) (i q : ℕ) : Nice (faceCost i n q) := by
  rcases hn with ⟨hl,hr⟩
  change Nice (fun x => faceCost i n q x)
  interval_cases n <;> simp only [faceCost] <;>
    apply Nice.mul ((nice_c i).comp (by fun_prop)) <;>
    apply (nice_c i).comp <;> try split_ifs
  all_goals fun_prop

theorem integrand_nice (hn : Dim n) (hp : 60 ≤ p) (i q : ℕ) : Nice (integrand i p n q) :=
  (faceCost_nice hn _ _).mul (product_nice hp n q)

theorem integrand_support (hp : 60 ≤ p) (i n q : ℕ) : Supported p (integrand i p n q) := by
  intro x hx j
  by_contra! h
  apply hx
  rw [integrand,productAt,prod_eq_zero (mem_univ j),mul_zero]
  rw [signedDensity,(density_dde (threshold_low hp) _).off (fun he => h.not_ge he.1),mul_zero]

theorem face_average (ha : Piece n a) (hb : b ∈ faces p n a) (i q : ℕ) :
    average n (fun y => integrand i p n q (site p n a b y)) =
      (cost i p n a q b:ℝ)/CF^2 * average n (actual p n a q b) := by
  rw [average,average,mul_left_comm _ (n.factorial:ℝ)]
  apply congrArg ((n.factorial:ℝ) * ·)
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (room_open _ _).measurableSet (fun x hx => ?_)
  rw [integrand,score_fixed ha hb (interior_bary hx)]
  rfl

theorem integralType_eq (hn : Dim n) (hp : 60 ≤ p) (i q : ℕ) :
    integralType i p n q = (∑ a ∈ range (vertices n).length, ∑ b ∈ faces p n a,
      (cost i p n a q b:ℝ) * average n (actual p n a q b)) /
        (CF^2*sectionVolume n) := by
  rw [integralType,decompose_section hn (integrand_nice hn hp i q)
    (integrand_support hp i n q),sectionVolume,← div_div _ ((CF:ℝ)^2)]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_div]
  refine sum_congr rfl fun b hb => ?_
  rw [face_average ⟨hn,mem_range.mp ha⟩ hb]
  ring

end K3.Gram.Grid
end
