import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part024


/- Source module R9Green

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open scoped ContDiff Topology
namespace R9MS
open Set

structure Green (N : ℕ) (F G : ℝ → ℍ → ℂ) (k : ℂ) (l r : ℝ) where
  ι : Type
  fi : Fintype ι
  K : ℕ → Set ℍ
  compact : ∀ n, IsCompact (K n)
  mono : Monotone K
  cover : (⋃ n, K n) = Set.univ
  a : ι → ℝ → ℂ
  b : ι → ℝ → ℂ
  c : ι → ℝ → ℂ
  d : ι → ℝ → ℂ
  ha : ∀ i, ContDiff ℝ 1 (a i)
  hb : ∀ i, ContDiff ℝ 1 (b i)
  hc : ∀ i, ContDiff ℝ 1 (c i)
  hd : ∀ i, ContDiff ℝ 1 (d i)
  incoming : let _ := fi; ∀ x ∈ Icc l r, pair a c x x = k / (2*(Real.pi:ℂ))
  tail : ℕ → ℝ → ℝ → ℂ
  err : ℕ → ℝ
  vanish : Tendsto err atTop (𝓝 0)
  small : ∀ᶠ n in atTop, ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, ‖tail n x y‖ ≤ err n
  green : let _ := fi
    ∀ᶠ n in atTop, ∀ x ∈ Icc l r, ∀ y ∈ Icc l r,
      ((y:ℂ)^2-(x:ℂ)^2)*(core N F G (K n) (x,y)+tail n x y) =
      ∑ i, flux x y (a i x) (b i x) (c i y) (d i y) n

local instance {N₀ : ℕ} {F₀ G₀ : ℝ → ℍ → ℂ} {k₀ : ℂ} {l₀ r₀ : ℝ} (p₀ : Green N₀ F₀ G₀ k₀ l₀ r₀) : Fintype p₀.ι := p₀.fi
variable {N : ℕ} {F G : ℝ → ℍ → ℂ} {k : ℂ} {l r : ℝ}

theorem Green.outgoing (p : Green N F G k l r) (hl : 0 < l)
    (x : ℝ) (hx : x ∈ Icc l r) : pair p.b p.d x x = k / (2*(Real.pi:ℂ)) := by
  obtain ⟨n,hn⟩ := p.green.exists
  have h := hn x hx x hx
  rw [sub_self,zero_mul] at h
  exact (scattering_identity (hl.trans_le hx.1) h.symm).trans (p.incoming x hx)

def Green.boundary (p : Green N F G k l r) (hl : 0 < l) : Boundary N F G k l r where
  K := p.K
  compact := p.compact
  mono := p.mono
  cover := p.cover
  A := pair p.a p.c
  B := pair p.b p.d
  C := pair p.b p.c
  D := pair p.a p.d
  diffA := pair_smooth p.ha p.hc
  diffB := pair_smooth p.hb p.hd
  contC := (pair_smooth p.hb p.hc).continuous
  contD := (pair_smooth p.ha p.hd).continuous
  diagA := p.incoming
  diagB := p.outgoing hl
  err := p.err
  vanish := p.vanish
  pair := by
    filter_upwards [p.green,p.small] with n hn ht
    intro x hx y hy hxy
    have hx' := hl.trans_le hx.1
    have hy' := hl.trans_le hy.1
    have h := hn x hx y hy
    rw [flux_sum hx' hy' hxy] at h
    have hh : (y:ℂ)^2-(x:ℂ)^2 ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (fun he => hxy ((sq_eq_sq₀ hy'.le hx'.le).mp he).symm)
    have hv := mul_left_cancel₀ hh h
    rw [← hv,show ∀ a b : ℂ, a-(a+b) = -b from fun a b => by ring,norm_neg]
    exact ht x hx y hy

def GreenPair (N : ℕ) (F G : ℝ → ℍ → ℂ) (k : ℂ) : Prop :=
  LocalFamily F ∧ LocalFamily G ∧ ∀ u v : ℝ, 0 < u → Nonempty (Green N F G k u v)

theorem GreenPair.corePair (h : GreenPair N F G k) : R9CorePair N F G k :=
  ⟨h.1,h.2.1,fun u v hu => (h.2.2 u v hu).map (fun p => p.boundary hu)⟩
end R9MS

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9Atlas

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open scoped InnerProductSpace ENNReal
open Set

 

 
structure R9Atlas {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} (c : R8Cover ν) where
  C : Type
  e : C → ℝ → Ω
  meas : ∀ b, Measurable (e b)
  push : ν = Measure.sum (fun b => (volume.restrict (Ioi (0:ℝ))).map (e b))
  tag : ℕ → C
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  pos : ∀ j, 0 < lo j
  charts : ∀ j b t, 0 < t → e b t ∈ c.D j → b = tag j ∧ t ∈ Icc (lo j) (hi j)

namespace R9Atlas
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {c : R8Cover ν}
  (p : R9Atlas c)

def pull (v : c.Slice) := (p.e (p.tag v.j) ⁻¹' v.S) ∩ Ioi (0:ℝ)

theorem measurable_pull (v : c.Slice) : MeasurableSet (p.pull v) :=
  (v.ms.preimage (p.meas _)).inter measurableSet_Ioi

theorem pull_sub (v : c.Slice) : p.pull v ⊆ Icc (p.lo v.j) (p.hi v.j) := by
  intro t ht
  exact (p.charts v.j _ t ht.2 (v.sub ht.1)).2

theorem slice_restrict (v : c.Slice) :
    ν.restrict v.S = (volume.restrict (p.pull v)).map (p.e (p.tag v.j)) := by
  ext T hT
  rw [Measure.restrict_apply hT,Measure.map_apply (p.meas _) hT,
    Measure.restrict_apply (hT.preimage (p.meas _))]
  have eq : ν (T ∩ v.S) = ∑' b, (volume.restrict (Ioi (0:ℝ))).map (p.e b) (T ∩ v.S) := by
    exact (congrArg (fun μ : Measure Ω => μ (T ∩ v.S)) p.push).trans
      (Measure.sum_apply _ (hT.inter v.ms))
  rw [eq,tsum_eq_single (p.tag v.j)]
  · rw [Measure.map_apply (p.meas _) (hT.inter v.ms),
      Measure.restrict_apply ((hT.inter v.ms).preimage (p.meas _)),preimage_inter,inter_assoc]
    rfl
  intro b hb
  rw [Measure.map_apply (p.meas _) (hT.inter v.ms),
    Measure.restrict_apply ((hT.inter v.ms).preimage (p.meas _))]
  have hz : p.e b ⁻¹' (T ∩ v.S) ∩ Ioi (0:ℝ) = ∅ := by
    exact Set.eq_empty_iff_forall_notMem.mpr fun t ht =>
      hb (p.charts _ _ _ ht.2 (v.sub ht.1.2)).1
  rw [hz,measure_empty]

theorem wave (v : c.Slice) {F : Ω → ℍ → ℂ} (h : Measurable (Function.uncurry F)) (z : ℍ) :
    v.wave F z = ∫ t in p.pull v, F (p.e (p.tag v.j) t) z := by
  unfold R8Cover.Slice.wave
  rw [p.slice_restrict]
  have hf : Measurable (fun i => F i z) :=
    h.comp (measurable_id.prodMk measurable_const)
  exact integral_map (p.meas _).aemeasurable hf.aestronglyMeasurable
end R9Atlas

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9Pair

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open scoped InnerProductSpace ENNReal
open Set
namespace R9Atlas
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {c : R8Cover ν}
    (p : R9Atlas c)

theorem cross_measure [DecidableEq p.C] (v w : c.Slice) :
    (ν.real (v.S ∩ w.S) : ℂ) =
      (if p.tag v.j = p.tag w.j then (1:ℂ) else 0) *
      (volume.real (p.pull v ∩ p.pull w) : ℂ) := by
  have eq : ν (v.S ∩ w.S) = volume ((p.e (p.tag v.j) ⁻¹' w.S) ∩ p.pull v) := by
    rw [inter_comm,← Measure.restrict_apply w.ms,p.slice_restrict,
      Measure.map_apply (p.meas _) w.ms,Measure.restrict_apply (w.ms.preimage (p.meas _))]
  unfold Measure.real
  rw [eq]
  split
  next he =>
    rw [one_mul,show p.e (p.tag v.j) ⁻¹' w.S ∩ p.pull v = p.pull v ∩ p.pull w by
      unfold pull
      rw [he]
      ext t
      simp only [Set.mem_inter_iff,Set.mem_preimage]
      tauto]
  next he =>
    have hz : p.e (p.tag v.j) ⁻¹' w.S ∩ p.pull v = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun t ht =>
        he (p.charts w.j _ t ht.2.2 (w.sub ht.1)).1
    simp [hz]

def channel (F : Ω → ℍ → ℂ) (b : p.C) (t : ℝ) := F (p.e b t)

def IntervalGram [DecidableEq p.C] (N : ℕ) (F : Ω → ℍ → ℂ) : Prop :=
  ∀ (b d : p.C) (S T : Set ℝ) (u v : ℝ), 0 < u → MeasurableSet S → MeasurableSet T →
    S ⊆ Icc u v → T ⊆ Icc u v →
    (∫ z, (∫ t in T, p.channel F d t z) *
      conj (∫ t in S, p.channel F b t z) ∂levelMeasure N) =
      (if b = d then (1:ℂ) else 0) * (volume.real (S ∩ T) : ℂ)

theorem gram [DecidableEq p.C] {N : ℕ} {F : Ω → ℍ → ℂ}
    (hj : Measurable (Function.uncurry F)) (h : p.IntervalGram N F) :
    c.Gram N F := by
  intro v w
  simp_rw [p.wave _ hj,p.cross_measure]
  exact h _ _ _ _ (min (p.lo v.j) (p.lo w.j)) (max (p.hi v.j) (p.hi w.j))
    (lt_min (p.pos _) (p.pos _)) (p.measurable_pull v) (p.measurable_pull w)
    ((p.pull_sub v).trans (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)))
    ((p.pull_sub w).trans (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)))
end R9Atlas

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9Plane

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open scoped InnerProductSpace ENNReal
open Set

structure R9Plane {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) where
  C : Type
  finite : Fintype C
  nonempty : Nonempty C
  e : C → ℝ → Ω
  measAxis : ∀ b, Measurable (e b)
  emb : ∀ b, MeasurableEmbedding (fun t : Ioi (0:ℝ) => e b t)
  sep : ∀ b d t u, 0 < t → 0 < u → e b t = e d u → b = d
  push : ν = Measure.sum (fun b => (volume.restrict (Ioi (0:ℝ))).map (e b))

namespace R9Plane
local instance {Ω : Type} [MeasurableSpace Ω] {ν₀ : Measure Ω} (p₀ : R9Plane ν₀) : Fintype p₀.C := p₀.finite
local instance {Ω : Type} [MeasurableSpace Ω] {ν₀ : Measure Ω} (p₀ : R9Plane ν₀) : Nonempty p₀.C := p₀.nonempty
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} (p : R9Plane ν)

def pair : ℕ → p.C × ℕ := (exists_surjective_nat (p.C × ℕ)).choose

theorem surj : Function.Surjective p.pair := (exists_surjective_nat _).choose_spec

def tag (n : ℕ) := (p.pair n).1
def hi (n : ℕ) := ((p.pair n).2 : ℝ)+1
def lo (n : ℕ) := (p.hi n)⁻¹
def D (n : ℕ) := p.e (p.tag n) '' Icc (p.lo n) (p.hi n)

theorem pos (n : ℕ) : 0 < p.lo n := by unfold lo hi; positivity
theorem meas (n : ℕ) : MeasurableSet (p.D n) :=
  by
    have he : p.D n = (fun t : Ioi (0:ℝ) => p.e (p.tag n) t) ''
        ((Subtype.val : Ioi (0:ℝ) → ℝ) ⁻¹' Icc (p.lo n) (p.hi n)) := by
      ext i
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨⟨t,(p.pos n).trans_le ht.1⟩,ht,rfl⟩
      · rintro ⟨t,ht,rfl⟩
        exact ⟨t,ht,rfl⟩
    rw [he]
    exact (p.emb _).measurableSet_image' (measurable_subtype_coe measurableSet_Icc)

theorem charts (n : ℕ) (b : p.C) (t : ℝ) (ht : 0 < t) (hm : p.e b t ∈ p.D n) :
    b = p.tag n ∧ t ∈ Icc (p.lo n) (p.hi n) := by
  obtain ⟨u,hu,he⟩ := hm
  have h := p.sep _ _ _ _ ht ((p.pos n).trans_le hu.1) he.symm
  subst b
  have hh : (⟨u,(p.pos n).trans_le hu.1⟩ : Ioi (0:ℝ)) = ⟨t,ht⟩ :=
    (p.emb (p.tag n)).injective he
  rw [show t = u from congrArg Subtype.val hh.symm]
  exact ⟨rfl,hu⟩

theorem finite_block (n : ℕ) : ν (p.D n) ≠ ∞ := by
  rw [show ν (p.D n) = _ from congrArg (fun μ : Measure Ω => μ (p.D n)) p.push,
    Measure.sum_apply _ (p.meas n),tsum_fintype]
  apply ne_top_of_lt
  apply ENNReal.sum_lt_top.mpr
  intro b _
  rw [Measure.map_apply (p.measAxis b) (p.meas n),
    Measure.restrict_apply ((p.meas n).preimage (p.measAxis b))]
  exact (measure_mono (show p.e b ⁻¹' p.D n ∩ Ioi 0 ⊆ Icc (p.lo n) (p.hi n)
    from fun t ht => (p.charts n b t ht.2 ht.1).2)).trans_lt measure_Icc_lt_top

theorem contains (b : p.C) {t : ℝ} (ht : 0 < t) : ∃ n, p.e b t ∈ p.D n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max t t⁻¹)
  obtain ⟨n,hn⟩ := p.surj (b,m)
  refine ⟨n,t,?_,?_⟩
  · simp only [lo,hi,hn,Set.mem_Icc]
    exact ⟨(inv_le_comm₀ (by positivity) ht).mpr (by linarith [(max_lt_iff.mp hm).2]),
      by linarith [(max_lt_iff.mp hm).1]⟩
  · simp [tag,hn]

theorem cover : ∀ᵐ i ∂ν, ∃ n, i ∈ p.D n := by
  have hh : MeasurableSet {i | ¬ ∃ n, i ∈ p.D n} := by
    convert (MeasurableSet.iUnion p.meas).compl using 1
    ext; simp
  rw [ae_iff]
  rw [show ν {i | ¬ ∃ n, i ∈ p.D n} = _ from
    congrArg (fun μ : Measure Ω => μ {i | ¬ ∃ n, i ∈ p.D n}) p.push,Measure.sum_apply _ hh]
  apply ENNReal.tsum_eq_zero.mpr
  intro b
  rw [Measure.map_apply (p.measAxis b) hh,Measure.restrict_apply
    (hh.preimage (p.measAxis b))]
  exact measure_mono_null (t:=∅)
    (fun t ht => (ht.1 (p.contains b ht.2)).elim) measure_empty

def blocks : R8Cover ν := ⟨p.D,p.cover,p.meas,p.finite_block⟩

def atlas : R9Atlas p.blocks :=
  ⟨p.C,p.e,fun b => (p.measAxis b),p.push,p.tag,p.lo,p.hi,p.pos,p.charts⟩

end R9Plane

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9Chart

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open scoped InnerProductSpace ENNReal
open Set
namespace R9Plane
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} (p : R9Plane ν)

local instance {Ω : Type} [MeasurableSpace Ω] {ν₀ : Measure Ω} (p₀ : R9Plane ν₀) : Fintype p₀.C := p₀.finite
local instance {Ω : Type} [MeasurableSpace Ω] {ν₀ : Measure Ω} (p₀ : R9Plane ν₀) : Nonempty p₀.C := p₀.nonempty

def W : Set Ω := {i | ∃ b t, 0 < t ∧ p.e b t = i}

theorem full : ∀ᵐ i ∂ν, i ∈ p.W := by
  filter_upwards [p.cover] with i hi
  obtain ⟨j,t,ht,he⟩ := hi
  exact ⟨_,t,(p.pos j).trans_le ht.1,he⟩

def family (F : Ω → ℍ → ℂ) (b : p.C) (t : ℝ) := F (p.e b t)

theorem joint {F : Ω → ℍ → ℂ} (hf : ∀ b, R9MS.LocalFamily (p.family F b))
    (hz : ∀ i ∉ p.W, F i = 0) : Measurable (Function.uncurry F) := by
  have ht (s : Set ℂ) (hs : MeasurableSet s) (h0 : 0 ∉ s) :
      MeasurableSet (Function.uncurry F ⁻¹' s) := by
    have he : Function.uncurry F ⁻¹' s =
        ⋃ b : p.C, Prod.map (fun t : Ioi (0:ℝ) => p.e b t) (id : ℍ → ℍ) ''
          (Prod.map (Subtype.val : Ioi (0:ℝ) → ℝ) (id : ℍ → ℍ) ⁻¹'
            (Function.uncurry (p.family F b) ⁻¹' s)) := by
      ext ⟨i,z⟩
      constructor
      · intro hi
        have hw : i ∈ p.W := by
          by_contra hn
          exact h0 (by simpa [Function.uncurry,hz i hn] using hi)
        obtain ⟨b,t,hp,rfl⟩ := hw
        exact Set.mem_iUnion.mpr ⟨b,(⟨t,hp⟩,z),hi,rfl⟩
      · intro hi
        obtain ⟨b,⟨t,w⟩,h,he⟩ := Set.mem_iUnion.mp hi
        rw [← he]
        exact h
    rw [he]
    exact MeasurableSet.iUnion fun b =>
      ((p.emb b).prodMap MeasurableEmbedding.id).measurableSet_image'
        ((measurable_subtype_coe.prodMap measurable_id) ((hf b).meas hs))
  intro s hs
  by_cases h0 : 0 ∈ s
  · simpa using (ht sᶜ hs.compl (by simpa using h0)).compl
  · exact ht s hs h0

theorem bounded {F : Ω → ℍ → ℂ} (hf : ∀ b, R9MS.LocalFamily (p.family F b))
    (j : ℕ) (K : Set ℍ) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ i ∈ p.blocks.D j, ∀ z ∈ K, ‖F i z‖ ≤ C := by
  obtain ⟨C,hC⟩ := (hf (p.tag j)).bound _ (p.hi j) (p.pos j) K hK
  refine ⟨C,?_⟩
  rintro i ⟨t,ht,rfl⟩ z hz
  exact hC t ht z hz

end R9Plane

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9Family

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

namespace R8Spectrum
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
  {N : ℕ} [NeZero N] {ε : ℤ} {B B' : Ω → ℕ → ℂ}

variable {r s : ℕ}

 
 
structure Waves (p : R8Spectrum Ω) (r s : ℕ) (ε : ℤ) (B B' : Ω → ℕ → ℂ) where
  q : R9Plane p.ν
  F : Ω → ℍ → ℂ
  A : Ω → ℤ → ℂ
  A' : Ω → ℤ → ℂ
  hr : (r:ℤ) ≠ 0
  b : ℤ
  d : ℤ
  hw : (r:ℤ)*1*d - (s:ℤ)*b*1 = 1
  off : ∀ i ∉ q.W, F i = 0 ∧ A i = 0 ∧ A' i = 0
  labels : ∀ i, (∃ k, 2 ≤ k ∧ ∃ j, i = p.hol k j) ∨
    (∃ j, i = p.ord j) ∨ (∃ j, i = p.exc j) ∨ i ∈ q.W
  axis : ∀ a t, 0 < t → p.u (q.e a t) = t ∧ p.a (q.e a t) = 0
  base : ∀ i ∈ q.W, R8Induced (r*s) (p.u i) (F i)
  left : ∀ i ∈ q.W, rawExpansion (F i) (A i) (p.u i)
  right : ∀ i ∈ q.W, rawExpansion (fun z => F i (dyadicAtkinLehnerGL hr hw • z)) (A' i) (p.u i)
  table : ∀ i ∈ q.W, B i = r8Unbar (A i) 1 (p.u i) ∧ B' i = r8Unbar (A' i) ε (p.u i)

variable (w : p.Waves r s ε B B')

def Waves.incoming (hf : ∀ b, R9MS.LocalFamily (w.q.family w.F b)) :
    p.Incoming r s ε B B' where
  F := w.F
  A := w.A
  joint := w.q.joint hf (fun i hi => (w.off i hi).1)
  cont := by
    intro i
    by_cases hi : i ∈ w.q.W
    · exact (w.base i hi).regular.1
    · rw [(w.off i hi).1]
      exact continuous_const
  inv := by
    intro i
    by_cases hi : i ∈ w.q.W
    · exact (w.base i hi).regular.2
    · rw [(w.off i hi).1]
      exact fun _ _ _ => rfl
  modes := by
    intro i
    by_cases hi : i ∈ w.q.W
    · exact w.left i hi
    · simp [rawExpansion,horizontal,(w.off i hi).1,(w.off i hi).2.1]
  c := w.q.blocks
  bounded := w.q.bounded hf
  channels := {
    hr := w.hr
    b := w.b
    d := w.d
    hw := w.hw
    W := w.q.W
    support := w.q.full
    cover := w.labels
    ord := by
      rintro i ⟨b,t,ht,rfl⟩
      exact (w.axis b t ht).2
    base := w.base
    A' := w.A'
    right := by
      intro i
      by_cases hi : i ∈ w.q.W
      · exact w.right i hi
      · simp [rawExpansion,horizontal,(w.off i hi).1,(w.off i hi).2.2]
    table := w.table }

end R8Spectrum

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9Plancherel

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

namespace R8Spectrum
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
  {N : ℕ} [NeZero N] {ε : ℤ} {B B' : Ω → ℕ → ℂ}

open R9MS
variable {r s : ℕ} (w : p.Waves r s ε B B')

def Waves.PairInput (H : ℕ → (ℝ → ℍ → ℂ) → (ℝ → ℍ → ℂ) → ℂ → Prop) : Prop := by
  classical
  exact ∀ b d : w.q.C, H (r*s) (w.q.family w.F b) (w.q.family w.F d)
    (if b = d then 1 else 0)

theorem Waves.family (hh : w.PairInput GreenPair) (b : w.q.C) :
    LocalFamily (w.q.family w.F b) := (hh b b).1

theorem Waves.plancherel (hh : w.PairInput GreenPair) :
    w.q.blocks.Gram (r*s) w.F := by
  classical
  have hj := w.q.joint (w.family hh) (fun i hi => (w.off i hi).1)
  have diag (i : w.q.C) : R9CorePair (r*s) (w.q.family w.F i) (w.q.family w.F i) 1 := by
    convert (hh i i).corePair using 1
    split <;> simp_all
  apply w.q.atlas.gram hj
  intro b d S T u v hu hS hT hs ht
  exact r9_core_gram (diag b) (diag d) (hh b d).corePair hu hS hT hs ht

end R8Spectrum

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9Trace

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open R9MS
open scoped MatrixGroups

structure R9EigenData {Ω : Type} [MeasurableSpace Ω] (p : R8Spectrum Ω)
    (N : ℕ) (A : GL (Fin 2) ℝ) (ε : ℤ) (B B' : Ω → ℕ → ℂ) where
  d : p.GramExpansion N 1 B
  δ : Ω → ℂ
  unit : ∀ i, ‖δ i‖ = 1
  hol : ∀ k, 2 ≤ k → ∀ i, (∃ t, holEigen (d.F k i) t) ∧
      r9Slash k A (d.F k i) = δ (p.hol k i) • (d.F k i : ℍ → ℂ)
  ord : ∀ i, R8Eigen N (d.f i) ∧ ∀ z, d.f i (A • z) = δ (p.ord i) * d.f i z
  exc : ∀ i, R8Eigen N (d.g i) ∧ (0 < p.a (p.exc i) ∧ p.a (p.exc i) < 1/2) ∧
      ∀ z, d.g i (A • z) = δ (p.exc i) * d.g i z
  holR : ∀ k, 2 ≤ k → ∀ i, ∃ F : PeterssonCuspSpace N k,
      (F : ℍ → ℂ) = r9Slash k A (d.F k i) ∧ B' (p.hol k i) = holCoeff F
  ordR : ∀ i, whittakerTable (fun z => d.f i (A • z)) ε (B' (p.ord i)) (ordinaryK (p.u (p.ord i)))
  excR : ∀ i, whittakerTable (fun z => d.g i (A • z)) ε (B' (p.exc i)) (exceptionalK (p.a (p.exc i)))
  zero : ∀ i, B' i 0 = δ i * r8Signed ε (B i) 0

def R9EigenData.joint {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
    {N : ℕ} [NeZero N] {A : GL (Fin 2) ℝ} {ε : ℤ} {B B' : Ω → ℕ → ℂ}
    (e : R9EigenData p N A ε B B') (he : |ε| = 1) : p.Joint N ε B B' :=
  e.d.joint A he e.δ e.unit e.hol e.ord e.exc e.holR e.ordR e.excR e.zero

structure R9System (r s : ℕ) (ε : ℤ) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  mS : @MeasurableSingletonClass Ω mΩ
  p : @R8Spectrum Ω mΩ
  B : Ω → ℕ → ℂ
  B' : Ω → ℕ → ℂ
  w : let _ := mΩ; p.Waves r s ε B B'
  e : let _ := mΩ; R9EigenData p (r*s) (dyadicAtkinLehnerGL w.hr w.hw) ε B B'

abbrev R9PairPredicate := ℕ → (ℝ → ℍ → ℂ) → (ℝ → ℍ → ℂ) → ℂ → Prop

def R9Trace (H : R9PairPredicate) : Prop :=
  ∀ r s : ℕ, Odd r → Odd s → r.Coprime s →
    ∀ ε : ℤ, ∀ he : |ε| = 1, ∀ [NeZero (r*s)],
      ∃ D : R9System r s ε, let _ := D.mΩ; D.w.PairInput H ∧ R8Spectrum.Inversion (r:=r) (s:=s) (D.e.joint he) he

theorem r9_trace_of_green {H : R9PairPredicate}
    (hp : ∀ N F G k, H N F G k → GreenPair N F G k)
    (ht : R9Trace H) : R8Trace := by
  intro r s hr hs hc ε he h0
  obtain ⟨D,hg,hi⟩ := ht r s hr hs hc ε he
  let _ := D.mΩ
  let _ := D.mS
  have hh : D.w.PairInput GreenPair := fun b d => hp _ _ _ _ (hg b d)
  exact ⟨⟨D.Ω,D.mΩ,D.mS,D.p,D.B,D.B',D.e.joint he,D.w.incoming (D.w.family hh)⟩,
    D.w.plancherel hh,hi⟩

theorem frozen_of_green (hl : R9Local) (ht : R9Trace GreenPair) : Frozen :=
  frozen_of_weak_inversion hl (r9_trace_of_green (fun _ _ _ _ h => h) ht)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10OrthoWeight

-/
section
open Filter MeasureTheory Set UpperHalfPlane Matrix Finset
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

namespace R10Petersson
def peterssonPositiveSlash (k : ℕ) (A : GL (Fin 2) ℝ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (((Real.sqrt A.val.det : ℝ) : ℂ) / UpperHalfPlane.denom A z) ^ k * f (A • z)
private theorem continuous_peterssonPositiveSlash (k : ℕ) (A : GL (Fin 2) ℝ) {f : ℍ → ℂ}
    (hf : Continuous f) : Continuous (peterssonPositiveSlash k A f) := by
  have hDen : Continuous (fun z : ℍ => UpperHalfPlane.denom A z) :=
    (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const
  unfold peterssonPositiveSlash
  exact ((continuous_const.div hDen (UpperHalfPlane.denom_ne_zero A)).pow k).mul
    (hf.comp (continuous_const_smul A))

private theorem continuous_peterssonHorocycle {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ => horocyclePoint x y hy) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun x : ℝ => (⟨x, y⟩ : ℂ))
  exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)

private def peterssonHeightIntegrand {N k : ℕ} (A : GL (Fin 2) ℝ) (n : ℤ) {y : ℝ} (hy : 0 < y)
    (f : PeterssonCuspSpace N k) (x : ℝ) : ℂ :=
  peterssonPositiveSlash k A f (horocyclePoint x y hy) * cuspPhase (-n) x

private theorem integrableOn_peterssonHeightIntegrand {N k : ℕ} (A : GL (Fin 2) ℝ) (n : ℤ) {y : ℝ}
    (hy : 0 < y) (f : PeterssonCuspSpace N k) :
    IntegrableOn (peterssonHeightIntegrand A n hy f) (Ico (0 : ℝ) 1) volume := by
  have hA := (continuous_peterssonPositiveSlash k A (ModularFormClass.continuous f)).comp
    (continuous_peterssonHorocycle hy)
  have hPhase : Continuous (cuspPhase (-n)) := by unfold cuspPhase; fun_prop
  exact ((hA.mul hPhase).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self

 
 
def peterssonHeightFourierMap (N k : ℕ) (A : GL (Fin 2) ℝ) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    PeterssonCuspSpace N k →ₗ[ℂ] ℂ where
  toFun f := (Real.exp (2 * Real.pi * (n : ℝ) * y) : ℂ) *
    ∫ x in Ico (0 : ℝ) 1, peterssonHeightIntegrand A n hy f x
  map_add' f g := by
    have h (x : ℝ) : peterssonHeightIntegrand A n hy (f + g) x =
        peterssonHeightIntegrand A n hy f x + peterssonHeightIntegrand A n hy g x := by
      unfold peterssonHeightIntegrand peterssonPositiveSlash
      change _ * (f _ + g _) * _ = _
      ring
    simp_rw [h, integral_add (integrableOn_peterssonHeightIntegrand A n hy f)
      (integrableOn_peterssonHeightIntegrand A n hy g), mul_add]
  map_smul' t f := by
    have h (x : ℝ) : peterssonHeightIntegrand A n hy (t • f) x =
        t * peterssonHeightIntegrand A n hy f x := by
      unfold peterssonHeightIntegrand peterssonPositiveSlash
      change _ * (t * f _) * _ = _
      ring
    simp_rw [h, integral_const_mul, RingHom.id_apply, smul_eq_mul, mul_left_comm]

theorem peterssonHeightFourierMap_apply {N k : ℕ} (A : GL (Fin 2) ℝ) (n : ℤ) {y : ℝ} (hy : 0 < y)
    (f : PeterssonCuspSpace N k) :
    peterssonHeightFourierMap N k A n hy f = (Real.exp (2 * Real.pi * (n : ℝ) * y) : ℂ) *
      ∫ x in Ico (0 : ℝ) 1, peterssonPositiveSlash k A f (horocyclePoint x y hy) * cuspPhase (-n) x :=
  rfl
 
 
def peterssonCrossCoefficientWeight (k m n : ℕ) : ℝ :=
  peterssonCoefficientWeight k m * (Real.sqrt ((m : ℝ) * n) / n) ^ (k - 1)
 
 
theorem peterssonCrossCoefficientWeight_eq_sqrt_mul {k m n : ℕ}
    (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n) :
    peterssonCrossCoefficientWeight k m n =
      Real.sqrt (peterssonCoefficientWeight k m) * Real.sqrt (peterssonCoefficientWeight k n) := by
  let W (m : ℕ) := peterssonCoefficientWeight k m
  let R : ℝ := Real.sqrt ((m : ℝ) * n) / n
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hR : R ^ 2 = (m : ℝ) / n := by
    dsimp only [R]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hW : W m * ((m : ℝ) / n) ^ (k - 1) = W n := by
    have hExponent : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    dsimp only [W, peterssonCoefficientWeight]
    rw [hExponent, Real.rpow_natCast, Real.rpow_natCast,
      mul_right_comm, ← mul_pow]
    congr 2
    field_simp [Real.pi_ne_zero, hm'.ne', hn'.ne']
  have hWm : 0 ≤ W m := peterssonCoefficientWeight_nonneg hk hm
  have hWn : 0 ≤ W n := peterssonCoefficientWeight_nonneg hk hn
  have hL : 0 ≤ W m * R ^ (k - 1) := by
    have : 0 ≤ R := by dsimp only [R]; positivity
    positivity
  have hS : (W m * R ^ (k - 1)) ^ 2 = (Real.sqrt (W m) * Real.sqrt (W n)) ^ 2 := by
    rw [mul_pow, pow_right_comm R, hR, mul_pow, Real.sq_sqrt hWm, Real.sq_sqrt hWn, ← hW]
    ring
  exact (Real.sqrt_sq hL).symm.trans ((congrArg Real.sqrt hS).trans (Real.sqrt_sq (by positivity)))
variable {r s j N k m n : ℕ}

theorem height_eq [NeZero N] {A : GL (Fin 2) ℝ} (ha : 0 < A.det.val)
    {f g : PeterssonCuspSpace N k} (he : (g : ℍ → ℂ) = r9Slash k A f)
    (n : ℕ) {y : ℝ} (hy : 0 < y) :
    peterssonHeightFourierMap N k A n hy f = peterssonInfinityCoefficient g n := by
  rw [peterssonInfinityCoefficient_eq_integral g n hy,peterssonHeightFourierMap_apply,
    Int.cast_natCast]
  apply congrArg (fun z : ℂ => (Real.exp (2*Real.pi*n*y):ℂ) * z)
  apply integral_congr_ae
  filter_upwards with x
  rw [he,r9_slash_apply k ha,peterssonPositiveSlash,div_pow,div_eq_mul_inv,
    dyadicClosureGlobalZpowNeg,zpow_natCast]
  change ((Real.sqrt A.det.val:ℂ)^k * _) * _ * _ = _
  ring

theorem coeff_eq (hk : k = 2*j+2) (hm : 0 < m) (hn : 0 < n)
    (f g : PeterssonCuspSpace N k) :
    conj (holCoeff f m) * holCoeff g n =
      (↑(2*j+1:ℕ):ℂ) * ((peterssonCrossCoefficientWeight k m n:ℂ) *
        (conj (peterssonInfinityCoefficient f m) * peterssonInfinityCoefficient g n)) := by
  have hk' : 2 ≤ k := by omega
  have hu : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have he : (↑(2*j+1:ℕ):ℂ) = (Real.sqrt ((k:ℝ)-1):ℂ)^2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (sub_nonneg.mpr hu),hk]
    push_cast
    ring
  rw [he,peterssonCrossCoefficientWeight_eq_sqrt_mul hk' hm hn]
  simp only [holCoeff,map_mul,Complex.ofReal_mul,Complex.conj_ofReal]
  ring

theorem kloosterman_swap (q : ℕ) [NeZero q] (x y : ZMod q) :
    kloostermanSum q x y = kloostermanSum q y x := by
  unfold kloostermanSum
  rw [← Equiv.sum_comp (Equiv.inv (ZMod q)ˣ) (fun u =>
    ZMod.stdAddChar (x*(u : ZMod q) + y*(↑u⁻¹ : ZMod q)))]
  exact sum_congr rfl fun u _ => by simp [add_comm]

def rawGeom (hs : 0 < s) (hrs : r.Coprime s) (m n k : ℕ) : ℂ :=
  ∑' c : CrossCuspModulus r,
    letI : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
    let q := Real.sqrt r * (s * c.val : ℕ)
    let v := 2 * Real.pi * Real.sqrt ((m : ℝ) * n) / q
    kloostermanSum (s * c.val)
      ((↑(ZMod.unitOfCoprime r (hrs.mul_right c.property.2))⁻¹ : ZMod (s * c.val)) * (m : ℤ))
      (n : ℤ) * (q : ℂ)⁻¹ * Complex.besselJ (((k - 1 : ℕ) : ℂ)) (2 * (v : ℂ))

theorem raw_geom (hs : 0 < s) (hrs : r.Coprime s) (m n j : ℕ) :
    rawGeom hs hrs m n (2*j+2) = r9PeterssonGeom hs hrs m n j := by
  unfold rawGeom r9PeterssonGeom
  apply tsum_congr
  intro c
  letI : NeZero (s*c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
  dsimp only [r9Arith,crossCuspHeightArithmetic,r9Modulus,r9Arg]
  rw [show 2*j+2-1 = 2*j+1 by omega,← kloostermanSum_transfer_unit,kloosterman_swap,
    div_eq_mul_inv (kloostermanSum _ _ _)]
  congr 2
  push_cast
  ring

end R10Petersson
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10OrthoRaw

-/
section
open Filter MeasureTheory Set UpperHalfPlane Matrix Finset
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
namespace R10Petersson

abbrev BasisAt (N k : ℕ) :=
  Module.Basis (Fin (Module.finrank ℂ (PeterssonCuspSpace N k))) ℂ (PeterssonCuspSpace N k)

def Cross (r s : ℕ) (hs : 0 < s) (hrs : r.Coprime s) (A : GL (Fin 2) ℝ) : Prop :=
  1 < r → ∀ l : ℕ, 0 < l →
  let k := 2*l
  ∃ B : BasisAt (r*s) k, R8Gram (r*s) k (fun i => (B i : ℍ → ℂ)) ∧
    ∀ m n : ℕ, 0 < m → 0 < n → ∀ y : ℝ, ∀ hy : 0 < y,
    (peterssonCrossCoefficientWeight k m n:ℂ) *
      (∑ i, conj (peterssonInfinityCoefficient (B i) m) *
        peterssonHeightFourierMap (r*s) k A n hy (B i)) =
      ((↑(2*Real.pi:ℝ):ℂ)*(Complex.I^k)⁻¹) * rawGeom hs hrs m n k

def sameGeom {N : ℕ} (hN : 0 < N) (m n k : ℕ) : ℂ :=
  ∑' c : {c : ℕ // 0 < c},
    letI : NeZero (N*c.val) := ⟨(Nat.mul_pos hN c.property).ne'⟩
    let q := N*c.val
    kloostermanSum q (m:ℤ) (n:ℤ) * (q:ℂ)⁻¹ *
      Complex.besselJ (↑(k-1:ℕ):ℂ) (↑(4*Real.pi*Real.sqrt ((m:ℝ)*n)/q : ℝ):ℂ)

def Same (N : ℕ) (hN : 0 < N) : Prop :=
  ∀ l : ℕ, 0 < l →
  let k := 2*l
  ∃ B : BasisAt N k, R8Gram N k (fun i => (B i : ℍ → ℂ)) ∧
    ∀ m n : ℕ, 0 < m → 0 < n →
    (peterssonCrossCoefficientWeight k m n:ℂ) *
      (∑ i, conj (peterssonInfinityCoefficient (B i) m) *
        peterssonInfinityCoefficient (B i) n) =
      (if m=n then 1 else 0) +
      ((↑(2*Real.pi:ℝ):ℂ)*(Complex.I^k)⁻¹) * sameGeom hN m n k

theorem same_geom {s : ℕ} (hs : 0 < s) (hrs : Nat.Coprime 1 s) (m n k : ℕ) :
    sameGeom hs m n k = rawGeom hs hrs m n k := by
  let e : CrossCuspModulus 1 ≃ {c : ℕ // 0 < c} := {
    toFun := fun c => ⟨c.val,c.property.1⟩
    invFun := fun c => ⟨c.val,c.property,Nat.coprime_one_left c.val⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  unfold sameGeom rawGeom
  rw [← Equiv.tsum_eq e]
  apply tsum_congr
  intro c
  let _ : NeZero (s*c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
  have hu : ZMod.unitOfCoprime 1 (hrs.mul_right c.property.2) = 1 := by
    apply Units.ext
    simp
  dsimp only [e,Equiv.coe_fn_mk]
  rw [hu,inv_one,Units.val_one,one_mul,Nat.cast_one,Real.sqrt_one,one_mul]
  congr 2
  push_cast
  ring

theorem one_slash {s k : ℕ} {b d : ℤ} (hr : ((1:ℕ):ℤ) ≠ 0)
    (hw : ((1:ℕ):ℤ)*1*d - (s:ℤ)*b*1 = 1)
    (f : PeterssonCuspSpace (1*s) k) :
    r9Slash k (dyadicAtkinLehnerGL hr hw) f = f := by
  let M := dyadicAtkinLehnerMatrix ((1:ℕ):ℤ) s 1 b 1 d
  let γ : SL(2,ℤ) := ⟨M,det_dyadicAtkinLehnerMatrix hw⟩
  have hm : γ ∈ CongruenceSubgroup.Gamma0 (1*s) := by
    apply CongruenceSubgroup.Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    change ((1*s:ℕ):ℤ) ∣ ((1:ℕ):ℤ)*s*1
    simp
  have he : dyadicAtkinLehnerGL hr hw = Matrix.SpecialLinearGroup.mapGL ℝ γ := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rfl
  rw [he,r9_slash_level f hm]

end R10Petersson
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10OrthoApply

-/
section
open Filter MeasureTheory Set UpperHalfPlane Matrix Finset
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
namespace R10Petersson
variable {r s : ℕ} {b d : ℤ} (hr : (r:ℤ) ≠ 0)
    (hw : (r:ℤ)*1*d-(s:ℤ)*b*1 = 1) (hs : 0 < s) (hrs : r.Coprime s)

theorem full_formula (hx : Cross r s hs hrs (dyadicAtkinLehnerGL hr hw))
    (hy : r=1 → Same s hs) (j : ℕ) :
    let k := 2*j+2
    ∃ B : BasisAt (r*s) k, R8Gram (r*s) k (fun i => (B i : ℍ → ℂ)) ∧
      ∀ m n : ℕ, 0 < m → 0 < n →
      (peterssonCrossCoefficientWeight k m n:ℂ) *
        (∑ i, conj (peterssonInfinityCoefficient (B i) m) *
          peterssonHeightFourierMap (r*s) k (dyadicAtkinLehnerGL hr hw) n one_pos (B i)) =
        (if r=1 ∧ m=n then 1 else 0) +
          2*(Real.pi:ℂ)*(Complex.I^k)⁻¹*r9PeterssonGeom hs hrs m n j := by
  by_cases h : r=1
  · subst r
    have hs' : 0 < 1*s := by simpa using hs
    have h₁ : Same (1*s) hs' := by simpa only [one_mul] using hy rfl
    have ht := h₁ (j+1) (by omega)
    rw [show 2*(j+1)=2*j+2 by omega] at ht
    obtain ⟨B,hg,hb⟩ := ht
    let _ : NeZero (1*s) := ⟨hs'.ne'⟩
    refine ⟨B,hg,fun m n hm hn => ?_⟩
    have hp : 0 < (dyadicAtkinLehnerGL hr hw).det.val := by rw [r9_atkin_det]; norm_num
    have he (i) := height_eq hp (f:=B i) (g:=B i) (one_slash hr hw (B i)).symm n one_pos
    simp_rw [he]
    have hGeom : sameGeom hs' m n (2*j+2) = r9PeterssonGeom hs hrs m n j := by
      rw [← raw_geom,← same_geom]
      simp only [one_mul]
    rw [hb m n hm hn,hGeom]
    simp only [true_and,Complex.ofReal_mul,Complex.ofReal_ofNat]
  · have hr' : 1 < r := by omega
    have ht := hx hr' (j+1) (by omega)
    rw [show 2*(j+1)=2*j+2 by omega] at ht
    obtain ⟨B,hg,hb⟩ := ht
    refine ⟨B,hg,fun m n hm hn => ?_⟩
    rw [hb m n hm hn 1 one_pos,raw_geom]
    simp [h]

theorem transfer {ι : Type*} [Fintype ι] [NeZero (r*s)]
    (hx : Cross r s hs hrs (dyadicAtkinLehnerGL hr hw))
    (hy : r=1 → Same s hs) (j : ℕ)
    (F G : ι → PeterssonCuspSpace (r*s) (2*j+2))
    (hf : R8Gram (r*s) (2*j+2) (fun i => (F i : ℍ → ℂ)))
    (hF : Submodule.span ℂ (Set.range F) = ⊤)
    (hG : ∀ i, (G i : ℍ → ℂ) = r9Slash (2*j+2) (dyadicAtkinLehnerGL hr hw) (F i))
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∑ i, conj (holCoeff (F i) m) * holCoeff (G i) n =
      (↑(2*j+1:ℕ):ℂ)*((if r=1 ∧ m=n then 1 else 0) +
        2*(Real.pi:ℂ)*(Complex.I^(2*j+2))⁻¹*r9PeterssonGeom hs hrs m n j) := by
  obtain ⟨B,hg,hb⟩ := full_formula hr hw hs hrs hx hy j
  have hp : 0 < (dyadicAtkinLehnerGL hr hw).det.val := by
    rw [r9_atkin_det]
    exact_mod_cast Nat.pos_of_ne_zero (by exact_mod_cast hr : r ≠ 0)
  have he (i) := height_eq hp (f:=F i) (g:=G i) (hG i) n one_pos
  simp_rw [coeff_eq (j:=j) rfl hm hn,← he,← Finset.mul_sum]
  rw [← hb m n hm hn]
  exact congrArg (fun x => (↑(2*j+1:ℕ):ℂ) *
    ((peterssonCrossCoefficientWeight (2*j+2) m n:ℂ) * x))
    (r10_basis_invariant hf hF hg B.span_eq (peterssonInfinityLinear m)
      (peterssonHeightFourierMap _ _ (dyadicAtkinLehnerGL hr hw) n one_pos))

end R10Petersson

open R10Petersson
namespace R9EigenData
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
    {r s : ℕ} [NeZero (r*s)] {b d : ℤ} {hr : (r:ℤ) ≠ 0}
    {hw : (r:ℤ)*1*d-(s:ℤ)*b*1 = 1}
    {ε : ℤ} {B B' : Ω → ℕ → ℂ}
    (e : R9EigenData p (r*s) (dyadicAtkinLehnerGL hr hw) ε B B')

def HolComplete : Prop := ∀ j : ℕ, Submodule.span ℂ (Set.range (e.d.F (2*j+2))) = ⊤

theorem petersson (he : |ε| = 1) {hs : 0 < s} {hrs : r.Coprime s}
    (hf : e.HolComplete) (hx : Cross r s hs hrs (dyadicAtkinLehnerGL hr hw))
    (hy : r=1 → Same s hs) :
    R8Spectrum.R9Petersson (e.joint he).d ((e.joint he).right he) hs hrs := by
  intro m n hm hn j
  exact transfer hr hw hs hrs hx hy j _ _ (e.d.holGram _ (by omega)) (hf j)
    (fun i => (e.hol _ (by omega) i).2.symm) m n hm hn

end R9EigenData
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10OrthoTiles

-/
section
open Filter MeasureTheory Set UpperHalfPlane Matrix Finset
open scoped MatrixGroups UpperHalfPlane ENNReal ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
namespace R10Petersson

private theorem volume_vertical_line (a : ℝ) : volume {z : ℂ | z.re = a} = 0 := by
  let e := Complex.measurableEquivRealProd
  have h := Complex.volume_preserving_equiv_real_prod
  have hS : MeasurableSet (({a} : Set ℝ) ×ˢ (univ : Set ℝ)) := (measurableSet_singleton _).prod MeasurableSet.univ
  rw [show {z : ℂ | z.re = a} = e ⁻¹' (({a} : Set ℝ) ×ˢ (univ : Set ℝ)) by ext; simp [e],
    h.measure_preimage hS.nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp

private theorem volume_unit_circle : volume (Metric.sphere (0 : ℂ) 1) = 0 := by
  have hball : volume (Metric.ball (0 : ℂ) 1) ≠ ∞ :=
    ne_top_of_le_ne_top ((isCompact_closedBall (0 : ℂ) 1).measure_ne_top) (measure_mono Metric.ball_subset_closedBall)
  rw [← Metric.closedBall_sdiff_ball,
    measure_sdiff Metric.ball_subset_closedBall Metric.isOpen_ball.measurableSet.nullMeasurableSet hball,
    Complex.volume_closedBall, Complex.volume_ball, tsub_self]

private theorem volume_modular_boundary : (volume : Measure ℍ) (ModularGroup.fd \ ModularGroup.fdo) = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  apply setLIntegral_measure_zero
  let B := Metric.sphere (0 : ℂ) 1 ∪ ({z : ℂ | z.re = 1 / 2} ∪ {z : ℂ | z.re = -(1 / 2)})
  have hB : volume B = 0 := measure_union_null volume_unit_circle
    (measure_union_null (volume_vertical_line _) (volume_vertical_line _))
  apply measure_mono_null _ hB
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨⟨h₁, h₂⟩, hnot⟩ := hz
  by_cases h : 1 < Complex.normSq (z : ℂ)
  · have hs : ¬ |z.re| < 1 / 2 := fun h' => hnot ⟨h, h'⟩
    have heq : |z.re| = 1 / 2 := le_antisymm h₂ (le_of_not_gt hs)
    exact Or.inr ((eq_or_eq_neg_of_abs_eq heq))
  · have heq : Complex.normSq (z : ℂ) = 1 := le_antisymm (le_of_not_gt h) h₁
    have hn : ‖(z : ℂ)‖ = 1 := by
      rw [Complex.normSq_eq_norm_sq] at heq
      nlinarith [norm_nonneg (z : ℂ)]
    exact Or.inl (by simpa only [Metric.mem_sphere, dist_zero_right] using hn)

private theorem subgroup_transversal_map_bijective {G G' I : Type*} [Group G] [Group G']
    (φ : G →* G') (hφ : Function.Surjective φ) (L : Subgroup G) (r : I → G)
    (hr : Function.Bijective (fun p : L × I => (p.1 : G) * r p.2))
    (hKer : ∀ a, φ a = 1 → a ∈ L) :
    Function.Bijective (fun p : L.map φ × I => (p.1 : G') * φ (r p.2)) := by
  constructor
  · rintro ⟨a, i⟩ ⟨b, j⟩ h
    change (a : G') * φ (r i) = (b : G') * φ (r j) at h
    obtain ⟨a₀, ha₀, ha⟩ := a.property
    obtain ⟨b₀, hb₀, hb⟩ := b.property
    rw [← ha, ← hb, ← φ.map_mul, ← φ.map_mul] at h
    let d := (a₀ * r i) * (b₀ * r j)⁻¹
    have hd : d ∈ L := hKer d (by simp [d, h])
    have hdec : (d * b₀) * r j = a₀ * r i := by simp [d, mul_assoc]
    have hh : ((⟨d * b₀, L.mul_mem hd hb₀⟩ : L), j) =
        ((⟨a₀, ha₀⟩ : L), i) := hr.injective hdec
    have hij : i = j := (congrArg Prod.snd hh).symm
    subst j
    have hmul : (a : G') * φ (r i) = (b : G') * φ (r i) := by
      simpa only [φ.map_mul, ha, hb] using h
    exact Prod.ext (Subtype.ext (mul_right_cancel hmul)) rfl
  · intro x
    obtain ⟨y, rfl⟩ := hφ x
    obtain ⟨⟨a, i⟩, h⟩ := hr.surjective y
    exact ⟨(⟨φ a, ⟨a, a.property, rfl⟩⟩, i), (φ.map_mul _ _).symm.trans (congrArg φ h)⟩

theorem center_sub (N : ℕ) :
    CongruenceSubgroup.Gamma0 N ⊔ Subgroup.center SL(2,ℤ) = CongruenceSubgroup.Gamma0 N := by
  apply sup_eq_left.mpr
  intro γ hγ
  have he := congrArg (fun A : SL(2,ℤ) => A.val 1 1)
    (Subgroup.mem_center_iff.mp hγ ModularGroup.T)
  change (ModularGroup.T.val * γ.val) 1 1 = (γ.val * ModularGroup.T.val) 1 1 at he
  simp [Matrix.mul_apply,Fin.sum_univ_two,ModularGroup.T] at he
  exact CongruenceSubgroup.Gamma0_mem.mpr (by rw [he];simp)

private theorem out_inv_bijective {G : Type*} [Group G] (L : Subgroup G) :
    Function.Bijective (fun p : L × (G ⧸ L) => (p.1:G) * p.2.out⁻¹) := by
  have hc (a : L) (q : G ⧸ L) :
      QuotientGroup.mk ((a.val*q.out⁻¹)⁻¹) = q := by
    refine Eq.trans ?_ (QuotientGroup.out_eq' q)
    apply QuotientGroup.eq.mpr
    simpa only [inv_inv,mul_assoc,inv_mul_cancel,mul_one] using a.property
  constructor
  · rintro ⟨a,q⟩ ⟨b,p⟩ h
    change a.val*q.out⁻¹ = b.val*p.out⁻¹ at h
    have hq : q = p := (hc a q).symm.trans (by rw [h,hc])
    subst p
    exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
  · intro g
    let q : G ⧸ L := QuotientGroup.mk g⁻¹
    have hm : g*q.out ∈ L := by
      simpa only [inv_inv] using (QuotientGroup.eq.mp (QuotientGroup.out_eq' q).symm :
        (g⁻¹)⁻¹*q.out ∈ L)
    exact ⟨(⟨g*q.out,hm⟩,q),by simp⟩

abbrev Cosets (N : ℕ) := SL(2,ℤ) ⧸ CongruenceSubgroup.Gamma0 N

def rep {N : ℕ} (q : Cosets N) := modularPerm (q.out⁻¹)

theorem rep_bijective (N : ℕ) :
    Function.Bijective (fun p : Gamma0Perm N × Cosets N => (p.1:ModularPermGroup)*rep p.2) := by
  apply subgroup_transversal_map_bijective modularPermHom modularPerm_surjective
    (CongruenceSubgroup.Gamma0 N) (fun q : Cosets N => q.out⁻¹) (out_inv_bijective _)
  intro a ha
  have hm : modularPerm a = modularPerm 1 := ha.trans modularPermHom.map_one.symm
  rcases (modularPerm_eq_iff a 1).mp hm with h|h <;> simp [h,CongruenceSubgroup.Gamma0_mem]

theorem fd_eq_fdo : ModularGroup.fd =ᵐ[(volume : Measure ℍ)] ModularGroup.fdo := by
  rw [ae_eq_set]
  exact ⟨volume_modular_boundary,by rw [Set.diff_eq_empty.mpr ModularGroup.fdo_subset_fd,measure_empty]⟩

end R10Petersson
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10OrthoCosets

-/
section
open Filter MeasureTheory Set UpperHalfPlane Matrix Finset
open scoped MatrixGroups UpperHalfPlane ENNReal ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
namespace R10Petersson

variable {N k : ℕ} {ι : Type*} [Fintype ι] {F : ι → PeterssonCuspSpace N k}

theorem all_integrable (hf : R8Gram N k (fun i => (F i : ℍ → ℂ)))
    (hF : Submodule.span ℂ (Set.range F) = ⊤) (f g : PeterssonCuspSpace N k) :
    Integrable (petersson (k:ℤ) f g) (levelMeasure N) := by
  have hsum (c : ι → ℂ) (z : ℍ) : (∑ i, c i • F i : PeterssonCuspSpace N k) z = ∑ i, c i*F i z := by
    let ev : PeterssonCuspSpace N k →+ ℂ := {
      toFun := fun f => f z
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    exact map_sum ev (fun j => c j • F j) univ
  have hm (g : PeterssonCuspSpace N k) : g ∈ Submodule.span ℂ (Set.range F) := by simp [hF]
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hm f)
  obtain ⟨d,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hm g)
  have he : petersson (k:ℤ) (∑ i, c i • F i : PeterssonCuspSpace N k)
      (∑ j, d j • F j : PeterssonCuspSpace N k) =
      (fun z => ∑ i, ∑ j, (conj (c i)*d j) * petersson (k:ℤ) (F i) (F j) z) := by
    funext z
    simp only [petersson,hsum,map_sum,map_mul,mul_sum,sum_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl fun _ _ => by ring)
  rw [he]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hf.integrable (fun i => ModularFormClass.continuous (F i)) i j).const_mul _

variable [NeZero N]
local instance cosetFintype (N : ℕ) [NeZero N] : Fintype (Cosets N) := Fintype.ofFinite _

  
def innerCosets (f g : PeterssonCuspSpace N k) : ℂ :=
  ∑ q : Cosets N, ∫ z in ModularGroup.fd, petersson (k:ℤ)
    ((f : ℍ → ℂ) ∣[(k:ℤ)] (q.out)⁻¹) ((g : ℍ → ℂ) ∣[(k:ℤ)] (q.out)⁻¹) z

theorem innerCosets_eq (hf : R8Gram N k (fun i => (F i : ℍ → ℂ)))
    (hF : Submodule.span ℂ (Set.range F) = ⊤) (f g : PeterssonCuspSpace N k) :
    innerCosets f g = r10Pair f g := by
  let P := petersson (k:ℤ) f g
  let U := ⋃ i : Cosets N, rep i • ModularGroup.fdo
  have hU : IsFundamentalDomain (Gamma0Perm N) U volume :=
    coset_tiles_isFundamentalDomain modular_isFundamentalDomain _ rep (rep_bijective N)
  have hi : IntegrableOn P (gamma0FundamentalDomain N) := all_integrable hf hF f g
  have hiU : IntegrableOn P U :=
    ((gamma0_isFundamentalDomain N).integrableOn_iff hU (r9_petersson_level f g)).mp hi
  have ht (q : Cosets N) : IntegrableOn (fun z => P (rep q • z)) ModularGroup.fdo := by
    have hmp := (measurePreserving_smul (rep q) (volume:Measure ℍ)).restrict_image_emb
      (measurableEmbedding_const_smul _) ModularGroup.fdo
    exact hmp.integrable_comp_of_integrable (hiU.mono_set (Set.subset_iUnion (fun i : Cosets N => rep i • ModularGroup.fdo) q))
  have h := poincare_unfold modular_isFundamentalDomain (Gamma0Perm N)
    (gamma0_isFundamentalDomain N) rep (rep_bijective N)
    P (fun _ => 1) (r9_petersson_level f g) (fun _ _ => rfl) (by simpa only [star_one,mul_one] using hi)
  simp only [tsum_fintype,star_one,mul_one] at h
  refine Eq.trans ?_ h
  rw [integral_finsetSum _ (fun q _ => ht q)]
  apply Finset.sum_congr rfl
  intro q _
  rw [setIntegral_congr_set fd_eq_fdo]
  apply integral_congr_ae
  filter_upwards with z
  exact petersson_slash_SL (k:ℤ) f g q.out⁻¹ z

theorem gram_of_cosets (hf : R8Gram N k (fun i => (F i : ℍ → ℂ)))
    (hF : Submodule.span ℂ (Set.range F) = ⊤)
    {κ : Type*} [DecidableEq κ] {G : κ → PeterssonCuspSpace N k}
    (hg : ∀ i j, innerCosets (G i) (G j) = if i=j then 1 else 0) :
    R8Gram N k (fun i => (G i : ℍ → ℂ)) := by
  simp_rw [innerCosets_eq hf hF] at hg
  exact ⟨fun i => (hg i i).trans (ite_eq_left rfl),fun i j h => (hg i j).trans (ite_eq_right h)⟩

end R10Petersson
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10OrthoOriginal

-/
section
open MeasureTheory UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
namespace R10Petersson

def OriginalCross (r s : ℕ) [NeZero (r*s)] (hs : 0 < s) (hrs : r.Coprime s) (A : GL (Fin 2) ℝ) : Prop :=
  1 < r → ∀ l : ℕ, 0 < l →
  let k := 2*l
  ∃ B : BasisAt (r*s) k, (∀ i j, innerCosets (B i) (B j) = if i=j then 1 else 0) ∧
    ∀ m n : ℕ, 0 < m → 0 < n → ∀ y : ℝ, ∀ hy : 0 < y,
    (peterssonCrossCoefficientWeight k m n:ℂ) *
      (∑ i, conj (peterssonInfinityCoefficient (B i) m) *
        peterssonHeightFourierMap (r*s) k A n hy (B i)) =
      ((↑(2*Real.pi:ℝ):ℂ)*(Complex.I^k)⁻¹) * rawGeom hs hrs m n k

def OriginalSame (N : ℕ) [NeZero N] (hN : 0 < N) : Prop :=
  ∀ l : ℕ, 0 < l →
  let k := 2*l
  ∃ B : BasisAt N k, (∀ i j, innerCosets (B i) (B j) = if i=j then 1 else 0) ∧
    ∀ m n : ℕ, 0 < m → 0 < n →
    (peterssonCrossCoefficientWeight k m n:ℂ) *
      (∑ i, conj (peterssonInfinityCoefficient (B i) m) *
        peterssonInfinityCoefficient (B i) n) =
      (if m=n then 1 else 0) +
      ((↑(2*Real.pi:ℝ):ℂ)*(Complex.I^k)⁻¹) * sameGeom hN m n k

def Spanning (N : ℕ) : Prop :=
  ∀ l : ℕ, 0 < l → ∃ ι : Type, ∃ _ : Fintype ι, ∃ F : ι → PeterssonCuspSpace N (2*l),
    R8Gram N (2*l) (fun i => (F i : ℍ → ℂ)) ∧ Submodule.span ℂ (Set.range F) = ⊤

theorem original_cross {r s : ℕ} [NeZero (r*s)] {hs : 0 < s} {hrs : r.Coprime s}
    {A : GL (Fin 2) ℝ} (hf : Spanning (r*s))
    (hx : OriginalCross r s hs hrs A) : Cross r s hs hrs A := by
  intro hr l hl
  obtain ⟨ι,hι,F,hg,hF⟩ := hf l hl
  obtain ⟨B,hb,ht⟩ := hx hr l hl
  exact ⟨B,gram_of_cosets hg hF hb,ht⟩

theorem original_same {N : ℕ} [NeZero N] {hN : 0 < N} (hf : Spanning N)
    (hx : OriginalSame N hN) : Same N hN := by
  intro l hl
  obtain ⟨ι,hι,F,hg,hF⟩ := hf l hl
  obtain ⟨B,hb,ht⟩ := hx l hl
  exact ⟨B,gram_of_cosets hg hF hb,ht⟩

end R10Petersson

open R10Petersson
namespace R9EigenData
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
    {r s : ℕ} [NeZero (r*s)] {b d : ℤ} {hr : (r:ℤ) ≠ 0}
    {hw : (r:ℤ)*1*d-(s:ℤ)*b*1 = 1}
    {ε : ℤ} {B B' : Ω → ℕ → ℂ}
    (e : R9EigenData p (r*s) (dyadicAtkinLehnerGL hr hw) ε B B')

theorem hol_spanning (hf : e.HolComplete) : Spanning (r*s) := by
  intro l hl
  rw [show 2*l = 2*(l-1)+2 by omega]
  exact ⟨_,inferInstance,e.d.F _,e.d.holGram _ (by omega),hf (l-1)⟩

theorem original_petersson (he : |ε| = 1) {hs : 0 < s} {hrs : r.Coprime s}
    (hf : e.HolComplete)
    (hx : OriginalCross r s hs hrs (dyadicAtkinLehnerGL hr hw))
    (hy : r=1 → let _ : NeZero s := ⟨hs.ne'⟩; OriginalSame s hs) :
    R8Spectrum.R9Petersson (e.joint he).d ((e.joint he).right he) hs hrs := by
  let _ : NeZero s := ⟨hs.ne'⟩
  have hsp := e.hol_spanning hf
  exact e.petersson he hf (original_cross hsp hx) fun h =>
    original_same (by simpa only [h,one_mul] using hsp) (hy h)

end R9EigenData
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10OrthoOrbital

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson

open Complex Filter MeasureTheory Set
open scoped FourierTransform Topology

noncomputable section

private theorem integral_peterssonLaplaceMoment (j : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Ioi (0 : ℝ), (t : ℂ)^j * Complex.exp (-z * (t : ℂ))) =
      (j.factorial : ℂ) * (z ^ (j + 1))⁻¹ := by
  let F (k : ℕ) (t : ℝ) := (t : ℂ)^k * Complex.exp (-z * (t : ℂ))
  have hz₀ : z ≠ 0 := fun h => by simp [h] at hz
  have hnorm (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      ‖F k t‖ = t ^ k * Real.exp (-z.re * t) := by
    simp [F, norm_pow, Complex.norm_exp, Complex.mul_re, Real.norm_of_nonneg ht]
  have hInt (k : ℕ) : IntegrableOn (F k) (Ioi (0 : ℝ)) := by
    have hM := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1) (b := z.re)
      (by have h : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) (by norm_num) hz
    simp only [Real.rpow_one, Real.rpow_natCast] at hM
    refine hM.mono' ?_ ?_
    · unfold F
      fun_prop
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      exact (hnorm k t (le_of_lt ht)).le
  have hLim (k : ℕ) : Tendsto (F k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) z.re hz
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hnorm k t ht, Real.rpow_natCast, neg_mul]
  have hD (t : ℝ) : HasDerivAt (F 0) (-z * F 0 t) t := by
    have h := ((hasDerivAt_id (t : ℂ)).const_mul (-z)).cexp.comp_ofReal
    simpa only [F, pow_zero, one_mul, id_eq, mul_one, mul_comm] using h
  change (∫ t in Ioi (0 : ℝ), F j t) = _
  induction j with
  | zero =>
      have hD' (t : ℝ) : HasDerivAt (fun u => (-z)⁻¹ * F 0 u) (F 0 t) t := by
        simpa only [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hz₀), one_mul]
          using (hD t).const_mul (-z)⁻¹
      have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hD' t) (hInt 0)
        (by simpa only [mul_zero] using (hLim 0).const_mul (-z)⁻¹)
      simpa [F] using h
  | succ j ih =>
      have hD' (t : ℝ) :
          HasDerivAt (F (j + 1)) (((j + 1 : ℕ) : ℂ) * F j t - z * F (j + 1) t) t := by
        have h := (((hasDerivAt_id (t : ℂ)).pow (j + 1)).mul
          ((hasDerivAt_id (t : ℂ)).const_mul (-z)).cexp).comp_ofReal
        convert h using 1
        · dsimp only [F]
          simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
        · dsimp only [F]
          simp only [Pi.pow_apply, id_eq, mul_one, Nat.add_sub_cancel]
          ring
      have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hD' t)
        (((hInt j).const_mul _).sub ((hInt (j + 1)).const_mul z)) (hLim (j + 1))
      have hZero : F (j + 1) 0 = 0 := by simp [F]
      rw [hZero, sub_zero, integral_sub ((hInt j).const_mul _) ((hInt (j + 1)).const_mul z),
        integral_const_mul, integral_const_mul, ih, sub_eq_zero] at h
      calc
        _ = z⁻¹ * (z * ∫ t in Ioi (0 : ℝ), F (j + 1) t) := by
          rw [← mul_assoc, inv_mul_cancel₀ hz₀, one_mul]
        _ = _ := by
          rw [← h, Nat.factorial_succ, Nat.cast_mul, pow_succ z (j + 1), mul_inv]
          ring

private def peterssonGammaDensity (j : ℕ) (y : ℝ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator (fun t => (t : ℂ)^j * Complex.exp (-((2 * Real.pi * y * t : ℝ) : ℂ)))

private theorem integrable_peterssonGammaDensity (j : ℕ) {y : ℝ} (hy : 0 < y) :
    Integrable (peterssonGammaDensity j y) := by
  rw [peterssonGammaDensity, integrable_indicator_iff measurableSet_Ioi]
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (j : ℝ)) (p := 1) (b := 2 * Real.pi * y)
    (by have h : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith) (by norm_num) (by positivity)).ofReal.congr_fun
      ?_ measurableSet_Ioi
  intro t _
  change (((t ^ (j : ℝ) * Real.exp (-(2 * Real.pi * y) * t ^ (1 : ℝ))) : ℝ) : ℂ) = _
  rw [Real.rpow_natCast, Real.rpow_one, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp,
    neg_mul, Complex.ofReal_neg]

private theorem fourier_peterssonGammaDensity (j : ℕ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    𝓕 (peterssonGammaDensity j y) x =
      (j.factorial : ℂ) * ((((2 * Real.pi : ℝ) : ℂ) * ((y : ℂ) + (x : ℂ) * I)) ^ (j + 1))⁻¹ := by
  let z : ℂ := ((2 * Real.pi : ℝ) : ℂ) * ((y : ℂ) + (x : ℂ) * I)
  have hz : 0 < z.re := by
    simp only [z, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    positivity
  rw [Real.fourier_real_eq_integral_exp_smul, peterssonGammaDensity]
  simp only [smul_eq_mul]
  calc
    _ = ∫ t in Ioi (0 : ℝ), Complex.exp (((-2 * Real.pi * t * x : ℝ) : ℂ) * I) *
          ((t : ℂ)^j * Complex.exp (-((2 * Real.pi * y * t : ℝ) : ℂ))) := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · simp only [indicator_of_mem ht]
      · simp only [indicator_of_notMem ht, mul_zero]
    _ = ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ j * Complex.exp (-z * (t : ℂ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp only
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      dsimp [z]
      push_cast
      ring
    _ = _ := integral_peterssonLaplaceMoment j hz

private theorem integrable_peterssonLinePower_aux (h : ℕ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ => (((y : ℂ) + (x : ℂ) * I) ^ (h + 2))⁻¹) := by
  let A : ℝ := (min 1 (y ^ 2))⁻¹
  let z (x : ℝ) : ℂ := (y : ℂ) + (x : ℂ) * I
  have hA : 0 < A := inv_pos.mpr (lt_min zero_lt_one (sq_pos_of_pos hy))
  have hZ : Continuous z := by unfold z; fun_prop
  have hRe (x : ℝ) : (z x).re = y := by simp [z, Complex.mul_re]
  have hY (x : ℝ) : y ≤ ‖z x‖ := by
    have h := Complex.abs_re_le_norm (z x)
    rwa [hRe, abs_of_pos hy] at h
  have hD (x : ℝ) : ‖z x‖ ^ 2 = y ^ 2 + x ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_add, mul_one]
    ring
  have hs (x : ℝ) : (y ^ 2 + x ^ 2)⁻¹ ≤ A * (1 + x ^ 2)⁻¹ := by
    have hMin : 0 < min 1 (y ^ 2) := lt_min zero_lt_one (sq_pos_of_pos hy)
    dsimp only [A]
    rw [← mul_inv]
    apply inv_anti₀ (mul_pos hMin (by positivity))
    rw [mul_add, mul_one]
    exact add_le_add (min_le_right _ _)
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (y ^ 2)) (sq_nonneg x))
  change Integrable (fun x : ℝ => (z x ^ (h + 2))⁻¹)
  refine (integrable_inv_one_add_sq.const_mul ((y⁻¹) ^ h * A)).mono'
    ((hZ.pow (h + 2)).inv₀ (fun x => pow_ne_zero _ (norm_pos_iff.mp (hy.trans_le (hY x))))).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_inv, norm_pow, pow_add, mul_inv, ← inv_pow, hD]
  exact (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hy (hY x)) _)
    (hs x) (inv_nonneg.mpr (by positivity)) (by positivity)).trans_eq (by ring)

  
theorem integrable_peterssonLinePower {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ => (((y : ℂ) + (x : ℂ) * I) ^ k)⁻¹) := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm]
  exact integrable_peterssonLinePower_aux h hy

private theorem integrable_fourier_peterssonGammaDensity {j : ℕ} (hj : 0 < j) {y : ℝ} (hy : 0 < y) :
    Integrable (𝓕 (peterssonGammaDensity j y)) := by
  change Integrable (fun x : ℝ => 𝓕 (peterssonGammaDensity j y) x)
  simp_rw [fourier_peterssonGammaDensity j hy, mul_pow, mul_inv, ← mul_assoc]
  exact (integrable_peterssonLinePower (by omega : 2 ≤ j + 1) hy).const_mul _

private theorem integral_peterssonLinePower_eq_gammaDensity {j : ℕ} (hj : 0 < j) {y : ℝ}
    (n : ℝ) (hy : 0 < y) :
    (∫ x : ℝ, Complex.exp (((2 * Real.pi * x * n : ℝ) : ℂ) * I) *
      (((y : ℂ) + (x : ℂ) * I) ^ (j + 1))⁻¹) =
      (((2 * Real.pi : ℝ) : ℂ) ^ (j + 1) / (j.factorial : ℂ)) * peterssonGammaDensity j y n := by
  let f := peterssonGammaDensity j y
  have hCont : Continuous f := by
    unfold f peterssonGammaDensity
    apply continuous_indicator
    · rw [frontier_Ioi]
      intro t ht
      simp only [mem_singleton_iff] at ht
      subst t
      simp [zero_pow hj.ne']
    · fun_prop
  have hInv := (integrable_peterssonGammaDensity j hy).fourierInv_fourier_eq
    (integrable_fourier_peterssonGammaDensity hj hy) (hCont.continuousAt (x := n))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hInv
  simp only [fourier_peterssonGammaDensity j hy, smul_eq_mul, mul_neg,
    mul_pow, mul_inv] at hInv
  let a : ℂ := (j.factorial : ℂ) * ((((2 * Real.pi : ℝ) : ℂ) ^ (j + 1)))⁻¹
  have ha : a ≠ 0 := by
    have hPi := (mul_pos zero_lt_two Real.pi_pos).ne'
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (inv_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hPi)))
  have hExtract : (∫ x : ℝ, Complex.exp (((2 * Real.pi * x * n : ℝ) : ℂ) * I) *
      (((y : ℂ) + (x : ℂ) * I) ^ (j + 1))⁻¹) =
      a⁻¹ * f n := by
    apply (eq_inv_mul_iff_mul_eq₀ ha).mpr
    rw [← integral_const_mul]
    convert hInv using 1
    apply integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp [a]
    ring
  rw [hExtract]
  dsimp only [a, f]
  rw [mul_inv, inv_inv, div_eq_mul_inv]
  ring

 
 
theorem integral_peterssonLinePower {j : ℕ} (hj : 0 < j) {y n : ℝ} (hy : 0 < y) (hn : 0 < n) :
    (∫ x : ℝ, Complex.exp (((2 * Real.pi * x * n : ℝ) : ℂ) * I) *
      (((y : ℂ) + (x : ℂ) * I) ^ (j + 1))⁻¹) =
      (((2 * Real.pi : ℝ) : ℂ) ^ (j + 1) / (j.factorial : ℂ)) *
        ((n : ℂ) ^ j * Complex.exp (-((2 * Real.pi * y * n : ℝ) : ℂ))) := by
  rw [integral_peterssonLinePower_eq_gammaDensity hj n hy,
    peterssonGammaDensity, indicator_of_mem hn]

  
theorem integral_peterssonLinePower_nonpositive {j : ℕ} (hj : 0 < j) {y n : ℝ}
    (hy : 0 < y) (hn : n ≤ 0) :
    (∫ x : ℝ, Complex.exp (((2 * Real.pi * x * n : ℝ) : ℂ) * I) *
      (((y : ℂ) + (x : ℂ) * I) ^ (j + 1))⁻¹) = 0 := by
  rw [integral_peterssonLinePower_eq_gammaDensity hj n hy, peterssonGammaDensity,
    indicator_of_notMem (show n ∉ Ioi (0 : ℝ) from not_lt_of_ge hn), mul_zero]

set_option maxHeartbeats 900000 in
private theorem integral_peterssonCauchySeries_signed {j : ℕ} (hj : 0 < j) {y n : ℝ}
    (hy : 0 < y) (a : ℂ) :
    let U (x : ℝ) : ℂ := (y : ℂ) + (x : ℂ) * I
    let P : ℂ := ((2 * Real.pi : ℝ) : ℂ)
    let b : ℂ := P * (n : ℂ)
    (∫ x : ℝ, Complex.exp (((2 * Real.pi * x * n : ℝ) : ℂ) * I) *
        (U x ^ (j + 1))⁻¹ * Complex.exp (a * (U x)⁻¹)) =
      if 0 < n then (P * b ^ j * Complex.exp (-((2 * Real.pi * y * n : ℝ) : ℂ))) *
        ∑' l : ℕ, (a * b) ^ l / ((l.factorial : ℂ) * ((j + l).factorial : ℂ)) else 0 := by
  let U (x : ℝ) : ℂ := (y : ℂ) + (x : ℂ) * I
  let P : ℂ := ((2 * Real.pi : ℝ) : ℂ)
  let b : ℂ := P * (n : ℂ)
  let E (x : ℝ) := Complex.exp (((2 * Real.pi * x * n : ℝ) : ℂ) * I)
  let f (x : ℝ) := (U x ^ (j + 1))⁻¹
  let F (l : ℕ) (x : ℝ) := E x * f x * ((a * (U x)⁻¹) ^ l / (l.factorial : ℂ))
  let W := Complex.exp (-((2 * Real.pi * y * n : ℝ) : ℂ))
  change (∫ x, E x * f x * Complex.exp (a * (U x)⁻¹)) =
    if 0 < n then (P * b ^ j * W) * ∑' l : ℕ, (a * b) ^ l / ((l.factorial : ℂ) * ((j + l).factorial : ℂ)) else 0
  have hU : Continuous U := by unfold U; fun_prop
  have hE : Continuous E := by unfold E; fun_prop
  have hEnorm (x : ℝ) : ‖E x‖ = 1 := by simp [E, Complex.norm_exp, Complex.mul_re]
  have hUre (x : ℝ) : (U x).re = y := by simp [U, Complex.mul_re]
  have hUy (x : ℝ) : y ≤ ‖U x‖ := by
    have h := Complex.abs_re_le_norm (U x)
    rwa [hUre, abs_of_pos hy] at h
  have hUne (x : ℝ) : U x ≠ 0 := norm_pos_iff.mp (hy.trans_le (hUy x))
  have hf : Integrable f := integrable_peterssonLinePower (by omega) hy
  have hFbound (l : ℕ) (x : ℝ) :
      ‖F l x‖ ≤ (‖a‖ * y⁻¹) ^ l / (l.factorial : ℝ) * ‖f x‖ := by
    dsimp only [F]
    rw [norm_mul, norm_mul, hEnorm, one_mul, norm_div, norm_pow, norm_mul,
      Complex.norm_natCast, mul_comm ‖f x‖, norm_inv (U x)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (inv_anti₀ hy (hUy x)) (norm_nonneg _)) _) (by positivity))
      (norm_nonneg _)
  have hInt (l : ℕ) : Integrable (F l) := by
    refine (hf.norm.const_mul _).mono' ?_ (Eventually.of_forall (hFbound l))
    exact ((hE.mul ((hU.pow (j + 1)).inv₀ (fun x => pow_ne_zero _ (hUne x)))).mul
      ((continuous_const.mul (hU.inv₀ hUne)).pow l |>.div_const (l.factorial : ℂ))).aestronglyMeasurable
  have hSum : Summable (fun l : ℕ => ∫ x, ‖F l x‖) := by
    apply Summable.of_nonneg_of_le (fun l => integral_nonneg fun x => norm_nonneg (F l x)) _
      ((Real.summable_pow_div_factorial (‖a‖ * y⁻¹)).mul_right (∫ x, ‖f x‖))
    intro l
    rw [← integral_const_mul]
    exact integral_mono (hInt l).norm (hf.norm.const_mul _) (hFbound l)
  have hPoint (x : ℝ) : E x * f x * Complex.exp (a * (U x)⁻¹) = ∑' l : ℕ, F l x := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
  rw [show (fun x => E x * f x * Complex.exp (a * (U x)⁻¹)) = fun x => ∑' l : ℕ, F l x from funext hPoint,
    ← integral_tsum_of_summable_integral_norm hInt hSum]
  have hF (l : ℕ) (x : ℝ) : F l x =
      (a ^ l / (l.factorial : ℂ)) * (E x * (U x ^ (j + l + 1))⁻¹) := by
    dsimp only [F, f]
    rw [show j + l + 1 = j + 1 + l by omega, pow_add, mul_inv, mul_pow, ← inv_pow]
    ring
  by_cases hn : 0 < n
  · rw [ite_eq_left hn, ← tsum_mul_left]
    apply tsum_congr
    intro l
    simp_rw [hF, integral_const_mul]
    have hLine := integral_peterssonLinePower (j := j + l) (by omega) hy hn
    change (∫ x : ℝ, E x * (U x ^ (j + l + 1))⁻¹) =
      P ^ (j + l + 1) / ((j + l).factorial : ℂ) * ((n : ℂ) ^ (j + l) * W) at hLine
    rw [hLine, show j + l + 1 = 1 + j + l by omega]
    simp only [b, pow_add, pow_one, mul_pow]
    ring
  · rw [ite_eq_right hn]
    simp_rw [hF, integral_const_mul]
    have he (l : ℕ) : (∫ x : ℝ, E x * (U x ^ (j + l + 1))⁻¹) = 0 :=
      integral_peterssonLinePower_nonpositive (j := j + l) (by omega) hy (le_of_not_gt hn)
    simp_rw [he, mul_zero, tsum_zero]

 
 
theorem integral_peterssonCauchySeries {j : ℕ} (hj : 0 < j) {y n : ℝ}
    (hy : 0 < y) (hn : 0 < n) (a : ℂ) :
    let U (x : ℝ) := (y : ℂ) + (x : ℂ) * I
    let P : ℂ := ((2 * Real.pi : ℝ) : ℂ)
    let b : ℂ := P * (n : ℂ)
    (∫ x : ℝ, Complex.exp (((2 * Real.pi * x * n : ℝ) : ℂ) * I) *
        (U x ^ (j + 1))⁻¹ * Complex.exp (a * (U x)⁻¹)) =
      (P * b ^ j * Complex.exp (-((2 * Real.pi * y * n : ℝ) : ℂ))) *
        ∑' l : ℕ, (a * b) ^ l / ((l.factorial : ℂ) * ((j + l).factorial : ℂ)) := by
  simpa only [ite_eq_left hn] using integral_peterssonCauchySeries_signed hj (n := n) hy a

def peterssonOrbitalIntegrand (k : ℕ) (q m n y x : ℝ) : ℂ :=
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  (((q : ℂ) * z) ^ k)⁻¹ *
    Complex.exp (-(((2 * Real.pi * m : ℝ) : ℂ) * I) / ((q : ℂ) ^ 2 * z)) *
    Complex.exp (((-2 * Real.pi * x * n : ℝ) : ℂ) * I)

private theorem peterssonOrbitalIntegrand_fold (k : ℕ) {q y : ℝ} (hq : 0 < q) (hy : 0 < y)
    (m n x : ℝ) :
    let U : ℂ := (y : ℂ) + (x : ℂ) * I
    let a : ℂ := -((2 * Real.pi : ℝ) : ℂ) * (m : ℂ) / (q : ℂ) ^ 2
    peterssonOrbitalIntegrand k q m n y (-x) =
      (((q : ℂ) * I) ^ k)⁻¹ * (Complex.exp (((2 * Real.pi * x * n : ℝ) : ℂ) * I) *
        (U ^ k)⁻¹ * Complex.exp (a * U⁻¹)) := by
  let U : ℂ := (y : ℂ) + (x : ℂ) * I
  let a : ℂ := -((2 * Real.pi : ℝ) : ℂ) * (m : ℂ) / (q : ℂ) ^ 2
  change _ = _ * (Complex.exp _ * (U ^ k)⁻¹ * Complex.exp (a * U⁻¹))
  have hU : U ≠ 0 := by
    intro h
    have hRe := congrArg Complex.re h
    simp [U, Complex.mul_re, hy.ne'] at hRe
  have hZ : ((-x : ℝ) : ℂ) + (y : ℂ) * I = I * U := by
    dsimp only [U]
    rw [mul_add, mul_comm I (y : ℂ), mul_left_comm I (x : ℂ), Complex.I_mul_I]
    push_cast
    ring
  unfold peterssonOrbitalIntegrand
  dsimp only
  rw [hZ, ← mul_assoc (q : ℂ) I U, mul_pow, mul_inv]
  have hPhase : -(((2 * Real.pi * m : ℝ) : ℂ) * I) / ((q : ℂ) ^ 2 * (I * U)) = a * U⁻¹ := by
    dsimp only [a]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hq.ne', Complex.I_ne_zero, hU]
  have hE : Complex.exp (((-2 * Real.pi * -x * n : ℝ) : ℂ) * I) =
      Complex.exp (((2 * Real.pi * x * n : ℝ) : ℂ) * I) := by
    congr 2
    push_cast
    ring
  rw [hPhase, hE]
  ring

 

 
theorem integral_peterssonOrbitalIntegrand_nonpositive {j : ℕ} (hj : 0 < j) {q m n y : ℝ}
    (hq : 0 < q) (hn : n ≤ 0) (hy : 0 < y) :
    (∫ x : ℝ, peterssonOrbitalIntegrand (j + 1) q m n y x) = 0 := by
  let a : ℂ := -((2 * Real.pi : ℝ) : ℂ) * (m : ℂ) / (q : ℂ) ^ 2
  have hM : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    ⟨measurable_neg, Measure.map_neg_eq_self _⟩
  have hEmb : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
  have hChange := hM.integral_comp hEmb (peterssonOrbitalIntegrand (j + 1) q m n y)
  have hCauchy := integral_peterssonCauchySeries_signed hj (n := n) hy a
  simp only [ite_eq_right (not_lt_of_ge hn)] at hCauchy
  rw [← hChange]
  simp_rw [peterssonOrbitalIntegrand_fold (j + 1) hq hy m n, integral_const_mul]
  change _ * (∫ x : ℝ, Complex.exp (((2 * Real.pi * x * n : ℝ) : ℂ) * I) *
    (((y : ℂ) + (x : ℂ) * I) ^ (j + 1))⁻¹ * Complex.exp (a * ((y : ℂ) + (x : ℂ) * I)⁻¹)) = 0
  rw [hCauchy, mul_zero]

set_option maxHeartbeats 900000 in
 

 
theorem integral_peterssonOrbitalIntegrand {j : ℕ} (hj : 0 < j) {q m n y : ℝ}
    (hq : 0 < q) (hm : 0 < m) (hn : 0 < n) (hy : 0 < y) :
    let v := 2 * Real.pi * Real.sqrt (m * n) / q
    (∫ x : ℝ, peterssonOrbitalIntegrand (j + 1) q m n y x) =
      ((((2 * Real.pi : ℝ) : ℂ) * (I ^ (j + 1))⁻¹ / (q : ℂ)) *
        ((n / Real.sqrt (m * n) : ℝ) : ℂ) ^ j *
        Complex.exp (-((2 * Real.pi * y * n : ℝ) : ℂ))) *
      besselJ (j : ℂ) (2 * (v : ℂ)) := by
  let P : ℂ := ((2 * Real.pi : ℝ) : ℂ)
  let Q : ℂ := (q : ℂ)
  let A : ℂ := ((Q * I) ^ (j + 1))⁻¹
  let U (x : ℝ) : ℂ := (y : ℂ) + (x : ℂ) * I
  let E (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x * n : ℝ) : ℂ) * I)
  let W : ℂ := Complex.exp (-((2 * Real.pi * y * n : ℝ) : ℂ))
  let a : ℂ := -(P * (m : ℂ)) / Q ^ 2
  let b : ℂ := P * (n : ℂ)
  let v : ℝ := 2 * Real.pi * Real.sqrt (m * n) / q
  have hQ : Q ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hV : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold v; positivity)
  have hP : P ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos zero_lt_two Real.pi_pos).ne'
  have hFold (x : ℝ) : peterssonOrbitalIntegrand (j + 1) q m n y (-x) =
      A * (E x * (U x ^ (j + 1))⁻¹ * Complex.exp (a * (U x)⁻¹)) := by
    simpa only [A, E, U, a, Q, P, neg_mul] using peterssonOrbitalIntegrand_fold (j + 1) hq hy m n x
  have hM : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    ⟨measurable_neg, Measure.map_neg_eq_self _⟩
  have hEmb : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
  have hChange := hM.integral_comp hEmb (peterssonOrbitalIntegrand (j + 1) q m n y)
  have hCauchy := integral_peterssonCauchySeries hj hy hn a
  change (∫ x : ℝ, E x * (U x ^ (j + 1))⁻¹ * Complex.exp (a * (U x)⁻¹)) =
    P * b ^ j * W * ∑' l : ℕ, (a * b) ^ l / ((l.factorial : ℂ) * ((j + l).factorial : ℂ)) at hCauchy
  have hAB : a * b = -(v : ℂ) ^ 2 := by
    have hv : v ^ 2 = (2 * Real.pi) ^ 2 * (m * n) / q ^ 2 := by
      dsimp only [v]
      rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hm hn).le]
    have h := congrArg Complex.ofReal hv
    push_cast at h
    rw [h]
    dsimp only [a, b, P, Q]
    push_cast
    ring
  have hBessel :
      (∑' l : ℕ, (a * b) ^ l / ((l.factorial : ℂ) * ((j + l).factorial : ℂ))) =
        (((v : ℂ) ^ j))⁻¹ * besselJ (j : ℂ) (2 * (v : ℂ)) := by
    rw [hAB]
    exact (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hV)).mpr
      (besselJ_nat_twice_eq_peterssonSeries j (v : ℂ)).symm
  have hRatio : ((n / Real.sqrt (m * n) : ℝ) : ℂ) = b / (Q * (v : ℂ)) := by
    have hS : Real.sqrt (m * n) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hm hn)).ne'
    dsimp only [b, Q, v, P]
    push_cast
    field_simp [hQ, hP, Complex.ofReal_ne_zero.mpr hS]
    exact (mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hq.ne')).symm
  change _ = ((P * (I ^ (j + 1))⁻¹ / Q) * ((n / Real.sqrt (m * n) : ℝ) : ℂ) ^ j * W) *
    besselJ (j : ℂ) (2 * (v : ℂ))
  rw [← hChange]
  simp_rw [hFold, integral_const_mul, hCauchy, hBessel, hRatio]
  dsimp only [A]
  rw [div_pow, mul_pow, mul_pow, pow_succ Q j, mul_inv, mul_inv]
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10OrthoPeriod

-/
section
open Complex MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section
private theorem shifted_tiles_disjoint (a : ℝ) :
    Pairwise (fun m n : ℤ => Disjoint (Ico (a + (m : ℝ)) (a + m + 1)) (Ico (a + (n : ℝ)) (a + n + 1))) := by
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with hm | hn
  · have h : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show m + 1 ≤ n by omega)
    exact disjoint_left.mpr (fun x hx hy => (not_lt_of_ge ((show a + m + 1 ≤ a + n by linarith).trans hy.1)) hx.2)
  · have h : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show n + 1 ≤ m by omega)
    exact disjoint_left.mpr (fun x hx hy => (not_lt_of_ge ((show a + n + 1 ≤ a + m by linarith).trans hx.1)) hy.2)

private theorem shifted_tiles_cover (a : ℝ) : (⋃ n : ℤ, Ico (a + (n : ℝ)) (a + n + 1)) = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.mpr ⟨⌊x - a⌋, ?_⟩
  exact ⟨by linarith [Int.floor_le (x - a)], by linarith [Int.lt_floor_add_one (x - a)]⟩

  
theorem periodized_shift_integrable_integral_norm (f : ℝ → ℂ) (hf : Integrable f) (a : ℝ) :
    IntegrableOn (fun x => ∑' n : ℤ, f (x + (a + (n : ℝ)))) (Ico (0 : ℝ) 1) volume ∧
      (∫ x in Ico (0 : ℝ) 1, ∑' n : ℤ, f (x + (a + (n : ℝ)))) = (∫ x, f x) ∧
      (∫ x in Ico (0 : ℝ) 1, ‖∑' n : ℤ, f (x + (a + (n : ℝ)))‖) ≤ ∫ x, ‖f x‖ := by
  let tile (n : ℤ) := Ico (a + (n : ℝ)) (a + n + 1)
  let D := Ico (0 : ℝ) 1
  have hμ : (volume : Measure ℝ) = Measure.sum (fun n => volume.restrict (tile n)) := by
    rw [← Measure.restrict_iUnion (shifted_tiles_disjoint a) (fun _ => measurableSet_Ico)]
    rw [shifted_tiles_cover a, Measure.restrict_univ]
  have hmap (n : ℤ) : MeasurePreserving (fun x : ℝ => x + (a + n)) (volume.restrict D)
      (volume.restrict (tile n)) := by
    have hMP := measurePreserving_add_right (volume : Measure ℝ) (a + (n : ℝ))
    have hemb : MeasurableEmbedding (fun x : ℝ => x + (a + n)) :=
      (MeasurableEquiv.addRight (a + (n : ℝ))).measurableEmbedding
    have h := hMP.restrict_image_emb hemb D
    have himage : ((fun x : ℝ => x + (a + n)) '' D) = tile n := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · intro hx
        refine ⟨x - (a + n), ⟨by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩
    rwa [himage] at h
  have hMeas (n : ℤ) : AEStronglyMeasurable (fun x => f (x + (a + (n : ℝ)))) (volume.restrict D) :=
    hf.aestronglyMeasurable.restrict.comp_measurePreserving (hmap n)
  have hLin (n : ℤ) : (∫⁻ x in D, ‖f (x + (a + (n : ℝ)))‖ₑ) = ∫⁻ x in tile n, ‖f x‖ₑ := by
    rw [← (hmap n).map_eq, lintegral_map' _ (hmap n).measurable.aemeasurable]
    rw [(hmap n).map_eq]
    exact hf.aestronglyMeasurable.restrict.eNorm
  have hSum : (∑' n : ℤ, ∫⁻ x in D, ‖f (x + (a + (n : ℝ)))‖ₑ) < ∞ := by
    simp_rw [hLin]
    rw [← lintegral_sum_measure, ← hμ]
    exact hf.hasFiniteIntegral
  have hInt := integrable_tsum_of_finite_sum_eNorm hMeas hSum
  refine ⟨hInt, ?_, ?_⟩
  swap
  · apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => norm_nonneg (f x))).mp
    rw [ofReal_integral_norm_eq_lintegral_eNorm hInt, ofReal_integral_norm_eq_lintegral_eNorm hf]
    calc
      _ ≤ ∫⁻ x in D, ∑' n : ℤ, ‖f (x + (a + (n : ℝ)))‖ₑ :=
        lintegral_mono (fun x => eNorm_tsum_le_tsum_eNorm)
      _ = _ := by
        rw [lintegral_tsum (fun n => (hMeas n).eNorm)]
        simp_rw [hLin]
        rw [← lintegral_sum_measure, ← hμ]
  change (∫ x in D, ∑' n : ℤ, f (x + (a + (n : ℝ)))) = _
  rw [integral_tsum hMeas hSum.ne]
  calc
    _ = ∑' n : ℤ, ∫ x in tile n, f x := by
      apply tsum_congr
      intro n
      have hEmb : MeasurableEmbedding (fun x : ℝ => x + (a + (n : ℝ))) :=
        (MeasurableEquiv.addRight (a + (n : ℝ))).measurableEmbedding
      rw [← (hmap n).map_eq, hEmb.integral_map]
    _ = _ := by
      conv_rhs => rw [hμ]
      exact (integral_sum_measure (hμ ▸ hf)).symm

 
 
theorem periodized_shift_integrable_integral (f : ℝ → ℂ) (hf : Integrable f) (a : ℝ) :
    IntegrableOn (fun x => ∑' n : ℤ, f (x + (a + (n : ℝ)))) (Ico (0 : ℝ) 1) volume ∧
      (∫ x in Ico (0 : ℝ) 1, ∑' n : ℤ, f (x + (a + (n : ℝ)))) = ∫ x, f x :=
  let h := periodized_shift_integrable_integral_norm f hf a
  ⟨h.1, h.2.1⟩

theorem integrable_periodized_shift (f : ℝ → ℂ) (hf : Integrable f) (a : ℝ) :
    IntegrableOn (fun x => ∑' n : ℤ, f (x + (a + (n : ℝ)))) (Ico (0 : ℝ) 1) volume :=
  (periodized_shift_integrable_integral f hf a).1

theorem integral_periodized_shift (f : ℝ → ℂ) (hf : Integrable f) (a : ℝ) :
    (∫ x in Ico (0 : ℝ) 1, ∑' n : ℤ, f (x + (a + (n : ℝ)))) = ∫ x, f x :=
  (periodized_shift_integrable_integral f hf a).2
theorem cuspPhase_add (m : ℤ) (x y : ℝ) : cuspPhase m (x + y) = cuspPhase m x * cuspPhase m y := by
  rw [cuspPhase, cuspPhase, cuspPhase, ← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

theorem cuspPhase_neg (m : ℤ) (x : ℝ) : cuspPhase (-m) x = (cuspPhase m x)⁻¹ := by
  rw [cuspPhase, cuspPhase, ← Complex.exp_neg, Int.cast_neg]
  congr 1
  ring

theorem cuspPhase_int (m k : ℤ) : cuspPhase m k = 1 := by
  unfold cuspPhase
  rw [show 2 * (↑Real.pi : ℂ) * I * (m : ℂ) * (↑(k : ℝ) : ℂ) = (↑(m * k) : ℂ) * 2 * ↑Real.pi * I by
    push_cast; ring]
  simpa only [← mul_assoc] using Complex.exp_int_mul_two_pi_mul_I (m * k)

theorem cuspPhase_norm (m : ℤ) (x : ℝ) : ‖cuspPhase m x‖ = 1 := by
  rw [cuspPhase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

 
 
theorem integral_periodized_shift_mul_cuspPhase (f : ℝ → ℂ) (hf : Integrable f) (a : ℝ) (n : ℤ) :
    (∫ x in Ico (0 : ℝ) 1, (∑' k : ℤ, f (x + (a + (k : ℝ)))) * cuspPhase (-n) x) =
      cuspPhase n a * ∫ x : ℝ, f x * cuspPhase (-n) x := by
  let F (x : ℝ) := f x * cuspPhase (-n) x
  have hphase : Continuous (cuspPhase (-n)) := by unfold cuspPhase; fun_prop
  have hF : Integrable F := by
    simpa only [F, mul_comm] using hf.bdd_mul (c := 1) hphase.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (cuspPhase_norm (-n) x).le)
  calc
    _ = ∫ x in Ico (0 : ℝ) 1, cuspPhase n a * ∑' k : ℤ, F (x + (a + (k : ℝ))) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← tsum_mul_right, ← tsum_mul_left]
      apply tsum_congr
      intro k
      have hc : cuspPhase n a ≠ 0 := Complex.exp_ne_zero _
      dsimp only [F]
      rw [cuspPhase_add, cuspPhase_add (-n) a, cuspPhase_int, mul_one, cuspPhase_neg n a]
      rw [show cuspPhase n a * (f (x + (a + (k : ℝ))) * (cuspPhase (-n) x * (cuspPhase n a)⁻¹)) =
        (cuspPhase n a * (cuspPhase n a)⁻¹) * (f (x + (a + (k : ℝ))) * cuspPhase (-n) x) by ring]
      rw [mul_inv_cancel₀ hc, one_mul]
    _ = _ := by rw [integral_const_mul, integral_periodized_shift F hF a]

private theorem crossCuspModulus_mul_pos {r s : ℕ} (hs : 0 < s) (c : CrossCuspModulus r) :
    0 < s * c.val := Nat.mul_pos hs c.property.1

theorem crossCusp_width_inverse {r s : ℕ} {b d : ℤ} (hBez : (r : ℤ) * d - (s : ℤ) * b = 1) :
    (-b) * (s : ℤ) ≡ 1 [ZMOD ↑r] := by
  apply Int.modEq_iff_dvd.mpr
  exact ⟨d, by linear_combination -hBez⟩

def crossCuspCanonicalCell {r s : ℕ} (hs : 0 < s) (hrs : r.Coprime s)
    {b d : ℤ} (hBez : (r : ℤ) * d - (s : ℤ) * b = 1) (c : CrossCuspModulus r)
    (u : (ZMod (s * c.val))ˣ) : CrossCuspCell r s c.val := by
  letI : NeZero (s * c.val) := ⟨(crossCuspModulus_mul_pos hs c).ne'⟩
  exact Classical.choose (exists_crossCuspCell_of_unit (hrs.mul_right c.property.2)
    (crossCusp_width_inverse hBez) u)

theorem crossCuspCanonicalCell_label {r s : ℕ} (hs : 0 < s) (hrs : r.Coprime s)
    {b d : ℤ} (hBez : (r : ℤ) * d - (s : ℤ) * b = 1) (c : CrossCuspModulus r)
    (u : (ZMod (s * c.val))ˣ) :
    (r : ZMod (s * c.val)) * ((crossCuspCanonicalCell hs hrs hBez c u).top : ZMod (s * c.val)) = ↑u := by
  haveI : NeZero (s * c.val) := ⟨(crossCuspModulus_mul_pos hs c).ne'⟩
  exact Classical.choose_spec (exists_crossCuspCell_of_unit (hrs.mul_right c.property.2)
    (crossCusp_width_inverse hBez) u)
private theorem integrable_crossCuspPeriodicFiber_term {r s c : ℕ} [NeZero (s * c)]
    (cell : (ZMod (s * c))ˣ → CrossCuspCell r s c) (b m n : ℤ) (u : (ZMod (s * c))ˣ)
    {F : ℝ → ℂ} (hF : Integrable F) :
    let shift := ((b : ℝ) + ((cell u).bottom : ℝ) / (s * c : ℕ)) / r
    IntegrableOn (fun x => cuspPhase m (((cell u).top : ℝ) / (s * c : ℕ)) *
      ((∑' k : ℤ, F (x + (shift + (k : ℝ)))) * cuspPhase (-n) x)) (Ico (0 : ℝ) 1) volume := by
  let shift := ((b : ℝ) + ((cell u).bottom : ℝ) / (s * c : ℕ)) / r
  have hPhase : Continuous (cuspPhase (-n)) := by unfold cuspPhase; fun_prop
  have h := (integrable_periodized_shift F hF shift).bdd_mul (c := 1) hPhase.aestronglyMeasurable
    (Eventually.of_forall fun x => (cuspPhase_norm (-n) x).le)
  simpa only [IntegrableOn, mul_comm (cuspPhase (-n) _)] using
    h.const_mul (cuspPhase m (((cell u).top : ℝ) / (s * c : ℕ)))

private theorem crossCusp_modulus_phase {r s c : ℕ} [NeZero (s * c)] (hr : 0 < r)
    (P : CrossCuspCell r s c) (m n b : ℤ) :
    cuspPhase m ((P.top : ℝ) / (s * c : ℕ)) *
      cuspPhase n (((b : ℝ) + (P.bottom : ℝ) / (s * c : ℕ)) / r) =
      crossCuspExp ((n : ℝ) * b / r) * P.geometricPhase m n := by
  have hR : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hD : (s : ℂ) * (c : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (s * c)
  unfold cuspPhase CrossCuspCell.geometricPhase crossCuspExp
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

 
 
theorem integral_crossCuspKernelFiber {r s c : ℕ} [NeZero (s * c)] (hr : 0 < r)
    (hR : r.Coprime (s * c)) {b d : ℤ} (hBez : (r : ℤ) * d - (s : ℤ) * b = 1)
    (cell : (ZMod (s * c))ˣ → CrossCuspCell r s c)
    (hcell : ∀ u, (r : ZMod (s * c)) * ((cell u).top : ZMod (s * c)) = (u : ZMod (s * c)))
    (m n : ℤ) {F : ℝ → ℂ} (hF : Integrable F) :
    let fiber (x : ℝ) := ∑ u, cuspPhase m (((cell u).top : ℝ) / (s * c : ℕ)) *
      ∑' k : ℤ, F (x + ((((b : ℝ) + ((cell u).bottom : ℝ) / (s * c : ℕ)) / r) + (k : ℝ)))
    (∫ x in Ico (0 : ℝ) 1, fiber x * cuspPhase (-n) x) =
      kloostermanSum (s * c) ((↑(ZMod.unitOfCoprime r hR)⁻¹ : ZMod (s * c)) * m) n *
        (∫ x : ℝ, F x * cuspPhase (-n) x) := by
  let fiber (x : ℝ) := ∑ u, cuspPhase m (((cell u).top : ℝ) / (s * c : ℕ)) *
    ∑' k : ℤ, F (x + ((((b : ℝ) + ((cell u).bottom : ℝ) / (s * c : ℕ)) / r) + (k : ℝ)))
  let J := ∫ x : ℝ, F x * cuspPhase (-n) x
  let shift (u : (ZMod (s * c))ˣ) := ((b : ℝ) + ((cell u).bottom : ℝ) / (s * c : ℕ)) / r
  have hLeft : (∫ x in Ico (0 : ℝ) 1, fiber x * cuspPhase (-n) x) =
      (∑ u, (cell u).geometricPhase m n) * (crossCuspExp ((n : ℝ) * b / r) * J) := by
    conv_lhs => simp only [fiber, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun u _ => integrable_crossCuspPeriodicFiber_term cell b m n u hF, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    change (∫ x in Ico (0 : ℝ) 1, cuspPhase m (((cell u).top : ℝ) / (s * c : ℕ)) *
      ((∑' k : ℤ, F (x + (shift u + (k : ℝ)))) * cuspPhase (-n) x)) = _
    rw [integral_const_mul, integral_periodized_shift_mul_cuspPhase F hF (shift u) n,
      ← mul_assoc, crossCusp_modulus_phase hr]
    ring
  have hp : (-b) * (s : ℤ) ≡ 1 [ZMOD ↑r] := Int.modEq_iff_dvd.mpr ⟨d, by linear_combination -hBez⟩
  have hCancel : crossCuspExp ((n : ℝ) * b / r) * crossCuspExp ((n : ℝ) * ((-b : ℤ) : ℝ) / r) = 1 := by
    unfold crossCuspExp
    rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    rw [show (n : ℝ) * b / r + (n : ℝ) * ((-b : ℤ) : ℝ) / r = 0 by push_cast; ring]
    simp
  let S := kloostermanSum (s * c) ((↑(ZMod.unitOfCoprime r hR)⁻¹ : ZMod (s * c)) * m) n
  change (∫ x in Ico (0 : ℝ) 1, fiber x * cuspPhase (-n) x) = S * J
  rw [hLeft, sum_crossCuspCell_phase hr hR hp m n cell hcell]
  change (crossCuspExp ((n : ℝ) * ((-b : ℤ) : ℝ) / r) * S) * (crossCuspExp ((n : ℝ) * b / r) * J) = _
  calc
    _ = (crossCuspExp ((n : ℝ) * b / r) * crossCuspExp ((n : ℝ) * ((-b : ℤ) : ℝ) / r)) * (S * J) := by ring
    _ = S * J := by rw [hCancel, one_mul]

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R10OrthoFiber

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson

open Complex Filter MeasureTheory Set
open scoped BigOperators MatrixGroups Topology

noncomputable section

  
def peterssonLineKernel (k : ℕ) (q m y x : ℝ) : ℂ :=
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  (((q : ℂ) * z) ^ k)⁻¹ *
    Complex.exp (-(((2 * Real.pi * m : ℝ) : ℂ) * I) / ((q : ℂ) ^ 2 * z))

private theorem peterssonLineArgument_ne_zero {y : ℝ} (hy : 0 < y) (x : ℝ) :
    (x : ℂ) + (y : ℂ) * I ≠ 0 := by
  intro h
  have h' := congrArg Complex.im h
  simp [Complex.mul_im, hy.ne'] at h'

private theorem norm_peterssonLineArgument_swap (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * I‖ = ‖(y : ℂ) + (x : ℂ) * I‖ := by
  have h : ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2 = ‖(y : ℂ) + (x : ℂ) * I‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, add_zero, zero_add, mul_one]
    ring
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h

  
theorem norm_peterssonLineKernel_le (k : ℕ) {q m y : ℝ} (hq : 0 < q) (hm : 0 ≤ m)
    (hy : 0 < y) (x : ℝ) :
    ‖peterssonLineKernel k q m y x‖ ≤
      (q ^ k)⁻¹ * ‖(((y : ℂ) + (x : ℂ) * I) ^ k)⁻¹‖ := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  let T : ℂ := -(((2 * Real.pi * m : ℝ) : ℂ) * I)
  let D : ℂ := (q : ℂ) ^ 2 * z
  have hTre : T.re = 0 := by simp [T, Complex.mul_re]
  have hTim : T.im = -(2 * Real.pi * m) := by simp [T, Complex.mul_im]
  have hDim : D.im = q ^ 2 * y := by
    dsimp only [D, z]
    rw [← Complex.ofReal_pow]
    simp only [Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, add_zero, zero_add, sub_zero, mul_one]
  have hE : ‖Complex.exp (T / D)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.div_re, hTre, hTim, hDim, zero_mul, zero_div, zero_add, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)) (Complex.normSq_nonneg _)
  change ‖(((q : ℂ) * z) ^ k)⁻¹ * Complex.exp (T / D)‖ ≤ _
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) hE).trans_eq ?_
  simp only [norm_inv, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le,
    z, norm_peterssonLineArgument_swap x y, mul_pow, mul_inv]

theorem continuous_peterssonLineKernel (k : ℕ) {q m y : ℝ} (hq : 0 < q) (hy : 0 < y) :
    Continuous (peterssonLineKernel k q m y) := by
  have hQ : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  let z (x : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I
  have hZ : Continuous z := by unfold z; fun_prop
  exact (((continuous_const.mul hZ).pow k).inv₀
    (fun x => pow_ne_zero _ (mul_ne_zero hQ (peterssonLineArgument_ne_zero hy x)))).mul
    ((continuous_const.div (continuous_const.mul hZ)
      (fun x => mul_ne_zero (pow_ne_zero _ hQ) (peterssonLineArgument_ne_zero hy x))).cexp)

theorem integrable_peterssonLineKernel {k : ℕ} (hk : 2 ≤ k) {q m y : ℝ} (hq : 0 < q)
    (hm : 0 ≤ m) (hy : 0 < y) : Integrable (peterssonLineKernel k q m y) :=
  ((integrable_peterssonLinePower hk hy).norm.const_mul ((q ^ k)⁻¹)).mono'
    (continuous_peterssonLineKernel k hq hy).aestronglyMeasurable
    (Eventually.of_forall (norm_peterssonLineKernel_le k hq hm hy))

theorem integral_norm_peterssonLineKernel_le {k : ℕ} (hk : 2 ≤ k) {q m y : ℝ} (hq : 0 < q)
    (hm : 0 ≤ m) (hy : 0 < y) :
    (∫ x : ℝ, ‖peterssonLineKernel k q m y x‖) ≤
      (q ^ k)⁻¹ * ∫ x : ℝ, ‖(((y : ℂ) + (x : ℂ) * I) ^ k)⁻¹‖ := by
  rw [← integral_const_mul]
  exact integral_mono (integrable_peterssonLineKernel hk hq hm hy).norm
    ((integrable_peterssonLinePower hk hy).norm.const_mul _)
    (norm_peterssonLineKernel_le k hq hm hy)

private theorem peterssonLineKernel_mul_cuspPhase (k : ℕ) (q y x : ℝ) (m n : ℤ) :
    peterssonLineKernel k q m y x * cuspPhase (-n) x =
      peterssonOrbitalIntegrand k q m n y x := by
  unfold peterssonOrbitalIntegrand peterssonLineKernel cuspPhase
  dsimp only
  congr 2
  push_cast
  ring

  
def peterssonCrossCuspFiber {r s c : ℕ} [NeZero (s * c)] (cell : (ZMod (s * c))ˣ → CrossCuspCell r s c)
    (b m : ℤ) (k : ℕ) (y x : ℝ) : ℂ :=
  ∑ u, cuspPhase m (((cell u).top : ℝ) / (s * c : ℕ)) *
    ∑' l : ℤ, peterssonLineKernel k (Real.sqrt r * (s * c : ℕ)) m y
      (x + ((((b : ℝ) + ((cell u).bottom : ℝ) / (s * c : ℕ)) / r) + (l : ℝ)))

 
 
theorem integral_peterssonCrossCuspFiber {r s c : ℕ} [NeZero (s * c)] (hr : 0 < r)
    (hR : r.Coprime (s * c)) {b d : ℤ} (hBez : (r : ℤ) * d - (s : ℤ) * b = 1)
    (cell : (ZMod (s * c))ˣ → CrossCuspCell r s c)
    (hcell : ∀ u, (r : ZMod (s * c)) * ((cell u).top : ZMod (s * c)) = (u : ZMod (s * c)))
    {m n : ℤ} (hm : 0 < m) (hn : 0 < n) {j : ℕ} (hj : 0 < j) {y : ℝ} (hy : 0 < y) :
    let q := Real.sqrt r * (s * c : ℕ)
    let v := 2 * Real.pi * Real.sqrt ((m : ℝ) * n) / q
    (∫ x in Ico (0 : ℝ) 1, peterssonCrossCuspFiber cell b m (j + 1) y x * cuspPhase (-n) x) =
      kloostermanSum (s * c) ((↑(ZMod.unitOfCoprime r hR)⁻¹ : ZMod (s * c)) * m) n *
        (((((2 * Real.pi : ℝ) : ℂ) * (I ^ (j + 1))⁻¹ / (q : ℂ)) *
          (((n : ℝ) / Real.sqrt ((m : ℝ) * n) : ℝ) : ℂ) ^ j *
          Complex.exp (-((2 * Real.pi * y * (n : ℝ) : ℝ) : ℂ))) *
        besselJ (j : ℂ) (2 * (v : ℂ))) := by
  let q := Real.sqrt r * (s * c : ℕ)
  have hq : 0 < q := mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hr))
    (by exact_mod_cast (NeZero.pos (s * c)))
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hF : Integrable (peterssonLineKernel (j + 1) q m y) :=
    integrable_peterssonLineKernel (by omega) hq hm'.le hy
  have h := integral_crossCuspKernelFiber hr hR hBez cell hcell m n hF
  change (∫ x in Ico (0 : ℝ) 1, peterssonCrossCuspFiber cell b m (j + 1) y x * cuspPhase (-n) x) =
    kloostermanSum (s * c) ((↑(ZMod.unitOfCoprime r hR)⁻¹ : ZMod (s * c)) * m) n *
      (∫ x : ℝ, peterssonLineKernel (j + 1) q m y x * cuspPhase (-n) x) at h
  simp_rw [peterssonLineKernel_mul_cuspPhase] at h
  exact h.trans (congrArg (_ * ·) (integral_peterssonOrbitalIntegrand hj hq hm' hn' hy))

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
  

namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson

open Complex Filter MeasureTheory Set
open scoped BigOperators

noncomputable section

 
 
theorem peterssonCrossCuspFiber_integrable_norm_le {r s c : ℕ} [NeZero (s * c)] (hr : 0 < r)
    (cell : (ZMod (s * c))ˣ → CrossCuspCell r s c) (b : ℤ) {m : ℤ} (hm : 0 ≤ m)
    {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : 0 < y) :
    let q := Real.sqrt r * (s * c : ℕ)
    IntegrableOn (peterssonCrossCuspFiber cell b m k y) (Ico (0 : ℝ) 1) volume ∧
      (∫ x in Ico (0 : ℝ) 1, ‖peterssonCrossCuspFiber cell b m k y x‖) ≤
        ((s * c : ℕ) : ℝ) * (q ^ k)⁻¹ *
          ∫ x : ℝ, ‖(((y : ℂ) + (x : ℂ) * I) ^ k)⁻¹‖ := by
  let q := Real.sqrt r * (s * c : ℕ)
  let F := peterssonLineKernel k q m y
  let shift (u : (ZMod (s * c))ˣ) := ((b : ℝ) + ((cell u).bottom : ℝ) / (s * c : ℕ)) / r
  let T (u : (ZMod (s * c))ˣ) (x : ℝ) := cuspPhase m (((cell u).top : ℝ) / (s * c : ℕ)) *
    ∑' l : ℤ, F (x + (shift u + (l : ℝ)))
  have hq : 0 < q := mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hr))
    (by exact_mod_cast (NeZero.pos (s * c)))
  have hm' : 0 ≤ (m : ℝ) := by exact_mod_cast hm
  have hF : Integrable F := integrable_peterssonLineKernel hk hq hm' hy
  have hI (u : (ZMod (s * c))ˣ) : IntegrableOn (T u) (Ico (0 : ℝ) 1) volume :=
    (integrable_periodized_shift F hF (shift u)).const_mul _
  have hNorm (u : (ZMod (s * c))ˣ) :
      (∫ x in Ico (0 : ℝ) 1, ‖T u x‖) ≤ ∫ x : ℝ, ‖F x‖ := by
    simpa only [T, norm_mul, cuspPhase_norm, one_mul] using
      (periodized_shift_integrable_integral_norm F hF (shift u)).2.2
  have hFiber : IntegrableOn (peterssonCrossCuspFiber cell b m k y) (Ico (0 : ℝ) 1) volume :=
    integrable_finsetSum Finset.univ (fun u _ => hI u)
  refine ⟨hFiber, ?_⟩
  have hFin : IntegrableOn (fun x : ℝ => ∑ u, ‖T u x‖) (Ico (0 : ℝ) 1) volume :=
    integrable_finsetSum Finset.univ (fun u _ => (hI u).norm)
  calc
    _ ≤ ∫ x in Ico (0 : ℝ) 1, ∑ u, ‖T u x‖ :=
      integral_mono hFiber.norm hFin (fun x => norm_sum_le _ _)
    _ = ∑ u, ∫ x in Ico (0 : ℝ) 1, ‖T u x‖ := integral_finsetSum _ (fun u _ => (hI u).norm)
    _ ≤ ∑ _u : (ZMod (s * c))ˣ, ∫ x : ℝ, ‖F x‖ := Finset.sum_le_sum (fun u _ => hNorm u)
    _ = ((s * c).totient : ℝ) * ∫ x : ℝ, ‖F x‖ := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
    _ ≤ ((s * c : ℕ) : ℝ) * ∫ x : ℝ, ‖F x‖ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le (s * c))
        (integral_nonneg fun x => norm_nonneg (F x))
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (integral_norm_peterssonLineKernel_le hk hq hm' hy) (by positivity)

  
def peterssonAllCrossCuspFibers {r s : ℕ} (hs : 0 < s) (hrs : r.Coprime s)
    {b d : ℤ} (hBez : (r : ℤ) * d - (s : ℤ) * b = 1) (m : ℤ) (k : ℕ) (y x : ℝ) : ℂ :=
  ∑' c : CrossCuspModulus r,
    letI : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
    peterssonCrossCuspFiber (crossCuspCanonicalCell hs hrs hBez c) b m k y x

private theorem petersson_modulus_mass_le {r s c k : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hk : 3 ≤ k) :
    ((s * c : ℕ) : ℝ) * ((Real.sqrt r * (s * c : ℕ)) ^ k)⁻¹ ≤ ((c : ℝ) ^ 2)⁻¹ := by
  let q := Real.sqrt r * (s * c : ℕ)
  have hRoot : 1 ≤ Real.sqrt (r : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ r by exact_mod_cast hr)
  have hscq : ((s * c : ℕ) : ℝ) ≤ q := by
    simpa only [q, one_mul] using mul_le_mul_of_nonneg_right hRoot (show 0 ≤ ((s * c : ℕ) : ℝ) by positivity)
  have hcs : (c : ℝ) ≤ ((s * c : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ s by exact_mod_cast hs)
      (show 0 ≤ (c : ℝ) by positivity)
  have hq : 0 < q := (show 0 < (c : ℝ) by exact_mod_cast hc).trans_le (hcs.trans hscq)
  have hq₁ : 1 ≤ q := (show (1 : ℝ) ≤ c by exact_mod_cast hc).trans (hcs.trans hscq)
  change ((s * c : ℕ) : ℝ) * (q ^ k)⁻¹ ≤ _
  calc
    _ ≤ q * (q ^ k)⁻¹ := mul_le_mul_of_nonneg_right hscq (by positivity)
    _ ≤ q * (q ^ 3)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hq₁ hk)) hq.le
    _ = (q ^ 2)⁻¹ := by field_simp [hq.ne']
    _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (hcs.trans hscq) 2)

set_option maxHeartbeats 1000000 in
 

 
theorem integral_peterssonAllCrossCuspFibers {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s)
    {b d : ℤ} (hBez : (r : ℤ) * d - (s : ℤ) * b = 1)
    {m n : ℤ} (hm : 0 < m) (hn : 0 < n) {j : ℕ} (hj : 2 ≤ j) {y : ℝ} (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, peterssonAllCrossCuspFibers hs hrs hBez m (j + 1) y x * cuspPhase (-n) x) =
      ∑' c : CrossCuspModulus r,
        letI : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
        let q := Real.sqrt r * (s * c.val : ℕ)
        let v := 2 * Real.pi * Real.sqrt ((m : ℝ) * n) / q
        kloostermanSum (s * c.val)
          ((↑(ZMod.unitOfCoprime r (hrs.mul_right c.property.2))⁻¹ : ZMod (s * c.val)) * m) n *
          (((((2 * Real.pi : ℝ) : ℂ) * (I ^ (j + 1))⁻¹ / (q : ℂ)) *
            (((n : ℝ) / Real.sqrt ((m : ℝ) * n) : ℝ) : ℂ) ^ j *
            Complex.exp (-((2 * Real.pi * y * (n : ℝ) : ℝ) : ℂ))) *
          besselJ (j : ℂ) (2 * (v : ℂ))) := by
  let U (c : CrossCuspModulus r) : ℝ → ℂ :=
    letI : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
    peterssonCrossCuspFiber (crossCuspCanonicalCell hs hrs hBez c) b m (j + 1) y
  let F (c : CrossCuspModulus r) (x : ℝ) := U c x * cuspPhase (-n) x
  let B := ∫ x : ℝ, ‖(((y : ℂ) + (x : ℂ) * I) ^ (j + 1))⁻¹‖
  let D := Ico (0 : ℝ) 1
  have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  have hBounds (c : CrossCuspModulus r) : IntegrableOn (U c) D volume ∧
      (∫ x in D, ‖U c x‖) ≤ ((c.val : ℝ) ^ 2)⁻¹ * B := by
    let : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
    obtain ⟨hI, hJ⟩ := peterssonCrossCuspFiber_integrable_norm_le hr
      (crossCuspCanonicalCell hs hrs hBez c) b hm.le (by omega : 2 ≤ j + 1) hy
    exact ⟨hI, hJ.trans (mul_le_mul_of_nonneg_right
      (petersson_modulus_mass_le hr hs c.property.1 (by omega : 3 ≤ j + 1)) hB)⟩
  have hPhase : Continuous (cuspPhase (-n)) := by unfold cuspPhase; fun_prop
  have hInt (c : CrossCuspModulus r) : IntegrableOn (F c) D volume := by
    simpa only [IntegrableOn, F, mul_comm (cuspPhase (-n) _)] using (hBounds c).1.bdd_mul
      (c := 1) hPhase.aestronglyMeasurable (Eventually.of_forall fun x => (cuspPhase_norm (-n) x).le)
  have hSum : Summable (fun c : CrossCuspModulus r => ∫ x in D, ‖F c x‖) := by
    refine Summable.of_nonneg_of_le (fun c => integral_nonneg fun x => norm_nonneg (F c x)) (fun c => ?_)
      (((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Subtype.val_injective).mul_right B)
    simpa only [F, norm_mul, cuspPhase_norm, mul_one, Function.comp_apply] using (hBounds c).2
  change (∫ x in D, (∑' c : CrossCuspModulus r, U c x) * cuspPhase (-n) x) = _
  simp_rw [← tsum_mul_right]
  rw [← integral_tsum_of_summable_integral_norm hInt hSum]
  apply tsum_congr
  intro c
  let : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
  exact integral_peterssonCrossCuspFiber hr (hrs.mul_right c.property.2) hBez
    (crossCuspCanonicalCell hs hrs hBez c) (crossCuspCanonicalCell_label hs hrs hBez c) hm hn (by omega) hy

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R10OrthoTwo

-/
section
open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

theorem norm_j_one {v : ℝ} (hv : 0 < v) :
    ‖besselJ (↑(1:ℕ):ℂ) (2 * (v:ℂ))‖ ≤ v * Real.exp 1 := by
  rw [← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_mul]
  rcases le_total v 1 with h|h
  · refine (norm_besselJ_nat_le_factorial 1 (by positivity : 0 < 2*v)).trans ?_
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),pow_one,Nat.factorial_one,
      Nat.cast_one,div_one]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hv.le
  · exact (norm_besselJ_nat_real_le_one 1 (2*v)).trans
      (one_le_mul_of_one_le_of_one_le h (Real.one_le_exp (by norm_num)))

theorem norm_orbital_two {q m n y : ℝ} (hq : 0 < q) (hm : 0 < m)
    (hn : 0 < n) (hy : 0 < y) :
    ‖∫ x : ℝ, peterssonOrbitalIntegrand 2 q m n y x‖ ≤
      ((2*Real.pi)^2 * Real.exp 1) * (n * Real.exp (-(2*Real.pi*y)*n)) / q^2 := by
  rw [integral_peterssonOrbitalIntegrand one_pos hq hm hn hy]
  have hmn : 0 < Real.sqrt (m*n) := by positivity
  simp only [norm_mul,norm_div,norm_inv,norm_pow,norm_I,one_pow,pow_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq,abs_of_pos hn,abs_of_pos hmn,
    abs_of_pos Real.pi_pos,Complex.norm_exp,Complex.neg_re,
    Complex.ofReal_re]
  refine (mul_le_mul_of_nonneg_left (norm_j_one (show 0 < 2*Real.pi*Real.sqrt (m*n)/q by positivity))
    (by positivity)).trans_eq ?_
  rw [neg_mul]
  field_simp
  ring

theorem uniform_majorant {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {m : ℤ} (hm : m ≠ 0) :
    ∃ U : CrossCuspModulus r → ℝ, Summable U ∧ ∀ n : ℤ, ∀ c,
      ‖crossCuspHeightArithmetic hs hrs m n c‖ /
        (Real.sqrt r * (s*c.val:ℕ))^2 ≤ U c := by
  have hInjective : Function.Injective (fun c : CrossCuspModulus r => s * c.val) :=
    fun _ _ h => Subtype.ext (Nat.eq_of_mul_eq_mul_left hs h)
  have hS := ((summable_divisorCard_div_rpow (s := 3 / 2) (by norm_num)).comp_injective hInjective).mul_left
    (Real.sqrt (m.natAbs : ℝ) / (r : ℝ))
  refine ⟨_,hS,fun n c => ?_⟩
  let q : ℕ := s * c.val
  have hq : 0 < q := Nat.mul_pos hs c.property.1
  let : NeZero q := ⟨hq.ne'⟩
  let a : ZMod q := (↑(ZMod.unitOfCoprime r (hrs.mul_right c.property.2))⁻¹ : ZMod q) * n
  have hG : q.gcd (a.val.gcd m.natAbs) ≤ m.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hm) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have hWeil : ‖crossCuspHeightArithmetic hs hrs m n c‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt m.natAbs * Real.sqrt q :=
    (norm_kloostermanSum_le_weil q a m).trans (by gcongr)
  have hQ : 0 < (q : ℝ) := by exact_mod_cast hq
  have hR : 0 < (r : ℝ) := by exact_mod_cast hr
  change _ / (Real.sqrt r * (q : ℝ)) ^ 2 ≤ Real.sqrt m.natAbs / (r : ℝ) *
    ((q.divisors.card : ℝ) / (q : ℝ) ^ (3 / 2 : ℝ))
  rw [mul_pow, Real.sq_sqrt hR.le]
  refine (div_le_div_of_nonneg_right hWeil (by positivity)).trans_eq ?_
  rw [show (q : ℝ) ^ 2 = (q : ℝ) * (q : ℝ) from pow_two _]
  have hEq := sqrt_div_sq_eq_inv_rpow hQ
  rw [div_eq_mul_inv, mul_inv] at hEq
  rw [div_eq_mul_inv (3 : ℝ) 2] at hEq
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination ((q.divisors.card : ℝ) * Real.sqrt m.natAbs * (r : ℝ)⁻¹) * hEq

def twoMode {r s : ℕ} (hs : 0 < s) (hrs : r.Coprime s)
    (m n : ℤ) (y : ℝ) : ℂ :=
  ∑' c : CrossCuspModulus r, crossCuspHeightArithmetic hs hrs m n c *
    ∫ x : ℝ, peterssonOrbitalIntegrand 2 (Real.sqrt r * (s*c.val:ℕ)) m n y x

private theorem bound_norm_tsum {ι : Type*} {f : ι → ℂ} {g : ι → ℝ}
    (hg : Summable g) (h : ∀ i, ‖f i‖ ≤ g i) : ‖∑' i, f i‖ ≤ ∑' i, g i := by
  have hs := hg.of_nonneg_of_le (fun _ => norm_nonneg _) h
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum h hg)

theorem twoMode_summable {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {m : ℤ} (hm : 0 < m) {y : ℝ} (hy : 0 < y) :
    Summable (fun n : ℤ => twoMode hs hrs m n y) := by
  obtain ⟨U,hU,hb⟩ := uniform_majorant hr hs hrs hm.ne'
  have hz (n : ℤ) (hn : n ≤ 0) : twoMode hs hrs m n y = 0 := by
    unfold twoMode
    refine (tsum_congr (g := fun _ => (0:ℂ)) (fun c => ?_)).trans tsum_zero
    rw [integral_peterssonOrbitalIntegrand_nonpositive one_pos
      (by have := c.property.1;positivity) (by exact_mod_cast hn) hy,mul_zero]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_,summable_zero.congr (fun n => (hz _ (by omega)).symm)⟩
  have h := (Real.summable_pow_mul_exp_neg_nat_mul 1 (show 0 < 2*Real.pi*y by positivity)).mul_left
    ((2*Real.pi)^2 * Real.exp 1)
  refine (h.mul_right (∑' c, U c)).of_norm_bounded (fun n => ?_)
  simp only [pow_one]
  by_cases hn : n = 0
  · simp [hn,hz]
  let A := ((2*Real.pi)^2*Real.exp 1)*((n:ℝ)*Real.exp (-(2*Real.pi*y)*n))
  have hA : 0 ≤ A := by unfold A;positivity
  change ‖∑' c : CrossCuspModulus r, _‖ ≤ A * ∑' c, U c
  rw [← tsum_mul_left]
  refine bound_norm_tsum (hU.mul_left A) ?_
  intro c
  have hq : 0 < Real.sqrt r * (s*c.val:ℕ) := by have := c.property.1;positivity
  have hp : 0 < ((n:ℤ):ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have ht := norm_orbital_two hq (by exact_mod_cast hm : 0 < (m:ℝ)) hp hy
  rw [Int.cast_natCast] at ht
  rw [norm_mul,Int.cast_natCast]
  refine (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans ?_
  change _ * (A / _) ≤ A * _
  rw [← mul_div_assoc,mul_comm _ A,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hb n c) hA

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R10OrthoProfile

-/
section
open Complex Filter MeasureTheory Set
open scoped MatrixGroups UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

def twoProfile {r s : ℕ} (hs : 0 < s) (hrs : r.Coprime s) (m : ℤ) (y x : ℝ) :=
  ∑' n : ℤ, twoMode hs hrs m n y * cuspPhase n x

private theorem peterssonWeightTwo_phase_product (j n : ℤ) (x : ℝ) :
    cuspPhase j x * cuspPhase (-n) x = cuspPhase (j - n) x := by
  simp only [cuspPhase, ← Complex.exp_add, Int.cast_neg, Int.cast_sub]
  congr 1
  ring

set_option maxHeartbeats 1300000 in
theorem integral_peterssonWeightTwoCrossCuspEndpoint {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {m : ℤ} (hm : 0 < m) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, twoProfile hs hrs m y x *
      cuspPhase (-n) x) = twoMode hs hrs m n y := by
  classical
  let A (j : ℤ) := twoMode hs hrs m j y
  let F (j : ℤ) (x : ℝ) := A j * cuspPhase (j - n) x
  let D := Ico (0 : ℝ) 1
  have hAS : Summable A := twoMode_summable hr hs hrs hm hy
  have hF (j : ℤ) : IntegrableOn (F j) D := by
    have hc : Continuous (F j) := by unfold F cuspPhase; fun_prop
    exact hc.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ico_subset_Icc_self
  have hFn (j : ℤ) : (∫ x in D, ‖F j x‖) = ‖A j‖ := by
    simp only [F, norm_mul, cuspPhase_norm, mul_one, setIntegral_const, D, Measure.real,
      Real.volume_Ico, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
  have hSum : Summable (fun j : ℤ => ∫ x in D, ‖F j x‖) := hAS.norm.congr fun j => (hFn j).symm
  have hEq (x : ℝ) : twoProfile hs hrs m y x *
      cuspPhase (-n) x = ∑' j : ℤ, F j x := by
    change (∑' j : ℤ, A j * cuspPhase j x) * cuspPhase (-n) x = _
    rw [← tsum_mul_right]
    apply tsum_congr
    intro j
    rw [mul_assoc, peterssonWeightTwo_phase_product]
  simp_rw [hEq]
  rw [← integral_tsum_of_summable_integral_norm hF hSum]
  have hJ (j : ℤ) : (∫ x in D, F j x) = if j = n then A j else 0 := by
    unfold F D
    rw [integral_const_mul, integral_cuspPhase]
    by_cases h : j = n
    · simp [h]
    · simp [sub_ne_zero.mpr h, h]
  simp_rw [hJ, tsum_ite_eq]
  rfl

variable {r s : ℕ} {b d m n : ℤ} {j : ℕ} {y : ℝ}
    (hs : 0 < s) (hrs : r.Coprime s) (hBez : (r:ℤ)*d-(s:ℤ)*b=1)

def profile (m : ℤ) (k : ℕ) (y x : ℝ) : ℂ :=
  if k=2 then twoProfile hs hrs m y x else peterssonAllCrossCuspFibers hs hrs hBez m k y x

def outCoeff (m n : ℤ) (j : ℕ) (y : ℝ) : ℂ :=
      ∑' c : CrossCuspModulus r,
        letI : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
        let q := Real.sqrt r * (s * c.val : ℕ)
        let v := 2 * Real.pi * Real.sqrt ((m : ℝ) * n) / q
        kloostermanSum (s * c.val)
          ((↑(ZMod.unitOfCoprime r (hrs.mul_right c.property.2))⁻¹ : ZMod (s * c.val)) * m) n *
          (((((2 * Real.pi : ℝ) : ℂ) * (I ^ (j + 1))⁻¹ / (q : ℂ)) *
            (((n : ℝ) / Real.sqrt ((m : ℝ) * n) : ℝ) : ℂ) ^ j *
            Complex.exp (-((2 * Real.pi * y * (n : ℝ) : ℝ) : ℂ))) *
          besselJ (j : ℂ) (2 * (v : ℂ)))

set_option maxHeartbeats 700000 in
theorem profile_fourier (hr : 0 < r) (hj : 0 < j) (hm : 0 < m) (hn : 0 < n) (hy : 0 < y) :
    (∫ x in Ico (0:ℝ) 1, profile hs hrs hBez m (j+1) y x * cuspPhase (-n) x) =
      outCoeff hs hrs m n j y := by
  by_cases h : j = 1
  · subst j
    simp only [profile,↓reduceIte]
    rw [integral_peterssonWeightTwoCrossCuspEndpoint hr hs hrs hm n hy]
    apply tsum_congr
    intro c
    let _ : NeZero (s*c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
    have hq : 0 < Real.sqrt r * (s*c.val:ℕ) := by have := c.property.1;positivity
    rw [integral_peterssonOrbitalIntegrand one_pos hq
      (by exact_mod_cast hm) (by exact_mod_cast hn) hy]
    unfold crossCuspHeightArithmetic
    rw [← kloostermanSum_transfer_unit,kloosterman_swap]
  have h' : 2 ≤ j := by omega
  simp only [profile,ite_eq_right (show j+1 ≠ 2 by omega)]
  exact integral_peterssonAllCrossCuspFibers hr hs hrs hBez hm hn h' hy

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

