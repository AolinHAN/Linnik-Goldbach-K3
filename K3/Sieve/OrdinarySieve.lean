import K3.PrimePairs.FirstThreeTerms
import K3.Data.UpperData

/-! # Upper estimates at the 104 sieve levels -/

/-! The 12 pieces and their 104 evaluations are checked by integer arithmetic. -/
noncomputable section
namespace K3.Pair.Chart

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

theorem interfaces : ∀ i : Fin 5, ∀ b : Bool,
    (poly (i.val+2) b).sum = (poly (i.val+1) b).headD 0 ∧
    step (i.val+2) (poly (i.val+2) b) (poly (i.val+1) (!b)) = true := by
  decide +kernel

theorem good {k : ℕ} (hk : k < 6) (b : Bool) :
    Good (k+1) b (poly (k+1) b) := by
  induction k generalizing b with
  | zero =>
    intro s h h'
    norm_num at h h'
    cases b
    · rw [target,profile_zero h']
      norm_num [poly,value]
    · rw [target,profile_two h (by linarith)]
      norm_num [scale,poly,value]
  | succ k ih =>
    have hlo : k < 5 := by omega
    obtain ⟨he,ht⟩ := interfaces ⟨k,hlo⟩ b
    apply lift (j:=k+2) (by omega) ht
    · change (poly (k+2) b).sum = _ at he
      rw [he,← value_zero]
      have hv := ih (by omega) b (↑(k+1)+1) (by linarith) le_rfl
      rw [sub_self] at hv
      convert hv using 2
      push_cast
      ring
    · intro t h h'
      have hv := ih (by omega) (!b) t (by push_cast at *; linarith) (by push_cast at *; linarith)
      convert hv using 2
      push_cast
      ring

def bin (i : ℕ) := 400 / tNum i

def point (i : ℕ) : ℤ := ((bin i:ℤ)+1)*tNum i-400

theorem table : ∀ i : Fin 104,
    1 ≤ bin i ∧ bin i ≤ 6 ∧ bin i * tNum i ≤ 400 ∧ 400 ≤ (bin i + 1) * tNum i ∧
    4 * scaled (point i) (tNum i) (poly (bin i) true) ≤
      (sieveNum i:ℤ) * (tNum i:ℤ)^(poly (bin i) true).length := by
  decide +kernel

end K3.Pair.Chart

namespace K3.Pair.Chart

theorem at_bin {i : ℕ} (hi : i < 104) :
    4 * target true (400 / tNum i) ≤ sieveNum i := by
  have hp : 0 < tNum i := by unfold tNum; omega
  have hn : 0 < (tNum i:ℝ) := by positivity
  let j := bin i
  let p := poly j true
  let s : ℝ := 400 / tNum i
  obtain ⟨hl,hu,h1,h2,h3⟩ := table ⟨i,hi⟩
  change 1 ≤ j at hl
  change j ≤ 6 at hu
  have hlow : (j:ℝ) ≤ s := (le_div_iff₀ hn).mpr (by exact_mod_cast h1)
  have hhigh : s ≤ (j:ℝ)+1 := (div_le_iff₀ hn).mpr (by exact_mod_cast h2)
  have hg : Good j true p := by
    have eq := good (k:=j-1) (by omega) true
    rw [Nat.sub_add_cancel hl] at eq
    exact eq
  have hv := hg s hlow hhigh
  have he : (j:ℝ)+1-s = (point i:ℝ) / tNum i := by
    unfold s j point
    push_cast
    field_simp
  rw [he] at hv
  apply (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 4)).trans
  apply (mul_le_mul_iff_left₀ (pow_pos hn p.length)).mp
  rw [mul_assoc]
  have hs := scaled_value (point i) (tNum i) p (by exact_mod_cast hp)
  rw [Int.cast_natCast] at hs
  rw [← hs]
  exact_mod_cast h3

theorem upper {i : ℕ} (hi : i < 104) :
    canonical.F (1/(2*meshT i)) ≤ meshT i * sieveUpper i := by
  have ht : 0 < tNum i := by unfold tNum; omega
  have hn : 0 < (tNum i:ℝ) := by positivity
  have he : (1:ℝ)/(2*meshT i) = 400/tNum i := by rw [meshT];field_simp;ring
  rw [he,meshT,sieveUpper]
  have hh := at_bin hi
  unfold target scale at hh
  change profile true (400 / tNum i) ≤ _
  field_simp at hh ⊢
  linarith only [hh]

end K3.Pair.Chart
end

/-! Let the loss in the distribution exponent tend to zero only after
choosing a fixed row of the upper sieve. -/
noncomputable section
open Filter K3.Rosser
open scoped Topology
namespace K3.Pair

theorem Main.ordinary (h : Main canonical) {i : ℕ} (hi : i < 104) :
    OrdinarySieve i := by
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
  have h0 : canonical.F (S 0) < y*(sieveUpper i+ε)-y*ε/2 := by
    rw [show S 0 = 1/(2*meshT i) by unfold S y;field_simp;ring]
    have hb : canonical.F (1/(2*meshT i)) ≤ y*sieveUpper i := Chart.upper hi
    linarith only [hb,mul_pos he hy]
  have hp : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  obtain ⟨η,hη,hη',hv⟩ := (hp.and
    (((hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt ht).and
     ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const h0))).exists
  have hη0 : η < 1/2 := by
    have hh : 0 < (1/2-η)/y := zero_lt_one.trans hη'
    linarith [(lt_div_iff₀ hy).mp hh]
  refine ⟨η,hη,hη0,?_⟩
  have hx := h y (S η) (S η) (y*ε/2) hy hη' le_rfl (by positivity)
  rw [show S η*y=1/2-η by unfold S;field_simp] at hx
  filter_upwards [hx] with N hN
  have H := (hN (levelSift N η) le_rfl le_rfl).2
  have hb := mul_le_mul_of_nonneg_right
    (show canonical.F (S η)+y*ε/2 ≤ y*(sieveUpper i+ε) by linarith only [hv]) twin_pos.le
  apply (mul_le_mul_iff_right₀ hy).mp
  rw [← mul_assoc,← mul_assoc]
  exact H.trans hb

end K3.Pair
end
