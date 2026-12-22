import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrAction
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrTailDefs

/- Local change for Appendix A. Apply sparse-set estimates to the class-restricted weights. -/

/-!
Adapted from the Window section of PortWangSieveSbbSameBandPairLowerPremise
in Goldbach-Proofs, Apache-2.0, retaining the estimates adapted there from
RoughSemiprimeJointTenth.SparseWindows by logtrusoul (535756d182695a46dcc52db63def774131db933d)
and WeakChenLi2026S2SieveLower.SparseWindows (64cc7901a8629e7d3865e45143b165b6924d9e6c).
Here the two outer endpoints are arbitrary within a shell.
-/

noncomputable section
namespace MR
open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (Weight save)
open BB.Blocks (Mesh edge Tame cell cut tiles walls)
open scoped Classical

variable {H k p a b : ℕ} {x : Shell} {ε : ℝ} {X Y V : Weight}

def thinPower (a : ℕ) : ℕ := 2 * (16 + a + shiftLoss 14)
def meshFor (p : ℕ) : ℕ := thinPower (p+1) + 1
def pay (p : ℕ) : ℕ := p+1+(meshFor p+2)

def SparseAt (k a : ℕ) : Prop :=
  ∀ {ε : ℝ} {x : Shell}, Site ε (2^k) x →
    ∀ {F G : Weight}, Tame (2^k) 7 6 F → Tame (2^k) 7 6 G →
    ∀ Z : Finset ℕ, (Z.card : ℝ) ≤ save (2^k) (thinPower a) →
    (∀ n ∈ Ico 1 (2^k), n ∉ Z → F n = G n) →
    |rawAction (2^k) x F - rawAction (2^k) x G| ≤ save (2^k) a

theorem on_support {p : ℕ} (hs : SparseAt k p) (h : Site ε (2^k) x)
    {F G : Weight} (hf : Tame (2^k) 7 6 F) (hg : Tame (2^k) 7 6 G)
    (Z : Finset ℕ) (hz : (Z.card : ℝ) ≤ save (2^k) (thinPower p))
    (eq : ∀ n ∈ Ico 1 (2^k), n ∉ Z → F n = G n) :
    |action (2^k) x F - action (2^k) x G| ≤ save (2^k) p := by
  apply hs h (hf.kept x.inClass) (hg.kept x.inClass) Z hz
  intro n hn hne
  simp [Wang2.Pack.keep, eq n hn hne]

theorem site_mesh (p : ℕ) : ∀ᶠ k : ℕ in atTop, Mesh (2^k) (meshFor p) :=
  BB.Blocks.meshes _ (by unfold meshFor; omega)

def piece (H W i a b : ℕ) (x : Shell) (X Y V : Weight) : Weight :=
  cell H W i a b x.lo x.hi X Y V

theorem Site.edges [R6Large H] (h : Site ε H x) : edge H x.lo ∧ edge H x.hi := by
  have hl := h.low
  have hh := h.big
  have he := h.live
  constructor <;> apply BB.Blocks.large_edge <;> omega

theorem use_cells [R6Large (2^k)] (h : Site ε (2^k) x) (hs : SparseAt k (p+1))
    (hp : Mesh (2^k) (meshFor p)) (ha : edge (2^k) a) (hb : edge (2^k) b)
    (hx : Tame (2^k) 1 0 X) (hy : Tame (2^k) 1 0 Y) (hv : Tame (2^k) 5 4 V)
    (hc : ∀ i : ℕ, |action (2^k) x
      (piece (2^k) (meshFor p) i a b x X Y V)| ≤ save (2^k) (pay p)) :
    |probe (2^k) x (cut a b (X*Y)*V)| ≤ save (2^k) p := by
  let H := (2^k : ℕ)
  let W := meshFor p
  let z := tiles H W a b x.lo x.hi X Y V
  have hl : 64 ≤ Real.log H := hp.large
  have h₁ : Tame H 7 6 (cut x.lo x.hi (cut a b (X*Y)*V)) :=
    (((hx.mul hy).kept _).mul hv).kept _
  have h₂ : Tame H 7 6 z := BB.Blocks.tame_tiles hx hy hv
  have hd : |probe H x (cut a b (X*Y)*V) - action H x z| ≤ save H (p+1) := by
    have hH : 1 < H := lt_of_lt_of_le (by decide) h.big
    refine on_support hs h h₁ h₂ (walls H W a b x.lo x.hi)
      (BB.Blocks.walls_card hp ha hb h.edges.1 h.edges.2) (fun n hn hn' => ?_)
    exact (BB.Blocks.tiles_match hH hn hn').symm
  have ht : |action H x z| ≤ save H (p+1) := by
    unfold z tiles
    rw [action_sum]
    have hcard : ((range (r3Count H W)).card : ℝ) ≤ (Real.log H)^(W+2) := by
      rw [card_range]
      exact r3_count_le (by linarith) W
    exact BB.Blocks.sum_save _ _ (by linarith) hcard (fun i _ => hc i)
  have ht' (s t : ℝ) : |s| ≤ |s-t| + |t| := by
    simpa only [sub_add_cancel] using abs_add_le (s-t) t
  exact (ht' _ (action H x z)).trans
    ((add_le_add hd ht).trans (BB.Blocks.save_join (by linarith : 2 ≤ Real.log H) p))

end MR
end
