import K3.Distribution.PrimeWindows
import K3.Distribution.ModulusDistribution

/-! # Summing the initial-segment bounds on the prime interval -/

noncomputable section
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (save)
open scoped Classical
namespace K3.Pair.Factors

variable {H N Q a h k j : ℕ} {w : ℝ} {v : Form} {scalarPart : ℂ →ₗ[ℝ] ℝ}

def piece (N j : ℕ) := Ioc (max (lowerEnd N) (2^j)) (min N (2^(j+1)))

theorem decompose_interval (hl : 0 < lowerEnd N) (f : ℕ → ℝ) :
    (∑ n ∈ Ioc (lowerEnd N) N, f n) =
    ∑ j ∈ ranks N, ∑ n ∈ piece N j, f n := by
  have hg (n) (hn : n ∈ Ioc (lowerEnd N) N) : Nat.log 2 (n-1) ∈ ranks N :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      ((Nat.sub_le n 1).trans (mem_Ioc.mp hn).2)))
  rw [← sum_fiberwise_of_maps_to hg]
  refine sum_congr rfl fun i _ => sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [mem_filter,mem_Ioc,piece,max_lt_iff,le_min_iff]
  constructor
  · rintro ⟨⟨hn,hu⟩,rfl⟩
    have e := Nat.pow_log_le_self 2 (show n-1 ≠ 0 by omega)
    have g := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n-1)
    omega
  · rintro ⟨⟨hn,hp⟩,hu,hq⟩
    exact ⟨⟨hn,hu⟩,Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)⟩

theorem piece_height (h : (piece N j).Nonempty) :
    lowPoint N ≤ (↑(2^(j+2):ℕ):ℝ) ∧ 2^(j+2) ≤ 4*N := by
  obtain ⟨n,hn⟩ := h
  simp only [piece,mem_Ioc,max_lt_iff,le_min_iff,pow_succ'] at hn
  have ha := ((window_iff N n).mpr ⟨hn.2.1,hn.1.1⟩).2
  rw [pow_succ',pow_succ']
  exact ⟨ha.le.trans (Nat.cast_le.mpr (by omega)),by omega⟩

def mangoldtSum (N Q a h : ℕ) (scalarPart : ℂ →ₗ[ℝ] ℝ) (v : Form) (n : ℕ) : ℝ :=
  (logn n)⁻¹ * (vonMangoldt n * projected N Q a h scalarPart v n)

def pieceBound (N : ℕ) (p : ℕ) := cap N 3 * (4*2^p * save N p)

theorem height_saving (hc : Close N H) (p : ℕ) :
    save H p ≤ 4*2^p * save N p := by
  have hl : 0 < logn N := Real.log_pos (by exact_mod_cast hc.big)
  have he : logn N ≤ 2*logn H := by linarith only [hc.pos,hc.hi]
  have hh : (H:ℝ) ≤ 4*N := by exact_mod_cast hc.size
  have ht := mul_le_mul hh (pow_le_pow_left₀ hl.le he p) (pow_nonneg hl.le p)
    (by positivity)
  rw [save,save,←mul_div_assoc,div_le_div_iff₀ (pow_pos hc.pos _) (pow_pos hl p)]
  rw [mul_pow] at ht
  unfold logn at *
  linarith only [ht]

theorem on_pieces (hq : 0 < Q) (law : MR.ShellBound r6η (Fixed Q w k)) (p : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ a h, PrimeRange N Q a h → ∀ v, Factored N (Q*h) w k v →
    ∀ scalarPart : ℂ →ₗ[ℝ] ℝ, (∀ z, |scalarPart z| ≤ ‖z‖) → ∀ j,
    |∑ n ∈ piece N j, mangoldtSum N Q a h scalarPart v n| ≤ pieceBound N p := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by decide)
  filter_upwards [close_on_interval,logn_top.eventually_ge_atTop 1,at_dyadic (law p),
    at_dyadic (ht.eventually (const_power (Q:ℝ) r6_ηpos)),
    at_dyadic (ht.eventually (eventually_ge_atTop 16))]
    with N hc hl hg hs hlarge a h hr v hv scalarPart hpart j
  have hpn : 0 < cap N 3 := zero_lt_one.trans_le (cap_le hl 3)
  rcases (piece N j).eq_empty_or_nonempty with h0|h0
  · rw [h0,sum_empty,abs_zero,pieceBound]
    have := BB.Blocks.save_nonneg N p
    positivity
  let H := (2^(j+2):ℕ)
  let L := max (lowerEnd N) (2^j)
  let U := min N (2^(j+1))
  obtain ⟨h1,h2⟩ := piece_height h0
  have h3 := hc _ h1 h2
  have h4 : 16 ≤ H := hlarge _ h3
  have h5 : H/4 ≤ L := by
    unfold H L
    rw [pow_succ',pow_succ']
    omega
  have hu : U ≤ H/2 := by
    unfold U H
    simp only [pow_succ']
    omega
  have hlu : L < U := nonempty_Ioc.mp h0
  have hp := hs _ h3
  obtain ⟨X,b,hx,hb,ev⟩ := hv.support
  subst v
  refine (class_prefix hlu (by omega) (mul_nonneg (BB.Blocks.save_nonneg H p) hpn.le)
    (scalarPart:=scalarPart) (v:=series X b) (N:=N) (Q:=Q) (a:=a) (h:=h) ?_).trans ?_
  · intro y hly hy
    have sx := make_site h3 hr h1 hl hq hp (by omega) h5 (hy.trans hu) hly hx hb hpart
    have htest := hg (j+2) h3 _ sx ⟨rfl,make_admissible h3 hr hl hq hp hx hv hpart⟩
    rw [probe_progression h3 sx hx hv,abs_div,abs_of_pos hpn,div_le_iff₀ hpn] at htest
    exact htest
  rw [pieceBound,mul_comm]
  exact mul_le_mul_of_nonneg_left (height_saving h3 p) hpn.le

theorem mangoldt_bound (hq : 0 < Q) (law : MR.ShellBound r6η (Fixed Q w k))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a h, PrimeRange N Q a h → ∀ v, Factored N (Q*h) w k v →
    ∀ scalarPart : ℂ →ₗ[ℝ] ℝ, (∀ z, |scalarPart z| ≤ ‖z‖) →
    logn N^2 * |∑ n ∈ Ioc (lowerEnd N) N, mangoldtSum N Q a h scalarPart v n| ≤ ε*N := by
  filter_upwards [on_pieces hq law 7,large_prime_cut,eventually_gt_atTop 1,
    logn_top.eventually_ge_atTop 1,logn_top.eventually_ge_atTop (41472/ε)]
    with N hp hcut hn hl hlarge a h hr v hv scalarPart hpart
  have h1 : 0 < logn N := zero_lt_one.trans_le hl
  have hL : 0 < lowerEnd N := lt_min (by omega) (Nat.floor_pos.mpr (by linarith))
  rw [decompose_interval hL]
  have hcard : (↑(ranks N).card : ℝ) ≤ 3 * logn N := by
    rw [ranks,card_range,Nat.cast_succ]
    exact natlog_bound le_rfl (by omega) hl
  have h2 := (abs_sum_le_sum_abs _ (ranks N)).trans (sum_le_sum fun j _ => hp a h hr v hv scalarPart hpart j)
  rw [sum_const,nsmul_eq_mul] at h2
  have hnn : 0 ≤ pieceBound N 7 := by
    have := BB.Blocks.save_nonneg N 7
    unfold pieceBound cap
    positivity
  refine (mul_le_mul_of_nonneg_left (h2.trans
    (mul_le_mul_of_nonneg_right hcard hnn)) (sq_nonneg _)).trans ?_
  have hcost := (div_le_iff₀ he).mp hlarge
  calc
    _ = 41472 * (N:ℝ)/logn N := by
      unfold pieceBound cap save logn
      unfold logn at h1
      field_simp
      ring
    _ ≤ ε*N := (div_le_iff₀ h1).mpr ((mul_le_mul_of_nonneg_right hcost
      (Nat.cast_nonneg N)).trans_eq (by ring))

end K3.Pair.Factors
end
