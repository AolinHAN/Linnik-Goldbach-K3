import K3.Distribution.RestrictedShell

/-! # Localizing the centred prime sum

We work directly inside the prime interval. Every nonempty dyadic
piece and all its initial segments have the height required for (A.6).
-/

noncomputable section
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight save clean)
open scoped Classical
namespace K3.Pair.Factors

def delta (h n d : ℕ) : ℝ :=
  (if d ∣ n+h then 1 else 0) - if n.Coprime d then (d.totient:ℝ)⁻¹ else 0

def projected (N Q a h : ℕ) (scalarPart : ℂ →ₗ[ℝ] ℝ) (v : Form) (n : ℕ) : ℝ :=
  if (2*h).Coprime n ∧ n%Q = a%Q then
    scalarPart (v (high N (fun d => delta h n d))) else 0

variable {N H Q a h l u k : ℕ} {scalarPart : ℂ →ₗ[ℝ] ℝ} {X : Bag} {b : Test} {w : ℝ}

theorem probe_progression (hc : Close N H)
    (sx : MR.Site r6η H (makeShell H N Q a h l u scalarPart X b))
    (hx : Within (Q*h) 0 (power N 0.60) X) (hv : Factored N (Q*h) w k (series X b)) :
    let x := makeShell H N Q a h l u scalarPart X b
    MR.probe H x (Wang2.Pack.clean x.W vonMangoldt) =
      (∑ n ∈ Ioc l u, vonMangoldt n * projected N Q a h scalarPart (series X b) n) / cap N 3 := by
  let x := makeShell H N Q a h l u scalarPart X b
  have hw : x.W = 2*h := by rw [MR.Shell.W]; simp only [x, shell_L]
  have hu : u ≤ H/2 := sx.high
  have ht : 8 ≤ H := sx.big
  have hn := Nat.zero_lt_of_lt hc.big
  have interval (d : ℕ) (hd : d ∈ MR.mods H x) :
      MR.centered H x.J d (Wang2.Pack.keep x.inClass (BB.Blocks.cut l u (Wang2.Pack.clean x.W vonMangoldt))) =
      ∑ n ∈ Ioc l u, vonMangoldt n *
        (if (2*h).Coprime n ∧ n%Q = a%Q then delta h n d else 0) := by
    have hd' := mem_Ioc.mp (mem_filter.mp hd).1
    have hd0 : 0 < d := Nat.zero_lt_of_lt hd'.1
    have hdH : d ≤ H^10 := (hd'.2.trans (Nat.floor_le_of_le sx.le)).trans
      (Nat.le_self_pow (by decide) H)
    have hs : Ioc l u ⊆ Ico 1 H := by
      intro n hn
      rw [mem_Ioc] at hn
      rw [mem_Ico]
      omega
    rw [MR.centered,sum_filter,←sum_subset hs]
    · refine sum_congr rfl fun n hn => ?_
      have e : x.inClass n ↔ n%Q = a%Q := Iff.rfl
      have hJ : hbKernel x.J d n = delta h n d := by
        have h0 : n%d = x.J%d ↔ d ∣ n+h := neg_class hd0 hdH
        simp only [delta,hbKernel,h0]
      by_cases ht' : (2*h).Coprime n
      · have hn' := Nat.coprime_two_left.mp (ht'.of_dvd_left (dvd_mul_right 2 h))
        simp only [Wang2.Pack.keep,ArithmeticFunction.coe_mk,BB.Blocks.cut,ite_eq_left hn,hw,
          Wang2.Pack.clean_apply, ht',hn',hJ,e,true_and,ite_true,ite_mul,mul_ite,zero_mul,mul_zero]
        split_ifs <;> tauto
      · simp only [Wang2.Pack.keep,ArithmeticFunction.coe_mk,BB.Blocks.cut,ite_eq_left hn,hw,
          Wang2.Pack.clean_apply,ht',hJ,false_and,ite_false,ite_self,mul_zero,zero_mul]
    · intro n _ hne
      simp only [Wang2.Pack.keep,ArithmeticFunction.coe_mk,BB.Blocks.cut,ite_eq_right hne,
        ite_self,zero_mul]
  change MR.rawAction H x (Wang2.Pack.keep x.inClass
    (BB.Blocks.cut l u (Wang2.Pack.clean x.W vonMangoldt))) = _
  rw [MR.rawAction,sum_congr rfl (fun d hd => congrArg (x.lam d * ·) (interval d hd))]
  simp only [mul_sum]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun n _ => ?_
  by_cases hg : (2*h).Coprime n ∧ n%Q = a%Q
  · simp only [projected,ite_eq_left hg]
    rw [mul_div_assoc,←project_sum hv hx hn scalarPart (MR.mods H x)
      (fun _ => supported_in_mods hc) (delta h n),mul_sum]
    exact sum_congr rfl fun d _ => mul_left_comm ..
  · simp [hg,projected]

theorem class_prefix {v : Form} (hlu : l < u) (hl : 4 ≤ l)
    {C : ℝ} (hc : 0 ≤ C)
    (hp : ∀ y, l < y → y ≤ u →
      |∑ n ∈ Ioc l y, vonMangoldt n * projected N Q a h scalarPart v n| ≤ C) :
    |∑ n ∈ Ioc l u, (logn n)⁻¹ * (vonMangoldt n * projected N Q a h scalarPart v n)| ≤ C := by
  have hm (n : ℕ) (hn : l < n) : 1 ≤ logn n := by
    have h4 : (2:ℝ)^2 ≤ n := by norm_num;exact_mod_cast (by omega : 4 ≤ n)
    have ht := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) h4
    rw [Real.log_pow] at ht
    push_cast at ht
    unfold logn
    linarith only [ht,Real.log_two_gt_d9]
  refine (decreasing_sum_bound hlu (fun n => (logn n)⁻¹) _ (inv_nonneg.mpr
    (Real.log_natCast_nonneg _)) ?_ hp).trans (mul_le_of_le_one_left hc
      (inv_le_one_of_one_le₀ (hm _ (Nat.lt_succ_self l))))
  intro n hn _
  apply (inv_le_inv₀ (Real.log_pos (show (1:ℝ)< ↑(n+1:ℕ) by exact_mod_cast (show 1 < n+1 by omega)))
    (zero_lt_one.trans_le (hm n hn))).mpr
  exact Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
    (by exact_mod_cast Nat.le_succ n)

end K3.Pair.Factors
end
