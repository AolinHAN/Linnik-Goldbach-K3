import K3.Quadrature.Supports

/-! # Two-sided enclosures and the mixed comparison -/

/-! Sum the signed data in each dimension before clearing
denominators. For an error only the absolute coefficients enter. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


abbrev ValuesOn (n : ℕ) := ℕ → ℕ → Tuple (n+1) → ℝ
def allTiles (i p n : ℕ) (mass : Bool) (f : ValuesOn n) :=
  ∑ a ∈ range (vertices n).length, ∑ q ∈ range (4-n), ∑ b ∈ faces p n a,
    (mult mass q:ℝ) * (cost i p n a q b:ℝ) * f a q b

def meanValues (p n : ℕ) : ValuesOn n := fun a q b => average n (actual p n a q b)
def nodeValues (p n : ℕ) (v w : Chart) : ValuesOn n :=
  fun a q b => observe n (measured v w p n a q b)

variable {n p i : ℕ} {v w : Chart}

theorem true_sum (hn : Dim n) (hp : 60 ≤ p) (i : ℕ) :
    sectionTerm i p n = allTiles i p n false (meanValues p n) / ((CF:ℝ)^2*sectionVolume n) := by
  rw [sectionTerm,ite_eq_right (Nat.ne_of_gt hn.1),dimensionSum,allTiles,sum_comm
    (s:=range (vertices n).length),sum_div]
  refine sum_congr rfl fun q hq => ?_
  simp only [integralType_eq hn hp,mul_sum,meanValues,← mul_div_assoc,mul_assoc]

theorem abs_mult (q : ℕ) : |(mult false q:ℝ)| = (mult true q:ℝ) := by
  by_cases h : q=1 <;> norm_num [mult,signed,h]

theorem weighted_mass (hi : i < 104) (hs : prepared i) (hp : 0 < p) (hn : Dim n) :
    (absolute i p n (scoreData i):ℝ) = allTiles i p n true (fun _ _ _ => 1) := by
  rw [absolute,ite_eq_right (Nat.ne_of_gt hn.1),massI,addI_eq,Int.cast_sum,allTiles]
  refine sum_congr rfl fun a _ => ?_
  rw [← unitRow,per_mass (a:=a) hi hs hp hn.1 hn.2]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,mul_sum,mul_one]

theorem error_each (hi : i < 104) (hs : prepared i) (hn : Dim n) (h : Evaluated p v w) :
    |allTiles i p n false (meanValues p n) - allTiles i p n false (nodeValues p n v w)| ≤
      (absolute i p n (scoreData i):ℝ) * allowance n (bound p) := by
  rw [weighted_mass hi hs h.pos hn]
  simp only [allTiles,← sum_sub_distrib,sum_mul,mul_one]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun a ha => ?_
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun q _ => ?_
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun b hb => ?_
  rw [← mul_sub,abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (h.cubature ⟨hn,mem_range.mp ha⟩ hb q) (abs_nonneg _))
  rw [abs_mul,abs_mult,abs_of_nonneg (Nat.cast_nonneg _)]

end K3.Gram.Grid
end

noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


def raw (i p n : ℕ) (v w : Chart) :=
  (subtotal i p n (scoreData i) (numbers v p 1) (numbers w p (-1)):ℝ)

def denRule (n : ℕ) := (FP:ℝ)^(n+1)*denominator n

variable {i n p : ℕ} {v w : Chart}

theorem node_sum (hi : i < 104) (hs : prepared i) (hn : Dim n) (h : Evaluated p v w) :
    raw i p n v w / denRule n = allTiles i p n false (nodeValues p n v w) := by
  rw [raw,subtotal,ite_eq_right (Nat.ne_of_gt hn.1),valueI,addI_eq,Int.cast_sum,sum_div,allTiles]
  refine sum_congr rfl fun a ha => ?_
  have ht : Piece n a := ⟨hn,mem_range.mp ha⟩
  rw [addI_eq,Int.cast_sum]
  have he (k) (hk : k ∈ range (length n)) := per_node hi hs h hn.1 hn.2
    (ht.valid (mem_range.mp hk))
  simp only [Int.cast_mul]
  rw [sum_congr rfl (fun k hk => congrArg ((weight n k:ℝ)* ·)
    (congrArg (Int.cast (R:=ℝ)) (he k hk)))]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_sum]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun b _ => ?_
  simp only [nodeValues,observe,measured,denRule,sum_div,mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem sectionVolume_pos (n : ℕ) : 0 < sectionVolume n := by
  have := Nat.factorial_pos n
  unfold sectionVolume;positivity

theorem fp_pos : 0 < (FP:ℝ) := by norm_num [FP]
theorem cf_pos : 0 < (CF:ℝ) := by norm_num [CF]

theorem dimension_error (hi : i < 104) (hs : prepared i) (hn : Dim n) (h : Evaluated p v w) :
    |sectionTerm i p n - raw i p n v w / (denRule n*(CF^2*sectionVolume n))| ≤
      absolute i p n (scoreData i) * (allowance n (bound p)/(CF^2*sectionVolume n)) := by
  rw [true_sum hn h.1.min i,← div_div _ (denRule n),node_sum hi hs hn h,← sub_div,abs_div,
    abs_of_pos (mul_pos (pow_pos cf_pos 2) (sectionVolume_pos n)),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (error_each hi hs hn h)
    (mul_pos (pow_pos cf_pos 2) (sectionVolume_pos n)).le

end K3.Gram.Grid
end

/-! The zero-dimensional section uses the value at the right
endpoint of the last cell. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


variable {i p : ℕ} {v w : Chart}

theorem right_end (h : Verified p 1 v) :
    |density (threshold p) 1 1 -
      (field (numbers v p 1 (1,1)) (799-p):ℝ)/FP| ≤ 1/(CF:ℝ) := by
  have hu := h.max
  have hv : Valid (1,1) := ⟨by decide,le_rfl⟩
  have h1 := h.approx (i:=799) (by decide) (by omega) (u:=1) ⟨zero_le_one,le_rfl⟩
  have h2 := h.sample_error (i:=799) (by decide) hv
  rw [Int.cast_one,show point 799 1=1 by norm_num [point]] at h1
  rw [sampleReal,Int.cast_one,one_mul,show location (1,1)=1 by norm_num [location]] at h2
  rw [(h.numbers hv).entry (by decide) (by omega),after,Nat.add_sub_of_le (by omega),
    ite_eq_left (by decide)]
  refine (abs_sub_le _ (polynomial (coeff v 799) 1) _).trans ?_
  rw [abs_sub_comm _ ((sample _ _ _:ℝ)/FP)]
  exact (add_le_add h1 h2).trans (by norm_num [E,CF])

theorem endpoint_error (i : ℕ) (w : Chart) (h : Verified p 1 v) :
    |sectionTerm i p 0 - raw i p 0 v w / (denRule 0*(CF^2*sectionVolume 0))| ≤
      absolute i p 0 (scoreData i) * (allowance 0 (bound p)/(CF^2*sectionVolume 0)) := by
  have he := mul_le_mul_of_nonneg_left (right_end h)
    (sq_nonneg ((cNum i 0:ℝ)/CF))
  rw [← abs_of_nonneg (sq_nonneg ((cNum i 0:ℝ)/CF)),← abs_mul] at he
  rw [abs_of_nonneg (sq_nonneg ((cNum i 0:ℝ)/CF))] at he
  simp only [sectionTerm,raw,subtotal,firstI,denRule,absolute,c_first,ite_true,allowance,
    Nat.cast_zero,zero_add,Nat.factorial_zero,Nat.cast_one,sectionVolume,pow_zero,
    show denominator 0=1 by rfl,pow_one,mul_one,Int.cast_mul,Int.cast_natCast,Int.cast_pow,
    Nat.cast_mul,Nat.cast_pow]
  convert he using 1
  · congr 1;ring
  · ring

theorem all_dimensions (hi : i < 104) (hs : prepared i) (h : Evaluated p v w)
    {n : ℕ} (hn : n < 4) :
    |sectionTerm i p n - raw i p n v w / (denRule n*(CF^2*sectionVolume n))| ≤
      absolute i p n (scoreData i) * (allowance n (bound p)/(CF^2*sectionVolume n)) := by
  rcases eq_or_ne n 0 with rfl|hne
  · exact endpoint_error i w h.1
  · exact dimension_error hi hs ⟨by omega,by omega⟩ h

end K3.Gram.Grid
end

/-! The common scale is divisible by every denominator in use.
These equalities justify the integer divisions before accumulation. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


theorem divisor_pos {p : ℕ} (hp : 0 < p) : 0 < (divisor p:ℝ) := by
  exact Nat.cast_pos.mpr (Nat.mul_pos (by decide : 0 < common) (pow_pos hp _))

variable {n p : ℕ}

theorem exact_den (hn : n < 4) :
    (factorV n p:ℝ) * (denRule n*(CF^2*sectionVolume n)) = divisor p := by
  let d := CF^2*FP^(n+1)*denominator n*800^n*n.factorial
  have hd : (common/d)*d = common := by
    unfold d
    interval_cases n <;> decide +kernel
  have hr : ((common/d:ℕ):ℝ)*d = common := by exact_mod_cast hd
  have he : denRule n*(CF^2*sectionVolume n) = (d:ℝ) := by
    unfold denRule sectionVolume d;push_cast;ring
  rw [he,factorV,Nat.cast_mul,mul_right_comm,hr,divisor,Nat.cast_mul]

theorem exact_err (hn : n < 4) :
    (factorE n p:ℝ) * (CF^3*(n.factorial:ℝ)*p^n) = (divisor p:ℝ)*(n+1) := by
  have hd : common / (CF^3*n.factorial) * (CF^3*n.factorial) = common := by
    interval_cases n <;> decide +kernel
  have ht : p^(3-n)*p^n = p^3 := by rw [← pow_add,show 3-n+n=3 by omega]
  have he : factorE n p * (CF^3*n.factorial*p^n) = divisor p*(n+1) := by
    rw [factorE,divisor]
    calc
      _ = (common/(CF^3*n.factorial)*(CF^3*n.factorial))*(p^(3-n)*p^n)*(n+1) := by ring
      _ = _ := by rw [hd,ht]
  exact_mod_cast he

theorem rule_den_pos (n : ℕ) : 0 < denRule n :=
  mul_pos (pow_pos fp_pos _) (den_pos n)

theorem scale_v (hn : n < 4) (hp : 0 < p) (x : ℝ) :
    x / (denRule n*(CF^2*sectionVolume n)) = x * factorV n p / divisor p := by
  rw [div_eq_div_iff (mul_pos (rule_den_pos n) (mul_pos (pow_pos cf_pos _) (sectionVolume_pos n))).ne'
    (divisor_pos hp).ne',mul_assoc,exact_den hn]

theorem scale_e (hn : n < 4) (hp : 0 < p) (x : ℝ) :
    x * (allowance n (bound p)/(CF^2*sectionVolume n)) = x * factorE n p / divisor p := by
  have hc := cf_pos
  have hf := Nat.factorial_pos n
  have hd := divisor_pos hp
  rw [show allowance n (bound p)/(CF^2*sectionVolume n) =
      (n+1:ℝ) / (CF^3*(n.factorial:ℝ)*p^n) by
    unfold allowance bound sectionVolume
    rw [div_pow]
    field_simp]
  rw [mul_div_assoc x (factorE n p:ℝ)]
  apply congrArg (x * ·)
  rw [div_eq_div_iff (by positivity) hd.ne']
  rw [exact_err hn,mul_comm]

theorem scale_prime (i : ℕ) (hp : 0 < p) :
    1-2*cStar i 0 = (primePart i p:ℝ)/divisor p := by
  have he : ((common/CF:ℕ):ℝ)*CF = common := by
    exact_mod_cast (by decide +kernel : common/CF*CF=common)
  have hc := cf_pos
  rw [c_first,eq_div_iff (divisor_pos hp).ne',divisor,Nat.cast_mul,← he,primePart]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,Nat.cast_pow]
  field_simp

end K3.Gram.Grid
end

/-! Two-sided enclosures, in the same units as the integer tests. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


variable {i j : ℕ}

theorem enclosure (hi : i < 104) (hs : prepared i) (h : Both j) (ht : meshT i ≤ meshT j) :
    |D i (meshT j) - (midNum i j:ℝ)/divisor (cutoff j)| ≤
      (errNum i j:ℝ)/divisor (cutoff j) := by
  let p := cutoff j
  let v := (charts j).1
  let w := (charts j).2
  have hv : Evaluated p v w := h
  have he (n) (hn : n ∈ range 4) :
      |sectionTerm i p n - raw i p n v w * factorV n p/divisor p| ≤
        (absolute i p n (scoreData i):ℝ)*factorE n p/divisor p := by
    rw [← scale_v (mem_range.mp hn) hv.pos,← scale_e (mem_range.mp hn) hv.pos]
    exact all_dimensions hi hs hv (mem_range.mp hn)
  have hz := (abs_sum_le_sum_abs _ _).trans (sum_le_sum he)
  rw [sum_sub_distrib] at hz
  change |(1 - 2*cStar i 0 + J i (threshold p)) -
    (fromCharts i p (scoreData i) v w:ℝ)/divisor p| ≤
    (errorSum i p (scoreData i):ℝ)/divisor p
  rw [exact_support hi hv.1.min ht,scale_prime i hv.pos,fromCharts,centreSum,errorSum,
    Int.cast_add,add_div,add_sub_add_left_eq_sub]
  simpa only [addI_eq,Int.cast_sum,Int.cast_mul,Int.cast_natCast,sum_div,raw] using hz

theorem intervals (hi : i < 104) (hs : prepared i) (h : Both j) (ht : meshT i ≤ meshT j) :
    D i (meshT j) ≤ (upNum i j:ℝ)/divisor (cutoff j) ∧
    (downNum i j:ℝ)/divisor (cutoff j) ≤ D i (meshT j) := by
  have he := enclosure hi hs h ht
  rw [abs_le] at he
  rw [upNum,downNum,Int.cast_add,Int.cast_sub,add_div,sub_div]
  constructor <;> linarith only [he.1,he.2]

end K3.Gram.Grid
end

/-! In the mixed estimate the second mean occurs with a
nonpositive coefficient. Its lower endpoint is essential. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


variable {i j : ℕ}

theorem denominator_pos (i : ℕ) : 0 < (divisor (cutoff i):ℝ) :=
  divisor_pos (by unfold cutoff;omega)

theorem from_upper {u : ℤ} {x : ℝ} {m : ℕ} (h : x ≤ (u:ℝ)/divisor (cutoff i))
    (h' : u*10^10 ≤ (m:ℤ)*divisor (cutoff i)) :
    x ≤ m/10000000000 := by
  apply h.trans
  rw [div_le_div_iff₀ (denominator_pos i) (by norm_num)]
  exact_mod_cast h'

theorem from_mixed (hi : i < 104) {u l : ℤ}
    (hu : D i (meshT i) ≤ (u:ℝ)/divisor (cutoff i))
    (hl : (l:ℝ)/divisor (cutoff 31) ≤ D i meshY)
    (h : (100*u*divisor (cutoff 31)-(100-(fNum i:ℤ))*l*divisor (cutoff i))*10^10 ≤
      (fNum i:ℤ)*gNum i*divisor (cutoff i)*divisor (cutoff 31)) :
    (mixing i)⁻¹*D i (meshT i) - ((mixing i)⁻¹-1)*D i meshY ≤ scoreG i := by
  have hp := (mix_range hi).1
  have he := sub_nonneg.mpr (one_le_inv₀ hp |>.mpr (mix_range hi).2)
  refine (sub_le_sub (mul_le_mul_of_nonneg_left hu (inv_pos.mpr hp).le)
    (mul_le_mul_of_nonneg_left hl he)).trans ?_
  have hd := denominator_pos i
  have hd' := denominator_pos 31
  have hw : (0:ℝ) < fNum i := Nat.cast_pos.mpr (score_row ⟨i,hi⟩).1
  have hh := Int.cast_le (R:=ℝ) |>.mpr h
  push_cast at hh
  rw [mixing,scoreG]
  field_simp
  linarith only [hh]

theorem certified (hi : i < 104) (hs : prepared i) (stock : Stock 0 104)
    (pass : passed i = true) : Quadrature i := by
  have hu := (intervals hi hs (stock i (Nat.zero_le i) hi) le_rfl).1
  rw [passed,Bool.and_eq_true,diagonalCheck,decide_eq_true_eq,mixedCheck] at pass
  refine ⟨from_upper hu pass.1,?_⟩
  have hx := pass.2
  by_cases hf : fNum i = 100
  · rw [ite_eq_left hf,decide_eq_true_eq] at hx
    have hm : mixing i = 1 := by norm_num [mixing,hf]
    rw [hm,inv_one,one_mul,sub_self,zero_mul,sub_zero]
    exact from_upper hu hx
  · rw [ite_eq_right hf,decide_eq_true_eq] at hx
    have ht : meshT i ≤ meshY := by
      by_contra! h
      have he := mix_one hi h.le
      rw [mixing,div_eq_iff (by norm_num),one_mul] at he
      exact hf (by exact_mod_cast he)
    exact from_mixed hi hu (intervals hi hs (stock 31 (by decide) (by decide)) ht).2 hx

end K3.Gram.Grid
end
