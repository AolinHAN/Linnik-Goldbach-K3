import K3.Correlations.Diagonal

/-! # The three orientations of the interval in Lemma 3

Here h denotes the absolute value of the nonzero shift. For a
reflection a negative shift would leave the common interval empty.
We count the integers in (L,U]. This differs from the length of J₀
by one when J₀ is nonempty, harmless since N/(log N)^20 tends to infinity. -/

noncomputable section
open Finset Filter
namespace K3.Correlation

inductive Direction where
  | plus
  | minus
  | reflection

namespace Direction

def start (h : ℕ) : Direction → ℕ
  | .minus => h
  | _ => 0

def finish (N h : ℕ) : Direction → ℕ
  | .plus => N-h
  | .minus => N
  | .reflection => h-1

def arg (h n : ℕ) : Direction → ℕ
  | .plus => n+h
  | .minus => n-h
  | .reflection => h-n

def rev : Direction → Direction
  | .plus => .minus
  | .minus => .plus
  | .reflection => .reflection

def classes (Q a b h : ℕ) : Direction → Prop
  | .plus => a+h ≡ b [MOD Q]
  | .minus => b+h ≡ a [MOD Q]
  | .reflection => a+b ≡ h [MOD Q]

variable (d : Direction) {N Q a b h n : ℕ}

theorem reverse (hc : d.classes Q a b h) : d.rev.classes Q b a h := by
  cases d <;> simp only [rev,classes] at *
  · exact hc
  · exact hc
  · rwa [Nat.add_comm]

theorem endpoints (hh : h ≤ N) :
    d.start h ≤ d.finish N h ∧ d.finish N h ≤ N := by
  cases d <;> simp only [start,finish] <;> omega

theorem aligned (N h : ℕ) :
    Aligned (d.start h) (d.finish N h) h (fun n => d.arg h n) := by
  cases d
  · exact aligned_add 0 (N-h) h
  · exact aligned_sub le_rfl
  · exact aligned_reflect (Nat.sub_le _ _)

theorem image (hh : h ≤ N) (hn : n ∈ Ioc (d.start h) (d.finish N h)) :
    d.arg h n ∈ Ioc (d.rev.start h) (d.rev.finish N h) ∧
      d.rev.arg h (d.arg h n) = n := by
  cases d <;> simp only [rev,start,finish,arg,mem_Ioc] at * <;> omega

theorem residue (hh : h ≤ N) (hn : n ∈ Ioc (d.start h) (d.finish N h))
    (hc : d.classes Q a b h) (ha : n ≡ a [MOD Q]) :
    d.arg h n ≡ b [MOD Q] := by
  cases d <;> simp only [start,finish,arg,classes,mem_Ioc] at *
  · exact (ha.add_right h).trans hc
  · apply Nat.ModEq.add_right_cancel' h
    rw [Nat.sub_add_cancel hn.1.le]
    exact ha.trans hc.symm
  · apply Nat.ModEq.add_left_cancel' n
    rw [Nat.add_sub_of_le (by omega)]
    exact hc.symm.trans ((ha.add_right b).symm)

theorem width (hh : h ≤ N) :
    d.rev.finish N h - d.rev.start h = d.finish N h - d.start h := by
  cases d <;> simp [rev,start,finish]

def long (N h : ℕ) (C : ℝ) (d : Direction) :=
  (N:ℝ)-((d.finish N h - d.start h:ℕ):ℝ) ≤ C*((N:ℝ)/logn N^20)

theorem reverse_long (hh : h ≤ N) {C : ℝ} (hc : d.long N h C) :
    d.rev.long N h C := by
  rw [long,d.width hh]
  exact hc

theorem sufficient (C : ℝ) : ∀ᶠ N : ℕ in atTop, ∀ h ≤ N, ∀ d : Direction,
    d.long N h C → NearFull N (d.start h) (d.finish N h) := by
  filter_upwards [logn_top.eventually (eventually_ge_atTop 1),
    logn_top.eventually (eventually_ge_atTop C)] with N hl hC h hh d hw
  obtain ⟨hu,hv⟩ := d.endpoints hh
  refine ⟨hu,hv,Or.inr ?_⟩
  rw [long,Nat.cast_sub hu] at hw
  rw [Nat.cast_sub hv]
  have hp := zero_lt_one.trans_le hl
  have ht : C ≤ 4*logn N^19 := by
    linarith only [hC,hl,le_self_pow₀ hl (by decide : (19:ℕ) ≠ 0)]
  have hm := mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ (N:ℝ)/logn N^20)
  have he : 4*logn N^19*((N:ℝ)/logn N^20) = 4*((N:ℝ)/logn N) := by field_simp
  linarith only [hw,hm,he]

def sum (N Q a h : ℕ) (d : Direction) (f g : ℕ → ℝ) :=
  classSum (d.start h) (d.finish N h) Q a (fun n => f n * g (d.arg h n))

theorem swap (hh : h ≤ N) (hc : d.classes Q a b h) (f g : ℕ → ℝ) :
    d.sum N Q a h f g = d.rev.sum N Q b h g f := by
  unfold sum classSum
  have hr : d.rev.rev = d := by cases d <;> rfl
  refine sum_bij' (fun n _ => d.arg h n) (fun n _ => d.rev.arg h n) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(d.image hh hn).1,d.residue hh hn hc he⟩
  · intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨by simpa only [hr] using (d.rev.image hh hn).1,
      d.rev.residue hh hn (d.reverse hc) he⟩
  · exact fun _ hn => (d.image hh (mem_filter.mp hn).1).2
  · exact fun _ hn => by simpa only [hr] using (d.rev.image hh (mem_filter.mp hn).1).2
  · intro n hn
    rw [(d.image hh (mem_filter.mp hn).1).2,mul_comm]

end Direction
end K3.Correlation
end
