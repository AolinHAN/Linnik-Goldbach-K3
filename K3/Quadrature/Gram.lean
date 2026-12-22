import K3.Quadrature.Marked

/-! # From the section to four independent classes -/

/-! A shift on the three sums. The density is allowed to have
either sign. Boundedness will suffice for the commutation law. -/
noncomputable section
open MeasureTheory Filter
namespace K3.Gram

abbrev Operator := Test → Test

def shift (d : State) (a : ℝ → ℝ) (f : Test) (p : State) :=
  ∫ x, a x*f (move d x p) ∂unit

def Same (c : ℝ) (f g : Test) := ∀ p : State, c ≤ p.1 → f p = g p
def Stops (c : ℝ) (f : Test) := ∀ p : State, c ≤ p.1 → f p = 0

structure Linear (L : Operator) : Prop where
  nice : ∀ {f}, Nice f → Nice (L f)
  add : ∀ {f g}, Nice f → Nice g → L (fun p => f p+g p) = fun p => L f p + L g p
  scale : ∀ (b : ℝ) {f}, Nice f → L (fun p => b*f p) = fun p => b*L f p
  congr : ∀ {c f g}, Same c f g → Same c (L f) (L g)
  commute : ∀ {a f}, Nice a → Nice f → ∀ d, L (shift d a f) = shift d a (L f)

variable {d e : State} {a b : ℝ → ℝ} {f g : Test}

theorem unit_mem : ∀ᵐ x ∂unit, x ∈ Set.Icc (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

theorem move_fst (hd : d.1 = 1) (x : ℝ) (p : State) : (move d x p).1 = p.1+x := by
  simp [move,hd]

theorem shifted (ha : Nice a) (hf : Nice f) (d p : State) :
    Nice (fun x => a x*f (move d x p)) :=
  ha.mul (hf.comp (by unfold move; fun_prop))

theorem shift_nice (ha : Nice a) (hf : Nice f) (d : State) : Nice (shift d a f) := by
  apply Nice.integrate
  exact (ha.comp measurable_snd).mul (hf.comp (by unfold move;fun_prop))

theorem shifts_commute (ha : Nice a) (hb : Nice b) (hf : Nice f) (d e : State) :
    shift d a (shift e b f) = shift e b (shift d a f) := by
  funext p
  let F := fun r : ℝ × ℝ => a r.1 * (b r.2 * f (move e r.2 (move d r.1 p)))
  have hn : Nice F := (ha.comp measurable_fst).mul
    ((hb.comp measurable_snd).mul (hf.comp (by unfold move; fun_prop)))
  have he (x y : ℝ) : move e y (move d x p) = move d x (move e y p) := add_right_comm _ _ _
  have hi := integral_integral_swap (f:=fun x y => F (x,y)) (hn.integrable (unit.prod unit))
  simp only [F,he,integral_const_mul] at hi
  simp only [shift,he]
  apply hi.trans
  simp only [mul_left_comm (a _) (b _),integral_const_mul]

theorem shift_linear (hd : d.1 = 1) (ha : Nice a) : Linear (shift d a) where
  nice hf := shift_nice ha hf _
  add := by
    intro f g hf hg
    funext p
    simp only [shift,mul_add]
    exact integral_add ((shifted ha hf _ _).integrable _) ((shifted ha hg _ _).integrable _)
  scale := by
    intro c f _
    funext p
    simp only [shift,mul_left_comm (a _) c,integral_const_mul]
  congr := by
    intro c f g h p hp
    apply integral_congr_ae
    filter_upwards [unit_mem] with x hx
    rw [h _ (show c ≤ (move d x p).1 by rw [move_fst hd];exact hp.trans (le_add_of_nonneg_right hx.1))]
  commute := fun hb hf e => shifts_commute ha hb hf _ e

end K3.Gram
end

noncomputable section
open MeasureTheory
namespace K3.Gram

variable {L R : Operator} {d : State} {a : ℝ → ℝ} {f g : Test} {c : ℝ}

namespace Linear

theorem zero (h : Linear L) : L 0 = 0 := by
  simpa only [zero_mul,Pi.zero_def] using h.scale 0 (Nice.constant 0)

theorem stops (h : Linear L) (hf : Stops c f) : Stops c (L f) := by
  have he := h.congr (show Same c f 0 from hf)
  rw [h.zero] at he
  exact he

theorem sub (h : Linear L) (hf : Nice f) (hg : Nice g) :
    L (fun p => f p-g p) = fun p => L f p-L g p := by
  have hi := h.add hf (hg.times (-1))
  rw [h.scale (-1) hg] at hi
  simpa only [neg_one_mul,sub_eq_add_neg] using hi

theorem identity : Linear id := by
  constructor <;> intros <;> first | assumption | rfl

theorem plus (h : Linear L) (hr : Linear R) : Linear (fun f p => L f p+R f p) := by
  refine ⟨fun hf => (h.nice hf).add (hr.nice hf),?_,?_,?_,?_⟩
  · intro f g hf hg
    rw [h.add hf hg,hr.add hf hg]
    funext;ring
  · intro x f hf
    rw [h.scale _ hf,hr.scale _ hf]
    funext;ring
  · intro c f g ht p hp
    dsimp only
    rw [h.congr ht p hp,hr.congr ht p hp]
  · intro a f ha hf d
    rw [h.commute ha hf,hr.commute ha hf]
    funext p
    simp only [shift,mul_add]
    exact (integral_add ((shifted ha (h.nice hf) _ _).integrable _)
      ((shifted ha (hr.nice hf) _ _).integrable _)).symm

theorem times (h : Linear L) (x : ℝ) : Linear (fun f p => x*L f p) := by
  refine ⟨fun hf => (h.nice hf).times x,?_,?_,?_,?_⟩
  · intro f g hf hg
    rw [h.add hf hg]
    funext;ring
  · intro y f hf
    rw [h.scale _ hf]
    funext;ring
  · intro c f g ht p hp
    dsimp only
    rw [h.congr ht p hp]
  · intro a f ha hf d
    rw [h.commute ha hf]
    funext p
    simp only [shift,mul_left_comm (a _) x,integral_const_mul]

theorem minus (h : Linear L) (hr : Linear R) : Linear (fun f p => L f p-R f p) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.plus (hr.times (-1))

theorem compose (h : Linear L) (hr : Linear R) : Linear (L ∘ R) := by
  refine ⟨fun hf => h.nice (hr.nice hf),?_,?_,fun ht => h.congr (hr.congr ht),?_⟩
  · intro f g hf hg
    simp only [Function.comp_apply,hr.add hf hg,h.add (hr.nice hf) (hr.nice hg)]
  · intro b f hf
    simp only [Function.comp_apply,hr.scale b hf,h.scale b (hr.nice hf)]
  · intro a f ha hf d
    simp only [Function.comp_apply,hr.commute ha hf d,h.commute ha (hr.nice hf) d]

theorem iterate (h : Linear L) (n : ℕ) : Linear (L^[n]) := by
  induction n with
  | zero => exact identity
  | succ n ih => rw [Function.iterate_succ];exact ih.compose h

end Linear

def four (a : ℝ → ℝ) (f : Test) (p : State) :=
  shift both a f p - shift fst a f p - shift snd a f p + shift neither a f p

theorem four_linear (ha : Nice a) : Linear (four a) :=
  (((shift_linear (d:=both) rfl ha).minus (shift_linear (d:=fst) rfl ha)).minus
    (shift_linear (d:=snd) rfl ha)).plus (shift_linear (d:=neither) rfl ha)

theorem Linear.comm_four (h : Linear L) (ha : Nice a) (hf : Nice f) :
    L (four a f) = four a (L f) := by
  have hn := shift_nice ha hf
  unfold four
  rw [h.add (((hn both).sub (hn fst)).sub (hn snd)) (hn neither),
    h.sub ((hn both).sub (hn fst)) (hn snd),h.sub (hn both) (hn fst)]
  simp only [h.commute ha hf]

theorem transfer_eq {t : ℝ} (ht : 0 < t) (hf : Nice f) :
    transfer t f = four (active t) f := by
  funext p
  have h (d : State) := (shifted (nice_active ht) hf d p).integrable unit
  simp only [transfer,step,four,shift,move,mul_add,mul_sub]
  unfold move at h
  rw [integral_add (((h both).sub' (h fst)).sub' (h snd)) (h neither),
    integral_sub ((h both).sub' (h fst)) (h snd),integral_sub (h both) (h fst)]

end K3.Gram
end

/-! The first coordinate counts the total. On test functions
supported below one we may clip it outside [0,1]. This lets us
work with bounded functions throughout. -/
noncomputable section
open MeasureTheory Filter
namespace K3.Gram

def clock (p : State) := min 1 (max 0 p.1)
def moment (f : Test) (p : State) := clock p*f p
def divided (t : ℝ) (f : Test) (p : State) := (max t p.1)⁻¹*f p
def flat (t x : ℝ) := if t ≤ x ∧ x ≤ 1 then (1:ℝ) else 0

def primary (t : ℝ) := four (active t)
def mark (t : ℝ) := four (flat t)

variable {t : ℝ} {p d : State} {f g : Test}

theorem clock_eq (hp : 0 ≤ p.1) (hp' : p.1 ≤ 1) : clock p = p.1 := by
  rw [clock,max_eq_right hp,min_eq_right hp']

theorem moment_nice (hf : Nice f) : Nice (moment f) := by
  have h : Nice clock := by
    refine ⟨by unfold clock;fun_prop,1,zero_le_one,fun p => ?_⟩
    rw [clock,abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _
  exact h.mul hf

theorem divided_nice (ht : 0 < t) (hf : Nice f) : Nice (divided t f) := by
  have hv : Nice (fun p : State => (max t p.1)⁻¹) := by
    refine ⟨by fun_prop,t⁻¹,by positivity,fun p => ?_⟩
    rw [abs_inv,abs_of_pos (ht.trans_le (le_max_left _ _))]
    simpa only [one_div] using one_div_le_one_div_of_le ht (le_max_left t p.1)
  exact hv.mul hf

theorem divided_stops {c : ℝ} (h : Stops c f) : Stops c (divided t f) := by
  intro p hp
  rw [divided,h p hp,mul_zero]

theorem moment_divided (ht : 0 < t) (h : Stops 1 f) :
    Same t f (moment (divided t f)) := by
  intro p hp
  rw [moment,divided,max_eq_right hp]
  rcases le_total 1 p.1 with h1|h1
  · rw [h _ h1,mul_zero,mul_zero]
  · rw [clock_eq (ht.le.trans hp) h1,mul_inv_cancel_left₀ (ht.trans_le hp).ne']

theorem nice_flat (t : ℝ) : Nice (flat t) :=
  (Nice.constant 1).restrict measurableSet_Icc

theorem primary_linear (ht : 0 < t) : Linear (primary t) := four_linear (nice_active ht)
theorem mark_linear (t : ℝ) : Linear (mark t) := four_linear (nice_flat t)

theorem advances {a : ℝ → ℝ} (ha : ∀ x < t, a x = 0) {c : ℝ} (h : Same (c+t) f g) :
    Same c (four a f) (four a g) := by
  intro p hp
  have he (d : State) (hd : d.1 = 1) : shift d a f p = shift d a g p := by
    apply integral_congr_ae
    filter_upwards with x
    rcases lt_or_ge x t with h'|h'
    · rw [ha x h',zero_mul,zero_mul]
    · rw [h _ (show c+t ≤ (move d x p).1 by rw [move_fst hd]; exact add_le_add hp h')]
  rw [four,four,he both rfl,he fst rfl,he snd rfl,he neither rfl]

theorem mark_stops {c : ℝ} (h : Stops (c+t) f) : Stops c (mark t f) := by
  have he := advances (a:=flat t) (fun x h => ite_eq_right (fun hv => h.not_ge hv.1))
    (show Same (c+t) f 0 from h)
  change Same c (mark t f) (mark t 0) at he
  rw [(mark_linear t).zero] at he
  exact he

theorem multiply_shift (hd : d.1 = 1) (ht : 0 < t) (hf : Nice f) (h : Stops 1 f)
    (hp : 0 ≤ p.1) :
    shift d (active t) (moment f) p =
      moment (shift d (active t) f) p + shift d (flat t) f p := by
  rw [moment,shift,shift,shift,← integral_const_mul,
    ← integral_add (((shifted (nice_active ht) hf d p).integrable unit).const_mul _)
      ((shifted (nice_flat t) hf d p).integrable unit)]
  apply integral_congr_ae
  filter_upwards with x
  rw [moment,active,flat]
  split
  · next hx =>
    rcases le_total 1 (move d x p).1 with h1|h1
    · rw [h _ h1];ring
    · rw [move_fst hd] at h1
      have h0 := ht.trans_le hx.1
      rw [clock_eq (p:=move d x p) (by rw [move_fst hd];linarith) (by rw [move_fst hd];exact h1),
        clock_eq hp (by linarith),move_fst hd]
      field_simp
  · ring

theorem primary_moment (ht : 0 < t) (hf : Nice f) (h : Stops 1 f) (hp : 0 ≤ p.1) :
    primary t (moment f) p = moment (primary t f) p + mark t f p := by
  unfold primary mark four
  rw [multiply_shift (d:=both) rfl ht hf h hp,multiply_shift (d:=fst) rfl ht hf h hp,
    multiply_shift (d:=snd) rfl ht hf h hp,multiply_shift (d:=neither) rfl ht hf h hp]
  unfold moment
  ring

end K3.Gram
end

/-! Moving the total through n integrations marks one of the n
coordinates. The resulting factor n cancels the factorial. -/
noncomputable section
open Finset
namespace K3.Gram

variable {t : ℝ} {f : Test}

theorem primary_powers (ht : 0 < t) (hf : Nice f) (h : Stops 1 f) (n : ℕ) :
    Same 0 ((primary t)^[n+1] (moment f))
      (fun p => moment ((primary t)^[n+1] f) p +
        ((n+1:ℕ):ℝ) * (primary t)^[n] (mark t f) p) := by
  have hp := primary_linear ht
  induction n with
  | zero =>
    intro p h0
    simpa using primary_moment ht hf h h0
  | succ n ih =>
    have ht' := (hp.iterate (n+1)).nice hf
    have he := (hp.iterate (n+1)).stops h
    have hk := (hp.iterate n).nice ((mark_linear t).nice hf)
    intro p h0
    rw [Function.iterate_succ_apply' (primary t) (n+1),hp.congr ih p h0,
      hp.add (moment_nice ht') (hk.times _),hp.scale _ hk]
    dsimp only
    have hc := (hp.iterate (n+1)).comm_four (nice_flat t) hf
    change (primary t)^[n+1] (mark t f) = mark t ((primary t)^[n+1] f) at hc
    rw [primary_moment ht ht' he h0,← hc,← Function.iterate_succ_apply' (primary t) (n+1) f,
      ← Function.iterate_succ_apply' (primary t) n (mark t f)]
    simp only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one]
    ring

theorem exp_step (ht : 0 < t) (hf : Nice f) (h : Stops 1 f) (n : ℕ) :
    exponential (primary t) (n+1) f 0 =
      f 0 + exponential (primary t) n (mark t (divided t f)) 0 := by
  let g := divided t f
  have hg := divided_nice ht hf
  have h1 : Same 0 (primary t f) (primary t (moment g)) :=
    advances (t:=t) (fun _ h => ite_eq_right (fun hx => h.not_ge hx.1))
      (by rw [zero_add];exact moment_divided ht h)
  rw [exponential,exponential,sum_range_succ',add_comm]
  simp only [Function.iterate_zero, id_eq,Nat.factorial_zero,Nat.cast_one,div_one]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have h2 := ((primary_linear ht).iterate j).congr h1 0 le_rfl
  have h3 := primary_powers ht hg (divided_stops h) j 0 le_rfl
  change (primary t)^[j+1] f 0 = (primary t)^[j+1] (moment (divided t f)) 0 at h2
  rw [h2,h3]
  dsimp only
  rw [moment,clock,Prod.fst_zero,max_self,min_eq_right zero_le_one,
    zero_mul,zero_add,Nat.factorial_succ,Nat.cast_mul]
  exact mul_div_mul_left _ _ (by positivity)

theorem start_stops (i : ℕ) {c : ℝ} (h : 1 < c+t) : Stops c (start i t) := by
  intro p hp
  rw [start,ite_eq_right (by linarith)]

theorem quadratic_eq (i : ℕ) (ht : 0 < t) :
    quadratic i t = exponential (primary t) 12 (start i t) 0 := by
  rw [gram_exp i ht]
  have he (n : ℕ) : (transfer t)^[n] (start i t) = (primary t)^[n] (start i t) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      exact transfer_eq ht (((primary_linear ht).iterate n).nice (start_nice i t))
  simp only [exponential,he]

end K3.Gram
end

/-! A convolution is characterized on the required support by
its atom at zero and its first moment. The first moments of
independent convolutions add. -/
noncomputable section
namespace K3.Gram

structure Law (t : ℝ) (R J : Operator) : Prop where
  linear : Linear R
  smooth : Linear J
  commute : ∀ {L : Operator} {f : Test}, Linear L → Nice f → J (L f) = L (J f)
  atom : ∀ {f : Test}, Nice f → Stops t f → R f 0 = f 0
  rule : ∀ {f : Test}, Nice f → Stops 1 f →
    Same 0 (R (moment f)) (fun p => moment (R f) p + R (J f) p)

variable {R J S K : Operator} {t : ℝ} {f : Test}

theorem Law.compose (h : Law t R J) (g : Law t S K) :
    Law t (R ∘ S) (fun f p => J f p + K f p) := by
  refine ⟨h.linear.compose g.linear,h.smooth.plus g.smooth,?_,?_,?_⟩
  · intro L f hl hf
    rw [h.commute hl hf,g.commute hl hf,hl.add (h.smooth.nice hf) (g.smooth.nice hf)]
  · intro f hf ht
    rw [Function.comp_apply,h.atom (g.linear.nice hf) (g.linear.stops ht),g.atom hf ht]
  · intro f hf ht p hp
    have hn := g.linear.nice hf
    have hg := h.linear.congr (g.rule hf ht) p hp
    have he := h.rule hn (g.linear.stops ht) p hp
    rw [h.linear.add (moment_nice hn) (g.linear.nice (g.smooth.nice hf))] at hg
    dsimp only [Function.comp_apply] at hg he ⊢
    rw [hg,he,h.commute g.linear hf,
      g.linear.add (h.smooth.nice hf) (g.smooth.nice hf),
      h.linear.add (g.linear.nice (h.smooth.nice hf)) (g.linear.nice (g.smooth.nice hf))]
    ring

theorem Law.recover (h : Law t R J) (ht : 0 < t) (hf : Nice f) (h1 : Stops 1 f) :
    R f 0 = f 0 + R (J (divided t f)) 0 := by
  let g := divided t f
  have hg := divided_nice ht hf
  have hn := moment_nice hg
  have h0 : Stops t (fun p => f p - moment g p) := by
    intro p hp
    exact sub_eq_zero.mpr (moment_divided ht h1 p hp)
  have he := h.atom (hf.sub hn) h0
  have hv := h.rule hg (divided_stops h1) 0 le_rfl
  rw [h.linear.sub hf hn] at he
  simp only [moment,clock,Prod.fst_zero,max_self,min_eq_right zero_le_one,zero_mul,zero_add,sub_zero]
    at he hv
  linarith only [he,hv]

theorem Law.finite (h : Law t R (mark t)) (ht : 0 < t) (n : ℕ)
    (hf : Nice f) (h1 : Stops 1 f) (hn : Stops (((n:ℝ)+1)*t) f) :
    exponential (primary t) n f 0 = R f 0 := by
  induction n generalizing f with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul] at hn
    simp [exponential,h.atom hf hn]
  | succ n ih =>
    have hg := divided_nice ht hf
    have hm : Stops (((n:ℝ)+1)*t) (mark t (divided t f)) := by
      apply mark_stops
      rw [show ((n:ℝ)+1)*t+t=(((n+1:ℕ):ℝ)+1)*t by push_cast;ring]
      exact divided_stops hn
    rw [exp_step ht hf h1,h.recover ht hf h1,
      ih ((mark_linear t).nice hg) ((mark_linear t).stops (divided_stops h1)) hm]

theorem quadratic_law (h : Law t R (mark t)) (i : ℕ) (ht : 0.075 ≤ t) :
    quadratic i t = R (start i t) 0 := by
  have ht' : 0 < t := by linarith
  rw [quadratic_eq i ht']
  apply h.finite ht' _ (start_nice _ _) (start_stops _ (by linarith))
  exact start_stops i (by push_cast;linarith)

end K3.Gram
end

/-! The density of each of the four classes is determined by
a scalar integral equation with a positive delay. Iteration
stabilizes after finitely many steps on the unit interval. -/
noncomputable section
open Filter MeasureTheory
namespace K3.Gram

def boxcar (t a : ℝ) (x : ℝ) := a*flat t x

def past (t : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ y, f y*flat t (x-y) ∂unit

def update (t a : ℝ) (f : ℝ → ℝ) (x : ℝ) := active t x * (a*(1+past t f x))

structure DDE (t a : ℝ) (f : ℝ → ℝ) : Prop where
  nice : Nice f
  equation : f = update t a f

def density (t a : ℝ) := (update t a)^[14] 0

variable {t a : ℝ} {f g : ℝ → ℝ}

theorem boxcar_nice (t a : ℝ) : Nice (boxcar t a) := (nice_flat t).times a

theorem past_nice (t : ℝ) (hf : Nice f) : Nice (past t f) := by
  apply Nice.integrate
  exact (hf.comp measurable_snd).mul ((nice_flat t).comp (by fun_prop))

theorem update_nice (ht : 0 < t) (a : ℝ) (hf : Nice f) : Nice (update t a f) :=
  (nice_active ht).mul (((Nice.constant 1).add (past_nice t hf)).times a)

theorem advance {c : ℝ} (h : ∀ x < c, f x = g x) (t a : ℝ) :
    ∀ x < c+t, update t a f x = update t a g x := by
  intro x hx
  have he : past t f x = past t g x := by
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y < c
    · rw [h y hy]
    · rw [flat,ite_eq_right (show ¬(t ≤ x-y ∧ x-y ≤ 1) by
        intro ht;linarith only [ht.1,hx,hy]),mul_zero,mul_zero]
  rw [update,update,he]

theorem stable (t a : ℝ) (n : ℕ) :
    ∀ x < ((n:ℝ)+1)*t, (update t a)^[n] 0 x = (update t a)^[n+1] 0 x := by
  induction n with
  | zero =>
    intro x hx
    simp only [Nat.cast_zero,zero_add,one_mul] at hx
    rw [Function.iterate_zero_apply,Function.iterate_one,Pi.zero_apply,update,active,
      ite_eq_right (fun h => hx.not_ge h.1),zero_mul]
  | succ n ih =>
    rw [show (((n+1:ℕ):ℝ)+1)*t = ((n:ℝ)+1)*t+t by push_cast;ring]
    intro x hx
    rw [Function.iterate_succ_apply' _ n,Function.iterate_succ_apply' _ (n+1)]
    exact advance ih t a _ hx

theorem density_dde (ht : 0.075 ≤ t) (a : ℝ) : DDE t a (density t a) := by
  have hp : 0 < t := by linarith
  constructor
  · have h (n : ℕ) : Nice ((update t a)^[n] 0) := by
      induction n with
      | zero => exact Nice.constant 0
      | succ n ih => rw [Function.iterate_succ_apply'];exact update_nice hp a ih
    exact h 14
  · funext x
    by_cases hx : x ≤ 1
    · exact stable t a 14 x (by push_cast;linarith)
    · have h0 (g : ℝ → ℝ) : update t a g x = 0 := by simp [update,active,hx]
      unfold density
      rw [h0,show (update t a)^[14] 0 = update t a ((update t a)^[13] 0) from
        Function.iterate_succ_apply' _ 13 _,h0]

theorem DDE.off (h : DDE t a f) {x : ℝ} (hx : x ∉ Set.Icc t 1) : f x = 0 := by
  rw [Set.mem_Icc] at hx
  rw [h.equation,update,active,ite_eq_right hx,zero_mul]

theorem DDE.on (h : DDE t a f) (ht : 0 < t) {x : ℝ} (hx : x ∈ Set.Icc t 1) :
    x*f x = a*(1+past t f x) := by
  rw [Set.mem_Icc] at hx
  conv_lhs => rw [h.equation]
  rw [update,active,ite_eq_left hx,mul_inv_cancel_left₀ (ht.trans_le hx.1).ne']

theorem DDE.moment (h : DDE t a f) (ht : 0 < t) (x : ℝ) :
    x ∈ Set.Icc (0:ℝ) 1 →
    x*f x = boxcar t a x + ∫ y, f y*boxcar t a (x-y) ∂unit := by
  intro hx
  have he : (∫ y, f y*boxcar t a (x-y) ∂unit) = a*past t f x := by
    simp only [past,boxcar,mul_left_comm (f _) a,integral_const_mul]
  rw [he]
  rcases le_or_gt t x with h1|h1
  · rw [h.on ht ⟨h1,hx.2⟩,boxcar,flat,ite_eq_left ⟨h1,hx.2⟩];ring
  · have hz : past t f x = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [unit_mem] with y hy
      rw [flat,ite_eq_right (show ¬(t ≤ x-y ∧ x-y ≤ 1) by
        intro h;linarith only [h.1,h1,hy.1]),mul_zero,Pi.zero_apply]
    rw [h.off (fun hx => h1.not_ge hx.1),boxcar,flat,ite_eq_right (fun hx => h1.not_ge hx.1),hz]
    ring

end K3.Gram
end

/-! Fubini followed by one translation turns the scalar delay
equation into the first-moment law for a shift. -/
noncomputable section
open Filter MeasureTheory
namespace K3.Gram

variable {t a : ℝ} {q : ℝ → ℝ} {d p : State} {f : Test}

theorem shifted_integral (hd : d.1 = 1) (ht : 0 < t) (hp : 0 ≤ p.1)
    (h : Stops 1 f) (a : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    shift d (boxcar t a) f (move d y p) =
      ∫ x, boxcar t a (x-y)*f (move d x p) ∂unit := by
  have h1 (x : ℝ) (hx : x ∉ Set.Icc (0:ℝ) 1) :
      boxcar t a x = 0 := by
    rw [boxcar,flat,ite_eq_right (fun h => hx ⟨ht.le.trans h.1,h.2⟩),mul_zero]
  have h2 (x : ℝ) (hx : x ∉ Set.Icc (0:ℝ) 1) :
      boxcar t a (x-y)*f (move d x p) = 0 := by
    rcases lt_or_ge x 0 with h0|h0
    · rw [h1 _ (fun h => by linarith only [hy.1,h.1,h0]),zero_mul]
    · rw [h _ (show 1 ≤ (move d x p).1 by
        rw [move_fst hd]
        exact (le_of_not_ge (fun hu => hx ⟨h0,hu⟩)).trans (le_add_of_nonneg_left hp)),mul_zero]
  rw [shift,unit,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [h1 x hx,zero_mul]),setIntegral_eq_integral_of_forall_compl_eq_zero h2,
    ← integral_add_right_eq_self (fun x => boxcar t a (x-y)*f (move d x p)) y]
  congr 1
  funext x
  rw [add_sub_cancel_right,move,move,move,add_comm x y,add_smul,add_assoc]

theorem shift_product (hd : d.1 = 1) (ht : 0 < t) (hp : 0 ≤ p.1)
    (hq : Nice q) (hf : Nice f) (h : Stops 1 f) (a : ℝ) :
    shift d q (shift d (boxcar t a) f) p =
      ∫ x, (∫ y, q y*boxcar t a (x-y) ∂unit) * f (move d x p) ∂unit := by
  let F := fun y x : ℝ => q y*boxcar t a (x-y)*f (move d x p)
  have hn : Nice (Function.uncurry F) :=
    ((hq.comp measurable_fst).mul ((boxcar_nice t a).comp (by fun_prop))).mul
      (hf.comp (by unfold move; fun_prop))
  have hi := integral_integral_swap (f:=F) (hn.integrable (unit.prod unit))
  suffices he : shift d q (shift d (boxcar t a) f) p = ∫ y, ∫ x, F y x ∂unit ∂unit by
    rw [he,hi]
    simp only [F,integral_mul_const]
  apply integral_congr_ae
  filter_upwards [unit_mem] with y hy
  rw [shifted_integral hd ht hp h _ hy,← integral_const_mul]
  congr 1
  funext x
  exact (mul_assoc _ _ _).symm

theorem cmul (hd : d.1 = 1) (hp : 0 ≤ p.1) (hf : Nice f) (h : Stops 1 f)
    (hq : Nice q) :
    shift d q (moment f) p = clock p*shift d q f p +
      ∫ x, x*q x*f (move d x p) ∂unit := by
  have h0 : Integrable (fun x => x*q x*f (move d x p)) unit := by
    have hc : Nice (fun x : ℝ => min 1 (max 0 x)) := by
      refine ⟨by fun_prop,1,zero_le_one,fun x => ?_⟩
      rw [abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
      exact min_le_left _ _
    refine (((hc.mul hq).mul (hf.comp
      (show Measurable (fun x => move d x p) by unfold move;fun_prop))).integrable unit).congr ?_
    filter_upwards [unit_mem] with x hx
    rw [max_eq_right hx.1,min_eq_right hx.2]
  rw [shift,shift,← integral_const_mul,
    ← integral_add (((shifted hq hf d p).integrable unit).const_mul _) h0]
  apply integral_congr_ae
  filter_upwards [unit_mem] with x hx
  rw [moment]
  rcases le_total 1 (move d x p).1 with hv|hv
  · rw [h _ hv];ring
  rw [move_fst hd] at hv
  rw [clock_eq (p:=move d x p) (by rw [move_fst hd]; exact add_nonneg hp hx.1)
    (by rw [move_fst hd];exact hv),clock_eq hp (by linarith only [hv,hx.1]),move_fst hd]
  ring

end K3.Gram
end

noncomputable section
open Filter MeasureTheory
namespace K3.Gram

def lift (d : State) (q : ℝ → ℝ) (f : Test) (p : State) :=
  f p + shift d q f p

variable {t a : ℝ} {q : ℝ → ℝ} {d p : State} {f : Test}

theorem past_box_nice (hq : Nice q) (t a : ℝ) :
    Nice (fun x => ∫ y, q y*boxcar t a (x-y) ∂unit) := by
  apply Nice.integrate
  exact (hq.comp measurable_snd).mul ((boxcar_nice t a).comp (by fun_prop))

theorem DDE.integral (hq : DDE t a q) (hd : d.1 = 1) (ht : 0 < t) (hp : 0 ≤ p.1)
    (hf : Nice f) (h : Stops 1 f) :
    (∫ x, x*q x*f (move d x p) ∂unit) = lift d q (shift d (boxcar t a) f) p := by
  rw [lift,shift_product hd ht hp hq.nice hf h,shift,
    ← integral_add ((shifted (boxcar_nice _ _) hf d p).integrable unit)
      ((shifted (past_box_nice hq.nice _ _) hf d p).integrable unit)]
  apply integral_congr_ae
  filter_upwards [unit_mem] with x hx
  rw [hq.moment ht _ hx,add_mul]

theorem DDE.law (hq : DDE t a q) (hd : d.1 = 1) (ht : 0 < t) :
    Law t (lift d q) (shift d (boxcar t a)) := by
  refine ⟨Linear.identity.plus (shift_linear hd hq.nice),
    shift_linear hd (boxcar_nice t a),?_,?_,?_⟩
  · exact fun hl hf => (hl.commute (boxcar_nice _ _) hf d).symm
  · intro f _ hf
    rw [lift,add_eq_left]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    rcases le_or_gt t x with hx|hx
    · rw [hf _ (show t ≤ (move d x 0).1 by simpa [move_fst hd]),mul_zero,Pi.zero_apply]
    · rw [hq.off (fun h => hx.not_ge h.1),zero_mul,Pi.zero_apply]
  · intro f hf hv p hp
    rw [lift,cmul hd hp hf hv hq.nice,hq.integral hd ht hp hf hv]
    simp only [lift,Gram.moment]
    ring

def product (t : ℝ) : Operator :=
  lift both (density t 1) ∘ lift fst (density t (-1)) ∘
    lift snd (density t (-1)) ∘ lift neither (density t 1)

theorem product_law (ht : 0.075 ≤ t) : Law t (product t) (mark t) := by
  have h0 : 0 < t := by linarith
  have h1 := (density_dde ht 1).law (d:=both) rfl h0
  have h2 := (density_dde ht (-1)).law (d:=fst) rfl h0
  have h3 := (density_dde ht (-1)).law (d:=snd) rfl h0
  have h4 := (density_dde ht 1).law (d:=neither) rfl h0
  have he : mark t = fun f p => shift both (boxcar t 1) f p +
      (shift fst (boxcar t (-1)) f p + (shift snd (boxcar t (-1)) f p +
        shift neither (boxcar t 1) f p)) := by
    funext f p
    simp only [mark,four,shift,boxcar,one_mul,neg_mul,integral_neg]
    ring
  rw [he]
  exact h1.compose (h2.compose (h3.compose h4))

def gram (i : ℕ) (t : ℝ) := product t (start i t) 0

theorem gram_formula {i : ℕ} (hi : i < 104) (ht : 0.075 ≤ t) (ht' : t ≤ 1) :
    mean i t = 1 - 2*cStar i 0 + gram i t := by
  rw [gram_mean hi (by linarith : 0 < t) ht',quadratic_law (product_law ht) _ ht,gram]

end K3.Gram
end

/-! A tip fixes the last nonzero coordinate by subtraction.
An atom corresponds to skipping a coordinate completely. -/
noncomputable section
open Filter MeasureTheory
namespace K3.Gram

def tip (d : State) (q : ℝ → ℝ) (f : Test) (p : State) :=
  q (1-p.1)*f (move d (1-p.1) p)

def short (q : ℝ → ℝ) := ∀ x, x ∉ Set.Icc (0:ℝ) 1 → q x = 0

def weighted (q : ℝ → ℝ) (x : ℝ) := x*q x

variable {t a : ℝ} {p d e : State} {f : Test} {q w : ℝ → ℝ}

theorem DDE.short (h : DDE t a q) (ht : 0 < t) : Gram.short q :=
  fun _ hx => h.off (fun h => hx ⟨ht.le.trans h.1,h.2⟩)

theorem weighted_short (h : short q) : short (weighted q) := by
  intro x hx
  rw [weighted,h x hx,mul_zero]

theorem weighted_nice (h : Nice q) (hs : short q) : Nice (weighted q) := by
  obtain ⟨b,hb,hf⟩ := h.bound
  refine ⟨measurable_id.mul h.meas,b,hb,fun x => ?_⟩
  rw [weighted]
  by_cases hx : x ∈ Set.Icc (0:ℝ) 1
  · rw [abs_mul,abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans (hf x)
  · rw [hs x hx,mul_zero,abs_zero];exact hb

theorem tip_nice (hq : Nice q) (hf : Nice f) (d : State) : Nice (tip d q f) :=
  (hq.comp (by fun_prop)).mul (hf.comp (by unfold move;fun_prop))

theorem tip_exchange (hd : d.1 = 1) (he : e.1 = 1) (hq : short q) (hw : short w)
    (f : Test) : shift d q (tip e w f) = shift e w (tip d q f) := by
  funext p
  rw [shift,shift,unit,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hq x hx,zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hw x hx,zero_mul]),
    ← integral_sub_left_eq_self (fun x => w x * tip d q f (move e x p)) volume (1-p.1)]
  congr 1
  funext x
  rw [tip,tip,move_fst hd,move_fst he,
    show 1-(p.1+(1-p.1-x)) = x by ring,show 1-(p.1+x)=1-p.1-x by ring]
  rw [move,move,move,move,add_right_comm p,mul_left_comm]

theorem combine_tip (h : DDE t a q) (ht : 0 < t) (hd : d.1 = 1)
    (hp : 0 ≤ p.1) (f : Test) :
    lift d q (tip d (boxcar t a) f) p = tip d (weighted q) f p := by
  have he (x : ℝ) :
      move d (1-(move d x p).1) (move d x p) = move d (1-p.1) p := by
    rw [move_fst hd,move,move,move,add_assoc,← add_smul,show x+(1-(p.1+x))=1-p.1 by ring]
  have hm : (1-p.1)*q (1-p.1) =
      boxcar t a (1-p.1) + ∫ y, q y * boxcar t a (1-p.1-y) ∂unit := by
    rcases le_or_gt p.1 1 with h0|h0
    · exact h.moment ht _ ⟨by linarith,by linarith⟩
    · have h1 (x : ℝ) (hx : x < 0) : boxcar t a x = 0 := by
        rw [boxcar,flat,ite_eq_right (fun h => (ht.trans_le h.1).not_gt hx),mul_zero]
      rw [h.off (fun h => by linarith [h.1]),h1 (1-p.1) (by linarith),mul_zero,zero_add]
      symm
      apply integral_eq_zero_of_ae
      filter_upwards [unit_mem] with y hy
      rw [h1 _ (by linarith only [hy.1,h0]),mul_zero,Pi.zero_apply]
  rw [lift,shift,tip,tip,weighted,hm,add_mul,← integral_mul_const]
  congr 1
  congr 1
  funext x
  rw [tip,he,move_fst hd,show 1-(p.1+x)=1-p.1-x by ring,mul_assoc]

end K3.Gram
end

/-! A family records a product of the measures and the integral
on a section. The tip identity chooses its last positive coordinate.
The marked identity sums the possible choices of the marked factor. -/
noncomputable section
open MeasureTheory Filter
namespace K3.Gram

structure Family (f : Test) (L : Operator) (B T : Test) : Prop where
  linear : Linear L
  base : Nice B
  nice : Nice T
  extra : ∀ {d : State} {q : ℝ → ℝ}, d.1 = 1 → Nice q → short q →
    L (tip d q f) = fun p => tip d q f p + shift d q T p
  marked : ∀ p : State, 0 ≤ p.1 → L B p = (1-p.1)*T p

variable {t a : ℝ} {d e p : State} {f g B T : Test} {q w : ℝ → ℝ} {L : Operator}

theorem lift_linear (hd : d.1 = 1) (hq : Nice q) : Linear (lift d q) :=
  Linear.identity.plus (shift_linear hd hq)

theorem extra_shift (hd : d.1 = 1) (he : e.1 = 1) (hq : Nice q)
    (hw : Nice w) (hs : short q) (ht : short w) (hf : Nice f) (hg : Nice g) :
    lift d q (fun p => tip e w f p + shift e w g p) =
      fun p => tip e w f p + shift e w (fun p => tip d q f p + lift d q g p) p := by
  have hl := lift_linear hd hq
  rw [hl.add (tip_nice hw hf _) (shift_nice hw hg _),hl.commute hw hg,
    (shift_linear he hw).add (tip_nice hq hf _) (hl.nice hg)]
  funext x
  dsimp only
  rw [lift,tip_exchange hd he hs ht,add_assoc]

theorem balance (hd : d.1 = 1) (hp : 0 ≤ p.1) (hq : Nice q) (hs : short q)
    (hf : Nice f) (hg : Nice g)
    (he : ∀ p : State, 0 ≤ p.1 → f p = (1-p.1)*g p) :
    lift d q f p + shift d (weighted q) g p = (1-p.1)*lift d q g p := by
  rw [lift,lift,mul_add,he p hp,add_assoc]
  congr 1
  rw [shift,shift,shift,← integral_add ((shifted hq hf d p).integrable unit)
    ((shifted (weighted_nice hq hs) hg d p).integrable unit),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [unit_mem] with x hx
  rw [he _ (show 0 ≤ (move d x p).1 by rw [move_fst hd];exact add_nonneg hp hx.1),
    move_fst hd,weighted]
  ring

theorem Family.empty (f : Test) : Family f id 0 0 := by
  refine ⟨Linear.identity,Nice.constant 0,Nice.constant 0,?_,?_⟩
  · intro d q _ _ _
    simp [shift]
  · intro p _
    simp

theorem Family.extend (H : Family f L B T) (hf : Nice f)
    (hd : d.1 = 1) (ht : 0 < t) (hq : DDE t a q) :
    Family f (lift d q ∘ L)
      (fun p => tip d (boxcar t a) f p + B p)
      (fun p => tip d q f p + lift d q T p) := by
  have hl := lift_linear hd hq.nice
  have hv := tip_nice (boxcar_nice t a) hf d
  have hs := hq.short ht
  refine ⟨hl.compose H.linear,hv.add H.base,(tip_nice hq.nice hf _).add (hl.nice H.nice),?_,?_⟩
  · intro e w he hw hw'
    rw [Function.comp_apply,H.extra he hw hw']
    exact extra_shift hd he hq.nice hw hs hw' hf H.nice
  · intro p hp
    have he : lift d q (L (tip d (boxcar t a) f)) p =
        tip d (weighted q) f p + shift d (weighted q) T p := by
      let v := tip d (boxcar t a) f
      have eq : L (lift d q v) = lift d q (L v) := by
        unfold lift
        rw [H.linear.add hv (shift_nice hq.nice hv d),H.linear.commute hq.nice hv]
      have hj : Same 0 (lift d q v) (tip d (weighted q) f) :=
        fun _ h => combine_tip hq ht hd h f
      exact (congrFun eq.symm p).trans ((H.linear.congr hj p hp).trans
        (congrFun (H.extra hd (weighted_nice hq.nice hs) (weighted_short hs)) p))
    rw [Function.comp_apply,H.linear.add hv H.base,hl.add (H.linear.nice hv) (H.linear.nice H.base)]
    dsimp only
    have hb := balance hd hp hq.nice hs (H.linear.nice H.base) H.nice H.marked
    rw [he,tip,weighted]
    unfold tip at *
    linarith only [hb]

end K3.Gram
end

/-! The four classes in Appendix C, in the order s,x,y,z.
The rightmost positive coordinate is determined by the other
three. A lift is the sum of the atom and the density. -/
noncomputable section
open MeasureTheory
namespace K3.Gram

def scorePair (i : ℕ) (p : State) := cStar i p.2.1 * cStar i p.2.2

def endSum (t : ℝ) (f : Test) (p : State) :=
  tip both (boxcar t 1) f p + (tip fst (boxcar t (-1)) f p +
    (tip snd (boxcar t (-1)) f p + tip neither (boxcar t 1) f p))

def sectionSum (P M : ℝ → ℝ) (f : Test) (p : State) :=
  tip both P f p + lift both P (fun z =>
    tip fst M f z + lift fst M (fun y =>
      tip snd M f y + lift snd M (tip neither P f) y) z) p

theorem score_nice (i : ℕ) : Nice (scorePair i) :=
  ((nice_c i).comp (by fun_prop)).mul ((nice_c i).comp (by fun_prop))

theorem start_eq (i : ℕ) (t : ℝ) : Same 0 (start i t) (endSum t (scorePair i)) := by
  intro p hp
  have he : 1-p.1 ≤ 1 := sub_le_self _ hp
  simp only [start,endSum,tip,boxcar,flat,he,and_true,scorePair,move,both,fst,snd,neither,
    Prod.snd_add,Prod.fst_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,mul_one,add_zero]
  split <;> ring

theorem section_family {t : ℝ} (ht : 0.075 ≤ t) {f : Test} (hf : Nice f) :
    Family f (product t) (endSum t f) (sectionSum (density t 1) (density t (-1)) f) := by
  have hp : 0 < t := by linarith
  have h1 := (Family.empty f).extend hf (d:=neither) rfl hp (density_dde ht 1)
  have h2 := h1.extend hf (d:=snd) rfl hp (density_dde ht (-1))
  have h3 := h2.extend hf (d:=fst) rfl hp (density_dde ht (-1))
  have h4 := h3.extend hf (d:=both) rfl hp (density_dde ht 1)
  have he := (lift_linear (d:=neither) rfl (density_dde ht 1).nice).zero
  simp only [he,Pi.zero_apply,add_zero,Function.comp_id] at h4
  exact h4

def J (i : ℕ) (t : ℝ) := sectionSum (density t 1) (density t (-1)) (scorePair i) 0

theorem four_classes {t : ℝ} {i : ℕ} (hi : i < 104) (ht : 0.075 ≤ t) (ht' : t ≤ 1) :
    mean i t = 1 - 2*cStar i 0 + J i t := by
  have h := section_family ht (score_nice i)
  have he := (h.linear.congr (start_eq i t) 0 le_rfl).trans (h.marked _ le_rfl)
  rw [Prod.fst_zero,sub_zero,one_mul] at he
  rw [gram_formula hi ht ht',gram,he,J]

end K3.Gram
end

/-! The two numerical inequalities are now on sections of at
most three dimensions, defined entirely by the delay equation. -/
noncomputable section
namespace K3.Gram

def D (i : ℕ) (t : ℝ) := 1 - 2*cStar i 0 + J i t

def Quadrature (i : ℕ) : Prop :=
  D i (meshT i) ≤ scoreD i ∧
    (mixing i)⁻¹*D i (meshT i) - ((mixing i)⁻¹-1)*D i meshY ≤ scoreG i

theorem section_bounds {i : ℕ} (hi : i < 104) (h : Quadrature i) : SectionBounds i := by
  have ht := (t_range hi).1
  have hu := (t_range hi).2.trans (show (0.3325:ℝ) ≤ 1 by norm_num)
  have hv : 0.075 ≤ meshY := by rw [y_exact];norm_num
  have hw : meshY ≤ 1 := by rw [y_exact];norm_num
  rw [SectionBounds,original_mean hi,complement_mean hi,four_classes hi ht hu,four_classes hi hv hw]
  exact h

end K3.Gram
end
