import K3.LocalFactors.GridCertificate

/-! # Construction and validation of the 21 grid chains -/

section
/-! A deterministic search for the integer rows. Only its output
is used as a witness. The proof checks rowTest on the resulting
numerals, so neither the search nor its termination bound is an input. -/
namespace K3.Seed.Search

def up (n d : ℕ) := (n+d-1)/d

def width (I k : ℕ) :=
  let g := Nat.gcd 24 k
  up (256*g*cap I g) (k*I)

def entries := sieveList 50000

def groups (I : ℕ) : List (ℕ × List Entry) := Id.run do
  let pairs := entries.map fun e => (width I e.2.1,e)
  let ordered := pairs.mergeSort (fun (l,p) (r,q) =>
    l < r || (l == r && q.1 ≤ p.1))
  let mut result := []
  let mut part := []
  let mut size := 0
  let mut last := 0
  for (l,e) in ordered do
    let b := reciprocal e.1
    if !part.isEmpty && (last != l || size+b > units/100) then
      result := (last,part) :: result
      part := []
      size := 0
    part := e :: part
    last := l
    size := size+b
  return ((last,part)::result).reverse

def raise (v : Array ℕ) : Array ℕ := Id.run do
  let mut w := v.set! 255 (max v[255]! v[256]!)
  for i in [:255] do
    let j := 254-i
    w := w.set! j (max w[j]! (2*w[j+1]! - w[j+2]!))
  return w

def encode (v : Array ℕ) : ℕ := v.foldr (fun a n => (n <<< 56) + a) 0

def terminal (I : ℕ) : Array ℕ := raise <| (Array.range 257).map fun j =>
  up (units*units) (3465*(units/100000)+9639*(units/1000)*I*j/(24*256))

def delta (v : Array ℕ) (l j : ℕ) := v[j-l]! - v[j]!

def err (v : Array ℕ) (l j : ℕ) :=
  let d := delta v l j
  max (if l ≤ j && j < 256 then d-delta v l (j+1) else 0)
      (if l < j then delta v l (j-1)-d else 0)

def next (v : Array ℕ) (l b : ℕ) (multi : Bool) : Array ℕ := Id.run do
  let mut w := raise <| (Array.range 257).map fun j =>
    v[j]! + up (b*(4*max j l*delta v l j+err v l j)) (4*units*l)
  if multi then
    for _ in [:10] do
      let old := w
      for j in [:257] do
        let c := 4*b*max j l
        let n := 4*l*units*v[j]! + c*w[j-l]! + b*err old l j
        w := w.set! j (max w[j]! (up n (4*units*l+c)))
      if old == w then break
      w := raise w
  return w

def witness (I : ℕ) : Witness := Id.run do
  let v := terminal I
  let mut u := v
  let mut out := []
  for (l,ps) in groups I do
    u := next u l (mass ps) (ps.length > 1)
    out := (l,encode u,ps) :: out
  return (encode v,out.reverse)

end K3.Seed.Search
end

section
/-! The computed numerals are witnesses only. Each product,
order, row and payment is checked independently in the kernel. -/
namespace K3.Seed

set_option maxRecDepth 24576
set_option maxHeartbeats 150000000

def ProvenRow (I : ℕ) : Prop :=
  ∃ z, Chain 256 24 I base (cap I) initial z ∧ z (start 256 I) ≤ (upper I:ℝ)/units

end K3.Seed
end
