import K3.Data.OrderData
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Eval

/-! The order of two is certified by the prime factors of the
candidate exponent. Splitting the exponent keeps powers small. -/
namespace K3.Tail

def orderPower (p k : ℕ) : ℕ :=
  (((2^(k/1024)%p)^1024 %p) * (2^(k%1024)))%p

def fixed : ℕ := eval% Nat.factorial 5800

def primeTest (p : ℕ) :=
  2 ≤ p && Nat.gcd p (if 50000 < p then fixed else (min 223 (p-1)).factorial) == 1

abbrev Record := ℕ × List ℕ

def checkOrder (e : Record) :=
  let p := e.1
  let k := e.2.prod
  50000 < p && 0 < k && orderPower p k == 1 &&
    e.2.all (fun q => q ≤ 33610000 && primeTest q && orderPower p (k/q) != 1)

/-! Candidates are packed in groups of 32 to limit the size of the
proof terms. Only the decoded numbers enter the arithmetic tests. -/
def make (p : ℕ) : Record :=
  let k := (p-1).primeFactorsList.foldl
    (fun e q => if e%q==0 && orderPower p (e/q)==1 then e/q else e) (p-1)
  (p,k.primeFactorsList)

def pool (a n : ℕ) : List Record := Id.run do
  let mut out := []
  for i in [a:a+n] do
    if Nat.gcd i fixed == 1 then
      out := make i :: out
  return out.reverse

end K3.Tail

namespace K3.Tail

def pack (e : Record) :=
  let digits := e.2.foldr (fun q acc =>
    let k := q.log2
    (((acc <<< k) + (q % 2^k)) <<< 5) + k) 0
  (digits <<< 26) + e.1

def decode : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, x =>
    let k := x%32
    if k==0 then [] else (2^k + ((x >>> 5)%2^k)) :: decode n (x >>> (5+k))

def unpack (x : ℕ) : Record := (x%2^26, decode 26 (x >>> 26))

def bundle (es : List Record) : ℕ :=
  es.foldr (fun e acc => (acc <<< 192) + pack e) 0

def unbundle : ℕ → ℕ → List Record
  | 0, _ => []
  | n+1, x => if x==0 then [] else unpack (x % 2^192) :: unbundle n (x >>> 192)

def proposal (a n : ℕ) := ((pool a n).toChunks 32).map bundle

def data (l : List ℕ) := l.flatMap (unbundle 32)

end K3.Tail

namespace K3.Tail

def length : ℕ := 16384
def lo (i : ℕ) := 50000 + length*i
def units : ℕ := 100000000000000

def roundUp (n d : ℕ) := (n + (d-1)) / d

def mark (a q : ℕ) : ℕ :=
  ((2^(q*(length/q+2))-1) / (2^q-1)) >>> (a%q)

set_option maxRecDepth 24576 in
def divisors : List ℕ := eval% (List.range 5801).filter primeTest

def struck (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | q::qs =>
    let rest := struck a qs
    if 2 ≤ q && q ≤ 5800 then mark a q ||| rest else rest

def found (a : ℕ) : List Record → ℕ
  | [] => 0
  | e::es =>
    let rest := found a es
    if a ≤ e.1 then 2^(e.1-a) ||| rest else rest

def cover (a : ℕ) (l : List Record) :=
  (struck a divisors ||| found a l) % 2^length == 2^length-1

def update (K p : ℕ) := K + roundUp K (p-1)

def advance : List Record → ℕ → ℕ
  | [], K => K
  | e::es, K => advance es (update K e.1)

def invoice (K : ℕ) : List Record → ℕ
  | [] => 0
  | e::es => roundUp K ((e.1-1)*e.2.prod) + invoice K es

def verify (i : ℕ) (l : List Record) :=
  l.all checkOrder && cover (lo i+1) l &&
    advance l (cap i) ≤ cap (i+1) &&
    cost i + invoice (cap (i+1)) l ≤ cost (i+1)

def Checked (i : ℕ) : Prop := ∃ xs : List ℕ, verify i (data xs) = true

def Span (a b : ℕ) : Prop := ∀ i, a ≤ i → i < b → Checked i

theorem one {i : ℕ} (h : Checked i) : Span i (i+1) :=
  fun j hj hj' => (show j = i by omega).symm ▸ h

theorem join {a b c : ℕ} (h : Span a b) (g : Span b c) : Span a c :=
  fun i hi hi' => if he : i < b then h i hi he else g i (by omega) hi'

end K3.Tail
