import K3.LocalFactors.OrderTest

/-! Each leaf is a finite check. Neighboring intervals are joined
by transitivity of the implications for the two running bounds.
The search proposes data. All tests use kernel reduction. -/
namespace K3.Tail
open Lean

scoped syntax "check_blocks% " num num : term

scoped macro_rules
  | `(check_blocks% $a:num $k:num) => do
    let rec makeProof (i : ℕ) : ℕ → MacroM (TSyntax `term)
      | 0 => do
        let j := Syntax.mkNumLit (toString i)
        `(one (i:=$j) ⟨eval% proposal (lo $j+1) length, by decide +kernel⟩)
      | n+1 => do
        let l ← makeProof i n
        let r ← makeProof (i+2^n) n
        `(join $l $r)
    makeProof a.getNat k.getNat

end K3.Tail
