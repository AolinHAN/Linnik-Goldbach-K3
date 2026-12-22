import K3.Quadrature.Cubature

/-! Each bound is derived from integer cubature. The smaller
dimensions are checked directly. In the other dimension each
block verifies four of the 96 subtotals. -/
namespace K3.Gram.Grid
open Lean

scoped syntax "cells% " num : term

scoped macro_rules
  | `(cells% $i:num) => do
    let rec block (start : ℕ) : ℕ → MacroM (TSyntax `term)
      | 0 => Macro.throwError "empty block"
      | 1 => do
        let l := Syntax.mkNumLit (toString start)
        `(chunk_ok (l:=$l) (by decide +kernel))
      | n+2 => do
        let a := (n+2)/2
        let h ← block start a
        let g ← block (start+4*a) (n+2-a)
        let m := Syntax.mkNumLit (toString (start+4*a))
        `(checked_union (m:=$m) $h $g)
    if i.getNat < 26 then
      let h ← block 0 24
      let g ← block 0 24
      `(at_index (i:=$i) (mixed (c:=eval% proposeHigh $i $i)
        (z:=eval% proposeHigh $i 31) $h $g (by decide +kernel)))
    else if i.getNat < 70 then
      let h ← block 0 24
      `(at_index (i:=$i) (own (c:=eval% proposeHigh $i $i) $h
        (by decide +kernel) (by decide +kernel)))
    else
      `(at_index (i:=$i) (by decide +kernel))

end K3.Gram.Grid
