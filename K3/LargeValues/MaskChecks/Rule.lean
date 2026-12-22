import K3.LargeValues.MaskTests

/-! Join the 104 rows. Each leaf checks five direction records
by kernel reduction. -/
namespace K3.Mask.Exact
open Lean

scoped syntax "check_masks% " num : term

scoped macro_rules
  | `(check_masks% $lo:num) => do
    let rec build (i : ℕ) : ℕ → MacroM (TSyntax `term)
      | 0 => Macro.throwError "empty mask batch"
      | 1 => do
        let j := Syntax.mkNumLit (toString i)
        `(range_ok (l:=$j) (by decide +kernel))
      | n+2 => do
        let a := (n+2)/2
        let l ← build i a
        let r ← build (i+5*a) (n+2-a)
        let m := Syntax.mkNumLit (toString (i+5*a))
        `(join_board (m:=$m) $l $r)
    build lo.getNat 13

end K3.Mask.Exact
