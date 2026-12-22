import K3.LargeValues.PressureCertificate

/-! For each tilt the 21 exact Taylor numerators are checked
once. A balanced tree joins the independent direction tests. -/
namespace K3.Mask.Exact
open Lean

scoped syntax "check_slopes% " num num : term

scoped macro_rules
  | `(check_slopes% $lo:num $len:num) => do
    let rec columns (k : TSyntax `num) (i : ℕ) : ℕ → MacroM (TSyntax `term)
      | 0 => Macro.throwError "empty batch"
      | 1 => do
        let j := Syntax.mkNumLit (toString i)
        `(five (k:=$k) (l:=$j) (eval% propose $k $j) (by decide +kernel))
      | n+2 => do
        let a := (n+2)/2
        let l ← columns k i a
        let r ← columns k (i+5*a) (n+2-a)
        let m := Syntax.mkNumLit (toString (i+5*a))
        `(append (m:=$m) $l $r)
    let rec slopes (i : ℕ) : ℕ → MacroM (TSyntax `term)
      | 0 => Macro.throwError "empty range"
      | 1 => do
        let k := Syntax.mkNumLit (toString i)
        let p ← columns k 0 13
        `(single (k:=$k) ⟨eval% coefficientTable $k, by decide +kernel, $p⟩)
      | n+2 => do
        let a := (n+2)/2
        let l ← slopes i a
        let r ← slopes (i+a) (n+2-a)
        let m := Syntax.mkNumLit (toString (i+a))
        `(join (m:=$m) $l $r)
    slopes lo.getNat len.getNat

end K3.Mask.Exact
