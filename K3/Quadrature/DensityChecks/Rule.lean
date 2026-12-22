import K3.Quadrature.Density

/-! Each proof certifies both profiles on the full mesh. -/
namespace K3.Gram.Grid

scoped syntax "verify_pair% " num : term
scoped macro_rules
  | `(verify_pair% $i:num) =>
    `(at_row (validate (i:=$i) (by decide) (by decide +kernel) (by decide +kernel)))

end K3.Gram.Grid
