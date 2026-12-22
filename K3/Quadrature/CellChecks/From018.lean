import K3.Quadrature.CellChecks.Rule

namespace K3.Gram.Grid

set_option maxRecDepth 50000
set_option maxHeartbeats 800000000

private theorem row018 : Approved 18 19 := cells% 18
private theorem row019 : Approved 19 20 := cells% 19
private theorem row020 : Approved 20 21 := cells% 20
private theorem row021 : Approved 21 22 := cells% 21
private theorem row022 : Approved 22 23 := cells% 22
private theorem row023 : Approved 23 24 := cells% 23

theorem cells_18_24 : Approved 18 24 :=
  (combine_bounds
    (combine_bounds row018 (combine_bounds row019 row020))
    (combine_bounds row021 (combine_bounds row022 row023)))

end K3.Gram.Grid
