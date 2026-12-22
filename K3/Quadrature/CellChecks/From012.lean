import K3.Quadrature.CellChecks.Rule

namespace K3.Gram.Grid

set_option maxRecDepth 50000
set_option maxHeartbeats 800000000

private theorem row012 : Approved 12 13 := cells% 12
private theorem row013 : Approved 13 14 := cells% 13
private theorem row014 : Approved 14 15 := cells% 14
private theorem row015 : Approved 15 16 := cells% 15
private theorem row016 : Approved 16 17 := cells% 16
private theorem row017 : Approved 17 18 := cells% 17

theorem cells_12_18 : Approved 12 18 :=
  (combine_bounds
    (combine_bounds row012 (combine_bounds row013 row014))
    (combine_bounds row015 (combine_bounds row016 row017)))

end K3.Gram.Grid
