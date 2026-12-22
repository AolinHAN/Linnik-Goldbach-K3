import K3.Quadrature.CellChecks.Rule

namespace K3.Gram.Grid

set_option maxRecDepth 50000
set_option maxHeartbeats 800000000

private theorem row006 : Approved 6 7 := cells% 6
private theorem row007 : Approved 7 8 := cells% 7
private theorem row008 : Approved 8 9 := cells% 8
private theorem row009 : Approved 9 10 := cells% 9
private theorem row010 : Approved 10 11 := cells% 10
private theorem row011 : Approved 11 12 := cells% 11

theorem cells_6_12 : Approved 6 12 :=
  (combine_bounds
    (combine_bounds row006 (combine_bounds row007 row008))
    (combine_bounds row009 (combine_bounds row010 row011)))

end K3.Gram.Grid
