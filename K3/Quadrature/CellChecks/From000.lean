import K3.Quadrature.CellChecks.Rule

namespace K3.Gram.Grid

set_option maxRecDepth 50000
set_option maxHeartbeats 800000000

private theorem row000 : Approved 0 1 := cells% 0
private theorem row001 : Approved 1 2 := cells% 1
private theorem row002 : Approved 2 3 := cells% 2
private theorem row003 : Approved 3 4 := cells% 3
private theorem row004 : Approved 4 5 := cells% 4
private theorem row005 : Approved 5 6 := cells% 5

theorem cells_0_6 : Approved 0 6 :=
  (combine_bounds
    (combine_bounds row000 (combine_bounds row001 row002))
    (combine_bounds row003 (combine_bounds row004 row005)))

end K3.Gram.Grid
