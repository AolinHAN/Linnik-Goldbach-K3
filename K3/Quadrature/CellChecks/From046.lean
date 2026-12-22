import K3.Quadrature.CellChecks.Rule

namespace K3.Gram.Grid

set_option maxRecDepth 50000
set_option maxHeartbeats 800000000

private theorem row046 : Approved 46 47 := cells% 46
private theorem row047 : Approved 47 48 := cells% 47
private theorem row048 : Approved 48 49 := cells% 48
private theorem row049 : Approved 49 50 := cells% 49
private theorem row050 : Approved 50 51 := cells% 50
private theorem row051 : Approved 51 52 := cells% 51
private theorem row052 : Approved 52 53 := cells% 52
private theorem row053 : Approved 53 54 := cells% 53
private theorem row054 : Approved 54 55 := cells% 54
private theorem row055 : Approved 55 56 := cells% 55
private theorem row056 : Approved 56 57 := cells% 56
private theorem row057 : Approved 57 58 := cells% 57
private theorem row058 : Approved 58 59 := cells% 58

theorem cells_46_59 : Approved 46 59 :=
  (combine_bounds
    (combine_bounds
      (combine_bounds row046 (combine_bounds row047 row048))
      (combine_bounds row049 (combine_bounds row050 row051)))
    (combine_bounds
      (combine_bounds row052 (combine_bounds row053 row054))
      (combine_bounds (combine_bounds row055 row056) (combine_bounds row057 row058))))

end K3.Gram.Grid
