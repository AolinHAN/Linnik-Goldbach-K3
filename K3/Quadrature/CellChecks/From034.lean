import K3.Quadrature.CellChecks.Rule

namespace K3.Gram.Grid

set_option maxRecDepth 50000
set_option maxHeartbeats 800000000

private theorem row034 : Approved 34 35 := cells% 34
private theorem row035 : Approved 35 36 := cells% 35
private theorem row036 : Approved 36 37 := cells% 36
private theorem row037 : Approved 37 38 := cells% 37
private theorem row038 : Approved 38 39 := cells% 38
private theorem row039 : Approved 39 40 := cells% 39
private theorem row040 : Approved 40 41 := cells% 40
private theorem row041 : Approved 41 42 := cells% 41
private theorem row042 : Approved 42 43 := cells% 42
private theorem row043 : Approved 43 44 := cells% 43
private theorem row044 : Approved 44 45 := cells% 44
private theorem row045 : Approved 45 46 := cells% 45

theorem cells_34_46 : Approved 34 46 :=
  (combine_bounds
    (combine_bounds
      (combine_bounds row034 (combine_bounds row035 row036))
      (combine_bounds row037 (combine_bounds row038 row039)))
    (combine_bounds
      (combine_bounds row040 (combine_bounds row041 row042))
      (combine_bounds row043 (combine_bounds row044 row045))))

end K3.Gram.Grid
