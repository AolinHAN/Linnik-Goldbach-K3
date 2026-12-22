import K3.Quadrature.CellChecks.Rule

namespace K3.Gram.Grid

set_option maxRecDepth 50000
set_option maxHeartbeats 800000000

private theorem row024 : Approved 24 25 := cells% 24
private theorem row025 : Approved 25 26 := cells% 25
private theorem row026 : Approved 26 27 := cells% 26
private theorem row027 : Approved 27 28 := cells% 27
private theorem row028 : Approved 28 29 := cells% 28
private theorem row029 : Approved 29 30 := cells% 29
private theorem row030 : Approved 30 31 := cells% 30
private theorem row031 : Approved 31 32 := cells% 31
private theorem row032 : Approved 32 33 := cells% 32
private theorem row033 : Approved 33 34 := cells% 33

theorem cells_24_34 : Approved 24 34 :=
  (combine_bounds
    (combine_bounds
      (combine_bounds row024 row025)
      (combine_bounds row026 (combine_bounds row027 row028)))
    (combine_bounds
      (combine_bounds row029 row030)
      (combine_bounds row031 (combine_bounds row032 row033))))

end K3.Gram.Grid
