import K3.Quadrature.CellChecks.From000
import K3.Quadrature.CellChecks.From006
import K3.Quadrature.CellChecks.From012
import K3.Quadrature.CellChecks.From018
import K3.Quadrature.CellChecks.From024
import K3.Quadrature.CellChecks.From034
import K3.Quadrature.CellChecks.From046
import K3.Quadrature.CellChecks.From059

/-! Each interval is a separate Lake job. The endpoint indices in the
types ensure that the proof covers the entire range. -/
namespace K3.Gram.Grid

theorem all_bounds : Approved 0 104 :=
  (combine_bounds
    (combine_bounds
      (combine_bounds cells_0_6 cells_6_12)
      (combine_bounds cells_12_18 cells_18_24))
    (combine_bounds
      (combine_bounds cells_24_34 cells_34_46)
      (combine_bounds cells_46_59 cells_59_104)))

end K3.Gram.Grid
