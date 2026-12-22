import K3.Quadrature.DensityChecks.From000
import K3.Quadrature.DensityChecks.From026
import K3.Quadrature.DensityChecks.From052
import K3.Quadrature.DensityChecks.From078

/-! Each interval is a separate Lake job. The endpoint indices in the
types ensure that the proof covers the entire range. -/
namespace K3.Gram.Grid

theorem profiles : Stock 0 104 :=
  (combine (combine profiles_0_26 profiles_26_52) (combine profiles_52_78 profiles_78_104))

end K3.Gram.Grid
