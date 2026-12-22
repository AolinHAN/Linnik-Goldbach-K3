import K3.LargeValues.PressureChecks.From001
import K3.LargeValues.PressureChecks.From051
import K3.LargeValues.PressureChecks.From101
import K3.LargeValues.PressureChecks.From151

/-! Each interval is a separate Lake job. The endpoint indices in the
types ensure that the proof covers the entire range. -/
namespace K3.Mask.Exact

theorem all_slopes : Slopes 1 201 :=
  (join (join slopes_1_51 slopes_51_101) (join slopes_101_151 slopes_151_201))

end K3.Mask.Exact
