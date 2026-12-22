import K3.LargeValues.MaskChecks.From0000
import K3.LargeValues.MaskChecks.From0845
import K3.LargeValues.MaskChecks.From1690
import K3.LargeValues.MaskChecks.From2535
import K3.LargeValues.MaskChecks.From3380
import K3.LargeValues.MaskChecks.From4225
import K3.LargeValues.MaskChecks.From5070
import K3.LargeValues.MaskChecks.From5915

/-! Each interval is a separate Lake job. The endpoint indices in the
types ensure that the proof covers the entire range. -/
namespace K3.Mask.Exact

theorem all_masks : Board 0 6760 :=
  (join_board
    (join_board
      (join_board masks_0_845 masks_845_1690)
      (join_board masks_1690_2535 masks_2535_3380))
    (join_board
      (join_board masks_3380_4225 masks_4225_5070)
      (join_board masks_5070_5915 masks_5915_6760)))

end K3.Mask.Exact
