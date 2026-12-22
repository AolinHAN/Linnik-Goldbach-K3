import K3.LargeValues.MaskChecks.Rule

namespace K3.Mask.Exact

set_option maxRecDepth 45000
set_option maxHeartbeats 300000000

private theorem band052 : Board 3380 3445 := check_masks% 3380
private theorem band053 : Board 3445 3510 := check_masks% 3445
private theorem band054 : Board 3510 3575 := check_masks% 3510
private theorem band055 : Board 3575 3640 := check_masks% 3575
private theorem band056 : Board 3640 3705 := check_masks% 3640
private theorem band057 : Board 3705 3770 := check_masks% 3705
private theorem band058 : Board 3770 3835 := check_masks% 3770
private theorem band059 : Board 3835 3900 := check_masks% 3835
private theorem band060 : Board 3900 3965 := check_masks% 3900
private theorem band061 : Board 3965 4030 := check_masks% 3965
private theorem band062 : Board 4030 4095 := check_masks% 4030
private theorem band063 : Board 4095 4160 := check_masks% 4095
private theorem band064 : Board 4160 4225 := check_masks% 4160

theorem masks_3380_4225 : Board 3380 4225 :=
  (join_board
    (join_board
      (join_board band052 (join_board band053 band054))
      (join_board band055 (join_board band056 band057)))
    (join_board
      (join_board band058 (join_board band059 band060))
      (join_board (join_board band061 band062) (join_board band063 band064))))

end K3.Mask.Exact
