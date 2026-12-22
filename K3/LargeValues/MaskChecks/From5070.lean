import K3.LargeValues.MaskChecks.Rule

namespace K3.Mask.Exact

set_option maxRecDepth 45000
set_option maxHeartbeats 300000000

private theorem band078 : Board 5070 5135 := check_masks% 5070
private theorem band079 : Board 5135 5200 := check_masks% 5135
private theorem band080 : Board 5200 5265 := check_masks% 5200
private theorem band081 : Board 5265 5330 := check_masks% 5265
private theorem band082 : Board 5330 5395 := check_masks% 5330
private theorem band083 : Board 5395 5460 := check_masks% 5395
private theorem band084 : Board 5460 5525 := check_masks% 5460
private theorem band085 : Board 5525 5590 := check_masks% 5525
private theorem band086 : Board 5590 5655 := check_masks% 5590
private theorem band087 : Board 5655 5720 := check_masks% 5655
private theorem band088 : Board 5720 5785 := check_masks% 5720
private theorem band089 : Board 5785 5850 := check_masks% 5785
private theorem band090 : Board 5850 5915 := check_masks% 5850

theorem masks_5070_5915 : Board 5070 5915 :=
  (join_board
    (join_board
      (join_board band078 (join_board band079 band080))
      (join_board band081 (join_board band082 band083)))
    (join_board
      (join_board band084 (join_board band085 band086))
      (join_board (join_board band087 band088) (join_board band089 band090))))

end K3.Mask.Exact
