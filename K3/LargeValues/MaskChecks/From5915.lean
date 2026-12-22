import K3.LargeValues.MaskChecks.Rule

namespace K3.Mask.Exact

set_option maxRecDepth 45000
set_option maxHeartbeats 300000000

private theorem band091 : Board 5915 5980 := check_masks% 5915
private theorem band092 : Board 5980 6045 := check_masks% 5980
private theorem band093 : Board 6045 6110 := check_masks% 6045
private theorem band094 : Board 6110 6175 := check_masks% 6110
private theorem band095 : Board 6175 6240 := check_masks% 6175
private theorem band096 : Board 6240 6305 := check_masks% 6240
private theorem band097 : Board 6305 6370 := check_masks% 6305
private theorem band098 : Board 6370 6435 := check_masks% 6370
private theorem band099 : Board 6435 6500 := check_masks% 6435
private theorem band100 : Board 6500 6565 := check_masks% 6500
private theorem band101 : Board 6565 6630 := check_masks% 6565
private theorem band102 : Board 6630 6695 := check_masks% 6630
private theorem band103 : Board 6695 6760 := check_masks% 6695

theorem masks_5915_6760 : Board 5915 6760 :=
  (join_board
    (join_board
      (join_board band091 (join_board band092 band093))
      (join_board band094 (join_board band095 band096)))
    (join_board
      (join_board band097 (join_board band098 band099))
      (join_board (join_board band100 band101) (join_board band102 band103))))

end K3.Mask.Exact
