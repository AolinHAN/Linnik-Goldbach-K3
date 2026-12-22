import K3.LargeValues.MaskChecks.Rule

namespace K3.Mask.Exact

set_option maxRecDepth 45000
set_option maxHeartbeats 300000000

private theorem band000 : Board 0 65 := check_masks% 0
private theorem band001 : Board 65 130 := check_masks% 65
private theorem band002 : Board 130 195 := check_masks% 130
private theorem band003 : Board 195 260 := check_masks% 195
private theorem band004 : Board 260 325 := check_masks% 260
private theorem band005 : Board 325 390 := check_masks% 325
private theorem band006 : Board 390 455 := check_masks% 390
private theorem band007 : Board 455 520 := check_masks% 455
private theorem band008 : Board 520 585 := check_masks% 520
private theorem band009 : Board 585 650 := check_masks% 585
private theorem band010 : Board 650 715 := check_masks% 650
private theorem band011 : Board 715 780 := check_masks% 715
private theorem band012 : Board 780 845 := check_masks% 780

theorem masks_0_845 : Board 0 845 :=
  (join_board
    (join_board
      (join_board band000 (join_board band001 band002))
      (join_board band003 (join_board band004 band005)))
    (join_board
      (join_board band006 (join_board band007 band008))
      (join_board (join_board band009 band010) (join_board band011 band012))))

end K3.Mask.Exact
