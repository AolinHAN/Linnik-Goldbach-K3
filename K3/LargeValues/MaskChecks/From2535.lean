import K3.LargeValues.MaskChecks.Rule

namespace K3.Mask.Exact

set_option maxRecDepth 45000
set_option maxHeartbeats 300000000

private theorem band039 : Board 2535 2600 := check_masks% 2535
private theorem band040 : Board 2600 2665 := check_masks% 2600
private theorem band041 : Board 2665 2730 := check_masks% 2665
private theorem band042 : Board 2730 2795 := check_masks% 2730
private theorem band043 : Board 2795 2860 := check_masks% 2795
private theorem band044 : Board 2860 2925 := check_masks% 2860
private theorem band045 : Board 2925 2990 := check_masks% 2925
private theorem band046 : Board 2990 3055 := check_masks% 2990
private theorem band047 : Board 3055 3120 := check_masks% 3055
private theorem band048 : Board 3120 3185 := check_masks% 3120
private theorem band049 : Board 3185 3250 := check_masks% 3185
private theorem band050 : Board 3250 3315 := check_masks% 3250
private theorem band051 : Board 3315 3380 := check_masks% 3315

theorem masks_2535_3380 : Board 2535 3380 :=
  (join_board
    (join_board
      (join_board band039 (join_board band040 band041))
      (join_board band042 (join_board band043 band044)))
    (join_board
      (join_board band045 (join_board band046 band047))
      (join_board (join_board band048 band049) (join_board band050 band051))))

end K3.Mask.Exact
