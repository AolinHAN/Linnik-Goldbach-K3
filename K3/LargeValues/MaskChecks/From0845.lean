import K3.LargeValues.MaskChecks.Rule

namespace K3.Mask.Exact

set_option maxRecDepth 45000
set_option maxHeartbeats 300000000

private theorem band013 : Board 845 910 := check_masks% 845
private theorem band014 : Board 910 975 := check_masks% 910
private theorem band015 : Board 975 1040 := check_masks% 975
private theorem band016 : Board 1040 1105 := check_masks% 1040
private theorem band017 : Board 1105 1170 := check_masks% 1105
private theorem band018 : Board 1170 1235 := check_masks% 1170
private theorem band019 : Board 1235 1300 := check_masks% 1235
private theorem band020 : Board 1300 1365 := check_masks% 1300
private theorem band021 : Board 1365 1430 := check_masks% 1365
private theorem band022 : Board 1430 1495 := check_masks% 1430
private theorem band023 : Board 1495 1560 := check_masks% 1495
private theorem band024 : Board 1560 1625 := check_masks% 1560
private theorem band025 : Board 1625 1690 := check_masks% 1625

theorem masks_845_1690 : Board 845 1690 :=
  (join_board
    (join_board
      (join_board band013 (join_board band014 band015))
      (join_board band016 (join_board band017 band018)))
    (join_board
      (join_board band019 (join_board band020 band021))
      (join_board (join_board band022 band023) (join_board band024 band025))))

end K3.Mask.Exact
