import K3.LargeValues.MaskChecks.Rule

namespace K3.Mask.Exact

set_option maxRecDepth 45000
set_option maxHeartbeats 300000000

private theorem band026 : Board 1690 1755 := check_masks% 1690
private theorem band027 : Board 1755 1820 := check_masks% 1755
private theorem band028 : Board 1820 1885 := check_masks% 1820
private theorem band029 : Board 1885 1950 := check_masks% 1885
private theorem band030 : Board 1950 2015 := check_masks% 1950
private theorem band031 : Board 2015 2080 := check_masks% 2015
private theorem band032 : Board 2080 2145 := check_masks% 2080
private theorem band033 : Board 2145 2210 := check_masks% 2145
private theorem band034 : Board 2210 2275 := check_masks% 2210
private theorem band035 : Board 2275 2340 := check_masks% 2275
private theorem band036 : Board 2340 2405 := check_masks% 2340
private theorem band037 : Board 2405 2470 := check_masks% 2405
private theorem band038 : Board 2470 2535 := check_masks% 2470

theorem masks_1690_2535 : Board 1690 2535 :=
  (join_board
    (join_board
      (join_board band026 (join_board band027 band028))
      (join_board band029 (join_board band030 band031)))
    (join_board
      (join_board band032 (join_board band033 band034))
      (join_board (join_board band035 band036) (join_board band037 band038))))

end K3.Mask.Exact
