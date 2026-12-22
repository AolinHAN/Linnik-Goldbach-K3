import K3.LargeValues.MaskChecks.Rule

namespace K3.Mask.Exact

set_option maxRecDepth 45000
set_option maxHeartbeats 300000000

private theorem band065 : Board 4225 4290 := check_masks% 4225
private theorem band066 : Board 4290 4355 := check_masks% 4290
private theorem band067 : Board 4355 4420 := check_masks% 4355
private theorem band068 : Board 4420 4485 := check_masks% 4420
private theorem band069 : Board 4485 4550 := check_masks% 4485
private theorem band070 : Board 4550 4615 := check_masks% 4550
private theorem band071 : Board 4615 4680 := check_masks% 4615
private theorem band072 : Board 4680 4745 := check_masks% 4680
private theorem band073 : Board 4745 4810 := check_masks% 4745
private theorem band074 : Board 4810 4875 := check_masks% 4810
private theorem band075 : Board 4875 4940 := check_masks% 4875
private theorem band076 : Board 4940 5005 := check_masks% 4940
private theorem band077 : Board 5005 5070 := check_masks% 5005

theorem masks_4225_5070 : Board 4225 5070 :=
  (join_board
    (join_board
      (join_board band065 (join_board band066 band067))
      (join_board band068 (join_board band069 band070)))
    (join_board
      (join_board band071 (join_board band072 band073))
      (join_board (join_board band074 band075) (join_board band076 band077))))

end K3.Mask.Exact
