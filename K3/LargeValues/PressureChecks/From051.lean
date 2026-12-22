import K3.LargeValues.PressureChecks.Rule

namespace K3.Mask.Exact

set_option maxRecDepth 30000
set_option maxHeartbeats 200000000

private theorem batch25 : Slopes 51 53 := check_slopes% 51 2
private theorem batch26 : Slopes 53 55 := check_slopes% 53 2
private theorem batch27 : Slopes 55 57 := check_slopes% 55 2
private theorem batch28 : Slopes 57 59 := check_slopes% 57 2
private theorem batch29 : Slopes 59 61 := check_slopes% 59 2
private theorem batch30 : Slopes 61 63 := check_slopes% 61 2
private theorem batch31 : Slopes 63 65 := check_slopes% 63 2
private theorem batch32 : Slopes 65 67 := check_slopes% 65 2
private theorem batch33 : Slopes 67 69 := check_slopes% 67 2
private theorem batch34 : Slopes 69 71 := check_slopes% 69 2
private theorem batch35 : Slopes 71 73 := check_slopes% 71 2
private theorem batch36 : Slopes 73 75 := check_slopes% 73 2
private theorem batch37 : Slopes 75 77 := check_slopes% 75 2
private theorem batch38 : Slopes 77 79 := check_slopes% 77 2
private theorem batch39 : Slopes 79 81 := check_slopes% 79 2
private theorem batch40 : Slopes 81 83 := check_slopes% 81 2
private theorem batch41 : Slopes 83 85 := check_slopes% 83 2
private theorem batch42 : Slopes 85 87 := check_slopes% 85 2
private theorem batch43 : Slopes 87 89 := check_slopes% 87 2
private theorem batch44 : Slopes 89 91 := check_slopes% 89 2
private theorem batch45 : Slopes 91 93 := check_slopes% 91 2
private theorem batch46 : Slopes 93 95 := check_slopes% 93 2
private theorem batch47 : Slopes 95 97 := check_slopes% 95 2
private theorem batch48 : Slopes 97 99 := check_slopes% 97 2
private theorem batch49 : Slopes 99 101 := check_slopes% 99 2

theorem slopes_51_101 : Slopes 51 101 :=
  (join
    (join
      (join (join batch25 (join batch26 batch27)) (join batch28 (join batch29 batch30)))
      (join (join batch31 (join batch32 batch33)) (join batch34 (join batch35 batch36))))
    (join
      (join (join batch37 (join batch38 batch39)) (join batch40 (join batch41 batch42)))
      (join
        (join batch43 (join batch44 batch45))
        (join (join batch46 batch47) (join batch48 batch49)))))

end K3.Mask.Exact
