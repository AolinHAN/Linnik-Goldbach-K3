import K3.LargeValues.PressureChecks.Rule

namespace K3.Mask.Exact

set_option maxRecDepth 30000
set_option maxHeartbeats 200000000

private theorem batch00 : Slopes 1 3 := check_slopes% 1 2
private theorem batch01 : Slopes 3 5 := check_slopes% 3 2
private theorem batch02 : Slopes 5 7 := check_slopes% 5 2
private theorem batch03 : Slopes 7 9 := check_slopes% 7 2
private theorem batch04 : Slopes 9 11 := check_slopes% 9 2
private theorem batch05 : Slopes 11 13 := check_slopes% 11 2
private theorem batch06 : Slopes 13 15 := check_slopes% 13 2
private theorem batch07 : Slopes 15 17 := check_slopes% 15 2
private theorem batch08 : Slopes 17 19 := check_slopes% 17 2
private theorem batch09 : Slopes 19 21 := check_slopes% 19 2
private theorem batch10 : Slopes 21 23 := check_slopes% 21 2
private theorem batch11 : Slopes 23 25 := check_slopes% 23 2
private theorem batch12 : Slopes 25 27 := check_slopes% 25 2
private theorem batch13 : Slopes 27 29 := check_slopes% 27 2
private theorem batch14 : Slopes 29 31 := check_slopes% 29 2
private theorem batch15 : Slopes 31 33 := check_slopes% 31 2
private theorem batch16 : Slopes 33 35 := check_slopes% 33 2
private theorem batch17 : Slopes 35 37 := check_slopes% 35 2
private theorem batch18 : Slopes 37 39 := check_slopes% 37 2
private theorem batch19 : Slopes 39 41 := check_slopes% 39 2
private theorem batch20 : Slopes 41 43 := check_slopes% 41 2
private theorem batch21 : Slopes 43 45 := check_slopes% 43 2
private theorem batch22 : Slopes 45 47 := check_slopes% 45 2
private theorem batch23 : Slopes 47 49 := check_slopes% 47 2
private theorem batch24 : Slopes 49 51 := check_slopes% 49 2

theorem slopes_1_51 : Slopes 1 51 :=
  (join
    (join
      (join (join batch00 (join batch01 batch02)) (join batch03 (join batch04 batch05)))
      (join (join batch06 (join batch07 batch08)) (join batch09 (join batch10 batch11))))
    (join
      (join (join batch12 (join batch13 batch14)) (join batch15 (join batch16 batch17)))
      (join
        (join batch18 (join batch19 batch20))
        (join (join batch21 batch22) (join batch23 batch24)))))

end K3.Mask.Exact
