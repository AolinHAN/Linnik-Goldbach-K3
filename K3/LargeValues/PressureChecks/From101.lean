import K3.LargeValues.PressureChecks.Rule

namespace K3.Mask.Exact

set_option maxRecDepth 30000
set_option maxHeartbeats 200000000

private theorem batch50 : Slopes 101 103 := check_slopes% 101 2
private theorem batch51 : Slopes 103 105 := check_slopes% 103 2
private theorem batch52 : Slopes 105 107 := check_slopes% 105 2
private theorem batch53 : Slopes 107 109 := check_slopes% 107 2
private theorem batch54 : Slopes 109 111 := check_slopes% 109 2
private theorem batch55 : Slopes 111 113 := check_slopes% 111 2
private theorem batch56 : Slopes 113 115 := check_slopes% 113 2
private theorem batch57 : Slopes 115 117 := check_slopes% 115 2
private theorem batch58 : Slopes 117 119 := check_slopes% 117 2
private theorem batch59 : Slopes 119 121 := check_slopes% 119 2
private theorem batch60 : Slopes 121 123 := check_slopes% 121 2
private theorem batch61 : Slopes 123 125 := check_slopes% 123 2
private theorem batch62 : Slopes 125 127 := check_slopes% 125 2
private theorem batch63 : Slopes 127 129 := check_slopes% 127 2
private theorem batch64 : Slopes 129 131 := check_slopes% 129 2
private theorem batch65 : Slopes 131 133 := check_slopes% 131 2
private theorem batch66 : Slopes 133 135 := check_slopes% 133 2
private theorem batch67 : Slopes 135 137 := check_slopes% 135 2
private theorem batch68 : Slopes 137 139 := check_slopes% 137 2
private theorem batch69 : Slopes 139 141 := check_slopes% 139 2
private theorem batch70 : Slopes 141 143 := check_slopes% 141 2
private theorem batch71 : Slopes 143 145 := check_slopes% 143 2
private theorem batch72 : Slopes 145 147 := check_slopes% 145 2
private theorem batch73 : Slopes 147 149 := check_slopes% 147 2
private theorem batch74 : Slopes 149 151 := check_slopes% 149 2

theorem slopes_101_151 : Slopes 101 151 :=
  (join
    (join
      (join (join batch50 (join batch51 batch52)) (join batch53 (join batch54 batch55)))
      (join (join batch56 (join batch57 batch58)) (join batch59 (join batch60 batch61))))
    (join
      (join (join batch62 (join batch63 batch64)) (join batch65 (join batch66 batch67)))
      (join
        (join batch68 (join batch69 batch70))
        (join (join batch71 batch72) (join batch73 batch74)))))

end K3.Mask.Exact
