import K3.LargeValues.PressureChecks.Rule

namespace K3.Mask.Exact

set_option maxRecDepth 30000
set_option maxHeartbeats 200000000

private theorem batch75 : Slopes 151 153 := check_slopes% 151 2
private theorem batch76 : Slopes 153 155 := check_slopes% 153 2
private theorem batch77 : Slopes 155 157 := check_slopes% 155 2
private theorem batch78 : Slopes 157 159 := check_slopes% 157 2
private theorem batch79 : Slopes 159 161 := check_slopes% 159 2
private theorem batch80 : Slopes 161 163 := check_slopes% 161 2
private theorem batch81 : Slopes 163 165 := check_slopes% 163 2
private theorem batch82 : Slopes 165 167 := check_slopes% 165 2
private theorem batch83 : Slopes 167 169 := check_slopes% 167 2
private theorem batch84 : Slopes 169 171 := check_slopes% 169 2
private theorem batch85 : Slopes 171 173 := check_slopes% 171 2
private theorem batch86 : Slopes 173 175 := check_slopes% 173 2
private theorem batch87 : Slopes 175 177 := check_slopes% 175 2
private theorem batch88 : Slopes 177 179 := check_slopes% 177 2
private theorem batch89 : Slopes 179 181 := check_slopes% 179 2
private theorem batch90 : Slopes 181 183 := check_slopes% 181 2
private theorem batch91 : Slopes 183 185 := check_slopes% 183 2
private theorem batch92 : Slopes 185 187 := check_slopes% 185 2
private theorem batch93 : Slopes 187 189 := check_slopes% 187 2
private theorem batch94 : Slopes 189 191 := check_slopes% 189 2
private theorem batch95 : Slopes 191 193 := check_slopes% 191 2
private theorem batch96 : Slopes 193 195 := check_slopes% 193 2
private theorem batch97 : Slopes 195 197 := check_slopes% 195 2
private theorem batch98 : Slopes 197 199 := check_slopes% 197 2
private theorem batch99 : Slopes 199 201 := check_slopes% 199 2

theorem slopes_151_201 : Slopes 151 201 :=
  (join
    (join
      (join (join batch75 (join batch76 batch77)) (join batch78 (join batch79 batch80)))
      (join (join batch81 (join batch82 batch83)) (join batch84 (join batch85 batch86))))
    (join
      (join (join batch87 (join batch88 batch89)) (join batch90 (join batch91 batch92)))
      (join
        (join batch93 (join batch94 batch95))
        (join (join batch96 batch97) (join batch98 batch99)))))

end K3.Mask.Exact
