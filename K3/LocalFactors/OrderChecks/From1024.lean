import K3.LocalFactors.OrderChecks.Rule

namespace K3.Tail

set_option maxRecDepth 30000
set_option maxHeartbeats 250000000

private theorem chunk32 : Span 1024 1056 := check_blocks% 1024 5
private theorem chunk33 : Span 1056 1088 := check_blocks% 1056 5
private theorem chunk34 : Span 1088 1120 := check_blocks% 1088 5
private theorem chunk35 : Span 1120 1152 := check_blocks% 1120 5
private theorem chunk36 : Span 1152 1184 := check_blocks% 1152 5
private theorem chunk37 : Span 1184 1216 := check_blocks% 1184 5
private theorem chunk38 : Span 1216 1248 := check_blocks% 1216 5
private theorem chunk39 : Span 1248 1280 := check_blocks% 1248 5

theorem blocks_1024_1280 : Span 1024 1280 :=
  (join
    (join (join chunk32 chunk33) (join chunk34 chunk35))
    (join (join chunk36 chunk37) (join chunk38 chunk39)))

end K3.Tail
