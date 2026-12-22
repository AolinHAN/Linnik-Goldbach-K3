import K3.LocalFactors.OrderChecks.Rule

namespace K3.Tail

set_option maxRecDepth 30000
set_option maxHeartbeats 250000000

private theorem chunk24 : Span 768 800 := check_blocks% 768 5
private theorem chunk25 : Span 800 832 := check_blocks% 800 5
private theorem chunk26 : Span 832 864 := check_blocks% 832 5
private theorem chunk27 : Span 864 896 := check_blocks% 864 5
private theorem chunk28 : Span 896 928 := check_blocks% 896 5
private theorem chunk29 : Span 928 960 := check_blocks% 928 5
private theorem chunk30 : Span 960 992 := check_blocks% 960 5
private theorem chunk31 : Span 992 1024 := check_blocks% 992 5

theorem blocks_768_1024 : Span 768 1024 :=
  (join
    (join (join chunk24 chunk25) (join chunk26 chunk27))
    (join (join chunk28 chunk29) (join chunk30 chunk31)))

end K3.Tail
