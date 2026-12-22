import K3.LocalFactors.OrderChecks.Rule

namespace K3.Tail

set_option maxRecDepth 30000
set_option maxHeartbeats 250000000

private theorem chunk48 : Span 1536 1568 := check_blocks% 1536 5
private theorem chunk49 : Span 1568 1600 := check_blocks% 1568 5
private theorem chunk50 : Span 1600 1632 := check_blocks% 1600 5
private theorem chunk51 : Span 1632 1664 := check_blocks% 1632 5
private theorem chunk52 : Span 1664 1696 := check_blocks% 1664 5
private theorem chunk53 : Span 1696 1728 := check_blocks% 1696 5
private theorem chunk54 : Span 1728 1760 := check_blocks% 1728 5
private theorem chunk55 : Span 1760 1792 := check_blocks% 1760 5

theorem blocks_1536_1792 : Span 1536 1792 :=
  (join
    (join (join chunk48 chunk49) (join chunk50 chunk51))
    (join (join chunk52 chunk53) (join chunk54 chunk55)))

end K3.Tail
