import K3.LocalFactors.OrderChecks.Rule

namespace K3.Tail

set_option maxRecDepth 30000
set_option maxHeartbeats 250000000

private theorem chunk08 : Span 256 288 := check_blocks% 256 5
private theorem chunk09 : Span 288 320 := check_blocks% 288 5
private theorem chunk10 : Span 320 352 := check_blocks% 320 5
private theorem chunk11 : Span 352 384 := check_blocks% 352 5
private theorem chunk12 : Span 384 416 := check_blocks% 384 5
private theorem chunk13 : Span 416 448 := check_blocks% 416 5
private theorem chunk14 : Span 448 480 := check_blocks% 448 5
private theorem chunk15 : Span 480 512 := check_blocks% 480 5

theorem blocks_256_512 : Span 256 512 :=
  (join
    (join (join chunk08 chunk09) (join chunk10 chunk11))
    (join (join chunk12 chunk13) (join chunk14 chunk15)))

end K3.Tail
