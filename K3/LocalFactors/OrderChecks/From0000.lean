import K3.LocalFactors.OrderChecks.Rule

namespace K3.Tail

set_option maxRecDepth 30000
set_option maxHeartbeats 250000000

private theorem chunk00 : Span 0 32 := check_blocks% 0 5
private theorem chunk01 : Span 32 64 := check_blocks% 32 5
private theorem chunk02 : Span 64 96 := check_blocks% 64 5
private theorem chunk03 : Span 96 128 := check_blocks% 96 5
private theorem chunk04 : Span 128 160 := check_blocks% 128 5
private theorem chunk05 : Span 160 192 := check_blocks% 160 5
private theorem chunk06 : Span 192 224 := check_blocks% 192 5
private theorem chunk07 : Span 224 256 := check_blocks% 224 5

theorem blocks_0_256 : Span 0 256 :=
  (join
    (join (join chunk00 chunk01) (join chunk02 chunk03))
    (join (join chunk04 chunk05) (join chunk06 chunk07)))

end K3.Tail
