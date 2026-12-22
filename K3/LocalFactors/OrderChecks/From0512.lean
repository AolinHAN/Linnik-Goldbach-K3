import K3.LocalFactors.OrderChecks.Rule

namespace K3.Tail

set_option maxRecDepth 30000
set_option maxHeartbeats 250000000

private theorem chunk16 : Span 512 544 := check_blocks% 512 5
private theorem chunk17 : Span 544 576 := check_blocks% 544 5
private theorem chunk18 : Span 576 608 := check_blocks% 576 5
private theorem chunk19 : Span 608 640 := check_blocks% 608 5
private theorem chunk20 : Span 640 672 := check_blocks% 640 5
private theorem chunk21 : Span 672 704 := check_blocks% 672 5
private theorem chunk22 : Span 704 736 := check_blocks% 704 5
private theorem chunk23 : Span 736 768 := check_blocks% 736 5

theorem blocks_512_768 : Span 512 768 :=
  (join
    (join (join chunk16 chunk17) (join chunk18 chunk19))
    (join (join chunk20 chunk21) (join chunk22 chunk23)))

end K3.Tail
