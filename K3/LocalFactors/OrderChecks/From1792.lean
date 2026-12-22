import K3.LocalFactors.OrderChecks.Rule

namespace K3.Tail

set_option maxRecDepth 30000
set_option maxHeartbeats 250000000

private theorem chunk56 : Span 1792 1824 := check_blocks% 1792 5
private theorem chunk57 : Span 1824 1856 := check_blocks% 1824 5
private theorem chunk58 : Span 1856 1888 := check_blocks% 1856 5
private theorem chunk59 : Span 1888 1920 := check_blocks% 1888 5
private theorem chunk60 : Span 1920 1952 := check_blocks% 1920 5
private theorem chunk61 : Span 1952 1984 := check_blocks% 1952 5
private theorem chunk62 : Span 1984 2016 := check_blocks% 1984 5
private theorem chunk63 : Span 2016 2048 := check_blocks% 2016 5

theorem blocks_1792_2048 : Span 1792 2048 :=
  (join
    (join (join chunk56 chunk57) (join chunk58 chunk59))
    (join (join chunk60 chunk61) (join chunk62 chunk63)))

end K3.Tail
