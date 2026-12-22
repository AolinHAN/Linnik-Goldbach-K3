import K3.LocalFactors.OrderChecks.Rule

namespace K3.Tail

set_option maxRecDepth 30000
set_option maxHeartbeats 250000000

private theorem chunk40 : Span 1280 1312 := check_blocks% 1280 5
private theorem chunk41 : Span 1312 1344 := check_blocks% 1312 5
private theorem chunk42 : Span 1344 1376 := check_blocks% 1344 5
private theorem chunk43 : Span 1376 1408 := check_blocks% 1376 5
private theorem chunk44 : Span 1408 1440 := check_blocks% 1408 5
private theorem chunk45 : Span 1440 1472 := check_blocks% 1440 5
private theorem chunk46 : Span 1472 1504 := check_blocks% 1472 5
private theorem chunk47 : Span 1504 1536 := check_blocks% 1504 5

theorem blocks_1280_1536 : Span 1280 1536 :=
  (join
    (join (join chunk40 chunk41) (join chunk42 chunk43))
    (join (join chunk44 chunk45) (join chunk46 chunk47)))

end K3.Tail
