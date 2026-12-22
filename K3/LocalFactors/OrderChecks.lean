import K3.LocalFactors.OrderChecks.From0000
import K3.LocalFactors.OrderChecks.From0256
import K3.LocalFactors.OrderChecks.From0512
import K3.LocalFactors.OrderChecks.From0768
import K3.LocalFactors.OrderChecks.From1024
import K3.LocalFactors.OrderChecks.From1280
import K3.LocalFactors.OrderChecks.From1536
import K3.LocalFactors.OrderChecks.From1792

/-! Each interval is a separate Lake job. The endpoint indices in the
types ensure that the proof covers the entire range. -/
namespace K3.Tail

theorem all_blocks : Span 0 2048 :=
  (join
    (join (join blocks_0_256 blocks_256_512) (join blocks_512_768 blocks_768_1024))
    (join (join blocks_1024_1280 blocks_1280_1536) (join blocks_1536_1792 blocks_1792_2048)))

end K3.Tail
