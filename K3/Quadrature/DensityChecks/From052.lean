import K3.Quadrature.DensityChecks.Rule

namespace K3.Gram.Grid

set_option maxHeartbeats 200000000
set_option maxRecDepth 40000

private theorem case052 : Stock 52 53 := verify_pair% 52
private theorem case053 : Stock 53 54 := verify_pair% 53
private theorem case054 : Stock 54 55 := verify_pair% 54
private theorem case055 : Stock 55 56 := verify_pair% 55
private theorem case056 : Stock 56 57 := verify_pair% 56
private theorem case057 : Stock 57 58 := verify_pair% 57
private theorem case058 : Stock 58 59 := verify_pair% 58
private theorem case059 : Stock 59 60 := verify_pair% 59
private theorem case060 : Stock 60 61 := verify_pair% 60
private theorem case061 : Stock 61 62 := verify_pair% 61
private theorem case062 : Stock 62 63 := verify_pair% 62
private theorem case063 : Stock 63 64 := verify_pair% 63
private theorem case064 : Stock 64 65 := verify_pair% 64
private theorem case065 : Stock 65 66 := verify_pair% 65
private theorem case066 : Stock 66 67 := verify_pair% 66
private theorem case067 : Stock 67 68 := verify_pair% 67
private theorem case068 : Stock 68 69 := verify_pair% 68
private theorem case069 : Stock 69 70 := verify_pair% 69
private theorem case070 : Stock 70 71 := verify_pair% 70
private theorem case071 : Stock 71 72 := verify_pair% 71
private theorem case072 : Stock 72 73 := verify_pair% 72
private theorem case073 : Stock 73 74 := verify_pair% 73
private theorem case074 : Stock 74 75 := verify_pair% 74
private theorem case075 : Stock 75 76 := verify_pair% 75
private theorem case076 : Stock 76 77 := verify_pair% 76
private theorem case077 : Stock 77 78 := verify_pair% 77

theorem profiles_52_78 : Stock 52 78 :=
  (combine
    (combine
      (combine
        (combine case052 (combine case053 case054))
        (combine case055 (combine case056 case057)))
      (combine
        (combine case058 (combine case059 case060))
        (combine (combine case061 case062) (combine case063 case064))))
    (combine
      (combine
        (combine case065 (combine case066 case067))
        (combine case068 (combine case069 case070)))
      (combine
        (combine case071 (combine case072 case073))
        (combine (combine case074 case075) (combine case076 case077)))))

end K3.Gram.Grid
