import K3.Quadrature.DensityChecks.Rule

namespace K3.Gram.Grid

set_option maxHeartbeats 200000000
set_option maxRecDepth 40000

private theorem case078 : Stock 78 79 := verify_pair% 78
private theorem case079 : Stock 79 80 := verify_pair% 79
private theorem case080 : Stock 80 81 := verify_pair% 80
private theorem case081 : Stock 81 82 := verify_pair% 81
private theorem case082 : Stock 82 83 := verify_pair% 82
private theorem case083 : Stock 83 84 := verify_pair% 83
private theorem case084 : Stock 84 85 := verify_pair% 84
private theorem case085 : Stock 85 86 := verify_pair% 85
private theorem case086 : Stock 86 87 := verify_pair% 86
private theorem case087 : Stock 87 88 := verify_pair% 87
private theorem case088 : Stock 88 89 := verify_pair% 88
private theorem case089 : Stock 89 90 := verify_pair% 89
private theorem case090 : Stock 90 91 := verify_pair% 90
private theorem case091 : Stock 91 92 := verify_pair% 91
private theorem case092 : Stock 92 93 := verify_pair% 92
private theorem case093 : Stock 93 94 := verify_pair% 93
private theorem case094 : Stock 94 95 := verify_pair% 94
private theorem case095 : Stock 95 96 := verify_pair% 95
private theorem case096 : Stock 96 97 := verify_pair% 96
private theorem case097 : Stock 97 98 := verify_pair% 97
private theorem case098 : Stock 98 99 := verify_pair% 98
private theorem case099 : Stock 99 100 := verify_pair% 99
private theorem case100 : Stock 100 101 := verify_pair% 100
private theorem case101 : Stock 101 102 := verify_pair% 101
private theorem case102 : Stock 102 103 := verify_pair% 102
private theorem case103 : Stock 103 104 := verify_pair% 103

theorem profiles_78_104 : Stock 78 104 :=
  (combine
    (combine
      (combine
        (combine case078 (combine case079 case080))
        (combine case081 (combine case082 case083)))
      (combine
        (combine case084 (combine case085 case086))
        (combine (combine case087 case088) (combine case089 case090))))
    (combine
      (combine
        (combine case091 (combine case092 case093))
        (combine case094 (combine case095 case096)))
      (combine
        (combine case097 (combine case098 case099))
        (combine (combine case100 case101) (combine case102 case103)))))

end K3.Gram.Grid
