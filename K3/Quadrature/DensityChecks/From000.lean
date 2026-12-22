import K3.Quadrature.DensityChecks.Rule

namespace K3.Gram.Grid

set_option maxHeartbeats 200000000
set_option maxRecDepth 40000

private theorem case000 : Stock 0 1 := verify_pair% 0
private theorem case001 : Stock 1 2 := verify_pair% 1
private theorem case002 : Stock 2 3 := verify_pair% 2
private theorem case003 : Stock 3 4 := verify_pair% 3
private theorem case004 : Stock 4 5 := verify_pair% 4
private theorem case005 : Stock 5 6 := verify_pair% 5
private theorem case006 : Stock 6 7 := verify_pair% 6
private theorem case007 : Stock 7 8 := verify_pair% 7
private theorem case008 : Stock 8 9 := verify_pair% 8
private theorem case009 : Stock 9 10 := verify_pair% 9
private theorem case010 : Stock 10 11 := verify_pair% 10
private theorem case011 : Stock 11 12 := verify_pair% 11
private theorem case012 : Stock 12 13 := verify_pair% 12
private theorem case013 : Stock 13 14 := verify_pair% 13
private theorem case014 : Stock 14 15 := verify_pair% 14
private theorem case015 : Stock 15 16 := verify_pair% 15
private theorem case016 : Stock 16 17 := verify_pair% 16
private theorem case017 : Stock 17 18 := verify_pair% 17
private theorem case018 : Stock 18 19 := verify_pair% 18
private theorem case019 : Stock 19 20 := verify_pair% 19
private theorem case020 : Stock 20 21 := verify_pair% 20
private theorem case021 : Stock 21 22 := verify_pair% 21
private theorem case022 : Stock 22 23 := verify_pair% 22
private theorem case023 : Stock 23 24 := verify_pair% 23
private theorem case024 : Stock 24 25 := verify_pair% 24
private theorem case025 : Stock 25 26 := verify_pair% 25

theorem profiles_0_26 : Stock 0 26 :=
  (combine
    (combine
      (combine
        (combine case000 (combine case001 case002))
        (combine case003 (combine case004 case005)))
      (combine
        (combine case006 (combine case007 case008))
        (combine (combine case009 case010) (combine case011 case012))))
    (combine
      (combine
        (combine case013 (combine case014 case015))
        (combine case016 (combine case017 case018)))
      (combine
        (combine case019 (combine case020 case021))
        (combine (combine case022 case023) (combine case024 case025)))))

end K3.Gram.Grid
