import K3.Quadrature.DensityChecks.Rule

namespace K3.Gram.Grid

set_option maxHeartbeats 200000000
set_option maxRecDepth 40000

private theorem case026 : Stock 26 27 := verify_pair% 26
private theorem case027 : Stock 27 28 := verify_pair% 27
private theorem case028 : Stock 28 29 := verify_pair% 28
private theorem case029 : Stock 29 30 := verify_pair% 29
private theorem case030 : Stock 30 31 := verify_pair% 30
private theorem case031 : Stock 31 32 := verify_pair% 31
private theorem case032 : Stock 32 33 := verify_pair% 32
private theorem case033 : Stock 33 34 := verify_pair% 33
private theorem case034 : Stock 34 35 := verify_pair% 34
private theorem case035 : Stock 35 36 := verify_pair% 35
private theorem case036 : Stock 36 37 := verify_pair% 36
private theorem case037 : Stock 37 38 := verify_pair% 37
private theorem case038 : Stock 38 39 := verify_pair% 38
private theorem case039 : Stock 39 40 := verify_pair% 39
private theorem case040 : Stock 40 41 := verify_pair% 40
private theorem case041 : Stock 41 42 := verify_pair% 41
private theorem case042 : Stock 42 43 := verify_pair% 42
private theorem case043 : Stock 43 44 := verify_pair% 43
private theorem case044 : Stock 44 45 := verify_pair% 44
private theorem case045 : Stock 45 46 := verify_pair% 45
private theorem case046 : Stock 46 47 := verify_pair% 46
private theorem case047 : Stock 47 48 := verify_pair% 47
private theorem case048 : Stock 48 49 := verify_pair% 48
private theorem case049 : Stock 49 50 := verify_pair% 49
private theorem case050 : Stock 50 51 := verify_pair% 50
private theorem case051 : Stock 51 52 := verify_pair% 51

theorem profiles_26_52 : Stock 26 52 :=
  (combine
    (combine
      (combine
        (combine case026 (combine case027 case028))
        (combine case029 (combine case030 case031)))
      (combine
        (combine case032 (combine case033 case034))
        (combine (combine case035 case036) (combine case037 case038))))
    (combine
      (combine
        (combine case039 (combine case040 case041))
        (combine case042 (combine case043 case044)))
      (combine
        (combine case045 (combine case046 case047))
        (combine (combine case048 case049) (combine case050 case051)))))

end K3.Gram.Grid
