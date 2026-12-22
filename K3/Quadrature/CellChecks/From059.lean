import K3.Quadrature.CellChecks.Rule

namespace K3.Gram.Grid

set_option maxRecDepth 50000
set_option maxHeartbeats 800000000

private theorem row059 : Approved 59 60 := cells% 59
private theorem row060 : Approved 60 61 := cells% 60
private theorem row061 : Approved 61 62 := cells% 61
private theorem row062 : Approved 62 63 := cells% 62
private theorem row063 : Approved 63 64 := cells% 63
private theorem row064 : Approved 64 65 := cells% 64
private theorem row065 : Approved 65 66 := cells% 65
private theorem row066 : Approved 66 67 := cells% 66
private theorem row067 : Approved 67 68 := cells% 67
private theorem row068 : Approved 68 69 := cells% 68
private theorem row069 : Approved 69 70 := cells% 69
private theorem row070 : Approved 70 71 := cells% 70
private theorem row071 : Approved 71 72 := cells% 71
private theorem row072 : Approved 72 73 := cells% 72
private theorem row073 : Approved 73 74 := cells% 73
private theorem row074 : Approved 74 75 := cells% 74
private theorem row075 : Approved 75 76 := cells% 75
private theorem row076 : Approved 76 77 := cells% 76
private theorem row077 : Approved 77 78 := cells% 77
private theorem row078 : Approved 78 79 := cells% 78
private theorem row079 : Approved 79 80 := cells% 79
private theorem row080 : Approved 80 81 := cells% 80
private theorem row081 : Approved 81 82 := cells% 81
private theorem row082 : Approved 82 83 := cells% 82
private theorem row083 : Approved 83 84 := cells% 83
private theorem row084 : Approved 84 85 := cells% 84
private theorem row085 : Approved 85 86 := cells% 85
private theorem row086 : Approved 86 87 := cells% 86
private theorem row087 : Approved 87 88 := cells% 87
private theorem row088 : Approved 88 89 := cells% 88
private theorem row089 : Approved 89 90 := cells% 89
private theorem row090 : Approved 90 91 := cells% 90
private theorem row091 : Approved 91 92 := cells% 91
private theorem row092 : Approved 92 93 := cells% 92
private theorem row093 : Approved 93 94 := cells% 93
private theorem row094 : Approved 94 95 := cells% 94
private theorem row095 : Approved 95 96 := cells% 95
private theorem row096 : Approved 96 97 := cells% 96
private theorem row097 : Approved 97 98 := cells% 97
private theorem row098 : Approved 98 99 := cells% 98
private theorem row099 : Approved 99 100 := cells% 99
private theorem row100 : Approved 100 101 := cells% 100
private theorem row101 : Approved 101 102 := cells% 101
private theorem row102 : Approved 102 103 := cells% 102
private theorem row103 : Approved 103 104 := cells% 103

theorem cells_59_104 : Approved 59 104 :=
  (combine_bounds
    (combine_bounds
      (combine_bounds
        (combine_bounds
          (combine_bounds row059 row060)
          (combine_bounds row061 (combine_bounds row062 row063)))
        (combine_bounds
          (combine_bounds row064 (combine_bounds row065 row066))
          (combine_bounds row067 (combine_bounds row068 row069))))
      (combine_bounds
        (combine_bounds
          (combine_bounds row070 row071)
          (combine_bounds row072 (combine_bounds row073 row074)))
        (combine_bounds
          (combine_bounds row075 (combine_bounds row076 row077))
          (combine_bounds row078 (combine_bounds row079 row080)))))
    (combine_bounds
      (combine_bounds
        (combine_bounds
          (combine_bounds row081 row082)
          (combine_bounds row083 (combine_bounds row084 row085)))
        (combine_bounds
          (combine_bounds row086 (combine_bounds row087 row088))
          (combine_bounds row089 (combine_bounds row090 row091))))
      (combine_bounds
        (combine_bounds
          (combine_bounds row092 (combine_bounds row093 row094))
          (combine_bounds row095 (combine_bounds row096 row097)))
        (combine_bounds
          (combine_bounds row098 (combine_bounds row099 row100))
          (combine_bounds row101 (combine_bounds row102 row103))))))

end K3.Gram.Grid
