import K3.LocalFactors.InverseMean.Search

namespace K3.Seed

set_option maxRecDepth 24576
set_option maxHeartbeats 150000000

theorem checkedRow8 : ProvenRow 8 :=
  rowTest_spec (eval% Search.witness 8) (by decide) (by decide +kernel)

theorem checkedRow9 : ProvenRow 9 :=
  rowTest_spec (eval% Search.witness 9) (by decide) (by decide +kernel)

theorem checkedRow10 : ProvenRow 10 :=
  rowTest_spec (eval% Search.witness 10) (by decide) (by decide +kernel)

theorem checkedRow12 : ProvenRow 12 :=
  rowTest_spec (eval% Search.witness 12) (by decide) (by decide +kernel)

theorem checkedRow13 : ProvenRow 13 :=
  rowTest_spec (eval% Search.witness 13) (by decide) (by decide +kernel)

theorem checkedRow14 : ProvenRow 14 :=
  rowTest_spec (eval% Search.witness 14) (by decide) (by decide +kernel)

theorem checkedRow15 : ProvenRow 15 :=
  rowTest_spec (eval% Search.witness 15) (by decide) (by decide +kernel)

end K3.Seed
