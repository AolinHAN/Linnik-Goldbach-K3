import K3.LocalFactors.InverseMean.Search

namespace K3.Seed

set_option maxRecDepth 24576
set_option maxHeartbeats 150000000

theorem checkedRow1 : ProvenRow 1 :=
  rowTest_spec (eval% Search.witness 1) (by decide) (by decide +kernel)

theorem checkedRow2 : ProvenRow 2 :=
  rowTest_spec (eval% Search.witness 2) (by decide) (by decide +kernel)

theorem checkedRow3 : ProvenRow 3 :=
  rowTest_spec (eval% Search.witness 3) (by decide) (by decide +kernel)

theorem checkedRow4 : ProvenRow 4 :=
  rowTest_spec (eval% Search.witness 4) (by decide) (by decide +kernel)

theorem checkedRow5 : ProvenRow 5 :=
  rowTest_spec (eval% Search.witness 5) (by decide) (by decide +kernel)

theorem checkedRow6 : ProvenRow 6 :=
  rowTest_spec (eval% Search.witness 6) (by decide) (by decide +kernel)

theorem checkedRow7 : ProvenRow 7 :=
  rowTest_spec (eval% Search.witness 7) (by decide) (by decide +kernel)

end K3.Seed
