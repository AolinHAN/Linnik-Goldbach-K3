import K3.LocalFactors.InverseMean.Search

namespace K3.Seed

set_option maxRecDepth 24576
set_option maxHeartbeats 150000000

theorem checkedRow16 : ProvenRow 16 :=
  rowTest_spec (eval% Search.witness 16) (by decide) (by decide +kernel)

theorem checkedRow18 : ProvenRow 18 :=
  rowTest_spec (eval% Search.witness 18) (by decide) (by decide +kernel)

theorem checkedRow19 : ProvenRow 19 :=
  rowTest_spec (eval% Search.witness 19) (by decide) (by decide +kernel)

theorem checkedRow20 : ProvenRow 20 :=
  rowTest_spec (eval% Search.witness 20) (by decide) (by decide +kernel)

theorem checkedRow21 : ProvenRow 21 :=
  rowTest_spec (eval% Search.witness 21) (by decide) (by decide +kernel)

theorem checkedRow22 : ProvenRow 22 :=
  rowTest_spec (eval% Search.witness 22) (by decide) (by decide +kernel)

theorem checkedRow24 : ProvenRow 24 :=
  rowTest_spec (eval% Search.witness 24) (by decide) (by decide +kernel)

end K3.Seed
