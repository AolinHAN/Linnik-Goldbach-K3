import Mathlib.Tactic.IntervalCases
import K3.LocalFactors.InverseMean.From01
import K3.LocalFactors.InverseMean.From08
import K3.LocalFactors.InverseMean.From16

/-! Combine the 21 nonempty strata and check that the remaining
multiplicities contribute nothing. -/
section
namespace K3.Seed

set_option maxRecDepth 24576
set_option maxHeartbeats 150000000

theorem grid_chains : Rows := by
  intro i hi h
  interval_cases i
  · exact False.elim (by revert h; decide +kernel)
  · exact checkedRow1
  · exact checkedRow2
  · exact checkedRow3
  · exact checkedRow4
  · exact checkedRow5
  · exact checkedRow6
  · exact checkedRow7
  · exact checkedRow8
  · exact checkedRow9
  · exact checkedRow10
  · exact False.elim (by revert h; decide +kernel)
  · exact checkedRow12
  · exact checkedRow13
  · exact checkedRow14
  · exact checkedRow15
  · exact checkedRow16
  · exact False.elim (by revert h; decide +kernel)
  · exact checkedRow18
  · exact checkedRow19
  · exact checkedRow20
  · exact checkedRow21
  · exact checkedRow22
  · exact False.elim (by revert h; decide +kernel)
  · exact checkedRow24

end K3.Seed

namespace K3

attribute [local irreducible] base

theorem inverse_bound : InverseBound base :=
  inverse_of_tables Seed.enumeration Seed.grid_chains

end K3
end
