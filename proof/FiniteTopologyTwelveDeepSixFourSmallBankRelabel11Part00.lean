module

public import FiniteTopologyTwelveDeepSixFourSmallBankRelabel

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFourResidualCoverage

open Topology

def small11Part00Entries : List SmallBankRelabeling := [
  ⟨[1632, 1648, 1936, 1936, 1536, 0, 0, 0, 0, 0, 0], [1584, 1840, 1984, 1984, 0, 0, 0, 0, 1536, 0, 0], [0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10]⟩,
  ⟨[1632, 1936, 1648, 1936, 1536, 0, 0, 0, 0, 0, 0], [1584, 1840, 1984, 1984, 0, 0, 0, 0, 1536, 0, 0], [0, 2, 1, 3, 8, 4, 5, 6, 7, 9, 10]⟩,
  ⟨[1648, 1944, 2024, 1536, 0, 0, 0, 0, 0, 0, 0], [1592, 1992, 2032, 0, 0, 0, 0, 0, 1536, 0, 0], [0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10]⟩,
  ⟨[1840, 1992, 2040, 1792, 0, 0, 0, 0, 0, 0, 0], [1816, 2016, 2040, 0, 0, 0, 0, 1792, 0, 0, 0], [0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10]⟩,
  ⟨[1920, 1648, 1648, 1936, 1536, 0, 0, 0, 0, 0, 0], [1584, 1840, 1984, 1984, 0, 0, 0, 0, 1536, 0, 0], [0, 2, 3, 1, 8, 6, 7, 4, 5, 9, 10]⟩
]

def small11Part00Keys : List Rows := small11Part00Entries.map SmallBankRelabeling.raw

theorem small11Part00Checked : small11Part00Entries.all (SmallBankRelabeling.check 11) = true := by
  decide +kernel

theorem small11Part00Cover : FixedSmallCoverBank 5 small11Part00Keys :=
  smallBankOfRelabeled small11Part00Checked

#print axioms small11Part00Checked
#print axioms small11Part00Cover

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFourResidualCoverage
