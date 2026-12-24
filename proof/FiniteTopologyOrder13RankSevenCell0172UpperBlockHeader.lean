module

public import FiniteTopologyWeakIncidenceUpperOrbitBlocks

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0172

def blockMiddle : Rows := [0, 0, 0, 0, 3, 3, 3]
def blockOptions : Rows := [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127]
def blockEuler : Array Int := #[0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 2, 1, 1, 0, 3, 2, 2, 1, 3, 2, 2, 1, 4, 3, 3, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 2, 1, 1, 0, 3, 2, 2, 1, 3, 2, 2, 1, 4, 3, 3, 2, 2, 1, 1, 0, 3, 2, 2, 1, 3, 2, 2, 1, 4, 3, 3, 2, 3, 1, 1, -1, 4, 2, 2, 0, 4, 2, 2, 0, 5, 3, 3, 1]

theorem blockOptionsExact : extremalOptions blockMiddle = blockOptions := by decide +kernel
theorem blockEulerExact : middleEulerTable blockMiddle = blockEuler := by decide +kernel

#print axioms blockOptionsExact
#print axioms blockEulerExact

end Order13RankSevenCell0172

end FiniteTopology
