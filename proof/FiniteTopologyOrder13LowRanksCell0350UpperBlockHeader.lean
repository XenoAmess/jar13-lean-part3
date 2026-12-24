module

public import FiniteTopologyWeakIncidenceUpperOrbitBlocks

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0350

def blockMiddle : Rows := [0, 0, 0, 0, 7, 7]
def blockOptions : Rows := [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 31, 47, 55, 63]
def blockEuler : Array Int := #[0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 0, 0, -1, 3, 2, 2, 1, 2, 1, 1, 0]

theorem blockOptionsExact : extremalOptions blockMiddle = blockOptions := by decide +kernel
theorem blockEulerExact : middleEulerTable blockMiddle = blockEuler := by decide +kernel

#print axioms blockOptionsExact
#print axioms blockEulerExact

end Order13LowRanksCell0350

end FiniteTopology
