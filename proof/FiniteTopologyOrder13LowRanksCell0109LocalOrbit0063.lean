module

public import FiniteTopologyOrder13LowRanksCell0109UpperBlock006

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0063

def bottom : Rows := [3, 13, 30, 31]

theorem covered : CoveredWeakWeightedLowerOrbit 13 4 4 Order13.certificates Order13LowRanksCell0109.blockMiddle bottom :=
  Order13LowRanksCell0109.UpperBlock006.covered bottom (by decide +kernel)

#print axioms covered

end Order13LowRanksCell0109.LocalOrbit0063

end FiniteTopology
