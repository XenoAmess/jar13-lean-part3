module

public import FiniteTopologyOrder13LowRanksCell0109UpperBlock016

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0138

def bottom : Rows := [15, 31, 31, 31]

theorem covered : CoveredWeakWeightedLowerOrbit 13 4 4 Order13.certificates Order13LowRanksCell0109.blockMiddle bottom :=
  Order13LowRanksCell0109.UpperBlock016.covered bottom (by decide +kernel)

#print axioms covered

end Order13LowRanksCell0109.LocalOrbit0138

end FiniteTopology
