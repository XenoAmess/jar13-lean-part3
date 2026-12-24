module

public import FiniteTopologyOrder13LowRanksCell0046UpperBlock012

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.LocalOrbit0066

def bottom : Rows := [3, 5, 7, 11, 13]

theorem covered : CoveredWeakWeightedLowerOrbit 13 5 4 Order13.certificates Order13LowRanksCell0046.blockMiddle bottom :=
  Order13LowRanksCell0046.UpperBlock012.covered bottom (by decide +kernel)

#print axioms covered

end Order13LowRanksCell0046.LocalOrbit0066

end FiniteTopology
