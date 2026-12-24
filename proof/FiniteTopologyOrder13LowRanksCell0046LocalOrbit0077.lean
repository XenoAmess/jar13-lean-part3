module

public import FiniteTopologyOrder13LowRanksCell0046UpperBlock017

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.LocalOrbit0077

def bottom : Rows := [3, 5, 10, 13, 14]

theorem covered : CoveredWeakWeightedLowerOrbit 13 5 4 Order13.certificates Order13LowRanksCell0046.blockMiddle bottom :=
  Order13LowRanksCell0046.UpperBlock017.covered bottom (by decide +kernel)

#print axioms covered

end Order13LowRanksCell0046.LocalOrbit0077

end FiniteTopology
