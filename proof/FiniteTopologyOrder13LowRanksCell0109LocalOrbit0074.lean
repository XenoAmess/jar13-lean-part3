module

public import FiniteTopologyOrder13LowRanksCell0109UpperBlock010

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0074

def bottom : Rows := [3, 15, 29, 31]

theorem covered : CoveredWeakWeightedLowerOrbit 13 4 4 Order13.certificates Order13LowRanksCell0109.blockMiddle bottom :=
  Order13LowRanksCell0109.UpperBlock010.covered bottom (by decide +kernel)

#print axioms covered

end Order13LowRanksCell0109.LocalOrbit0074

end FiniteTopology
