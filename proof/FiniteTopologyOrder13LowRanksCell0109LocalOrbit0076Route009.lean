module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0076Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0076

open Order13LowRanksCell0109

theorem routePart009_checked :
    routePart009.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart009_checked

end Order13LowRanksCell0109.LocalOrbit0076

end FiniteTopology
