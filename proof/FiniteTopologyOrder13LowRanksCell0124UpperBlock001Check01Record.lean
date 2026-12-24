module

public import FiniteTopologyOrder13LowRanksCell0124UpperBlock001Data
public import FiniteTopologyPinnedWeightIncidenceFirstUpper

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0124.UpperBlock001

open Order13LowRanksCell0124

def routePatchRecord :
    WeightedOrbitCertificate := upperPart00[0]'(by decide)

theorem routePatchInputs :
    checkWeightOrbitInputs blockMiddle blockOptions blockEuler routePatchRecord = true := by
  decide +kernel

#print axioms routePatchInputs

end Order13LowRanksCell0124.UpperBlock001

end FiniteTopology
