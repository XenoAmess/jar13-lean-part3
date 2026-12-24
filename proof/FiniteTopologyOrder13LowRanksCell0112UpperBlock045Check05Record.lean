module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock045Data
public import FiniteTopologyPinnedWeightIncidenceFirstUpper

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock045

open Order13LowRanksCell0112

def routePatchRecord :
    WeightedOrbitCertificate := upperPart00[0]'(by decide)

theorem routePatchInputs :
    checkWeightOrbitInputs blockMiddle blockOptions blockEuler routePatchRecord = true := by
  decide +kernel

#print axioms routePatchInputs

end Order13LowRanksCell0112.UpperBlock045

end FiniteTopology
