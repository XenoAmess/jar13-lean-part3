module

public import FiniteTopologyOrder13LowRanksCell0109UpperBlock006Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.UpperBlock006

open Order13LowRanksCell0109

theorem upperPart00_item00_checked :
    (checkUnfilteredWeightedOrbitCertificate 13 4 blockMiddle blockOptions blockEuler targets) (upperPart00[0]'(by decide)) = true := by
  decide +kernel

#print axioms upperPart00_item00_checked

end Order13LowRanksCell0109.UpperBlock006

end FiniteTopology
