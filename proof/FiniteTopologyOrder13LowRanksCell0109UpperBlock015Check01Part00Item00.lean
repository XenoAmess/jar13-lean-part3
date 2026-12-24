module

public import FiniteTopologyOrder13LowRanksCell0109UpperBlock015Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.UpperBlock015

open Order13LowRanksCell0109

theorem upperPart01_item00_checked :
    (checkUnfilteredWeightedOrbitCertificate 13 4 blockMiddle blockOptions blockEuler targets) (upperPart01[0]'(by decide)) = true := by
  decide +kernel

#print axioms upperPart01_item00_checked

end Order13LowRanksCell0109.UpperBlock015

end FiniteTopology
