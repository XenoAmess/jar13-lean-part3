module

public import FiniteTopologyOrder13LowRanksCell0109UpperBlock012Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.UpperBlock012

open Order13LowRanksCell0109

theorem upperPart01_item01_checked :
    (checkUnfilteredWeightedOrbitCertificate 13 4 blockMiddle blockOptions blockEuler targets) (upperPart01[1]'(by decide)) = true := by
  decide +kernel

#print axioms upperPart01_item01_checked

end Order13LowRanksCell0109.UpperBlock012

end FiniteTopology
