module

public import FiniteTopologyOrder13LowRanksCell0046UpperBlock013Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.UpperBlock013

open Order13LowRanksCell0046

theorem upperPart01_checked : upperPart01.all (checkUnfilteredWeightedOrbitCertificate 13 4 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart01_checked

end Order13LowRanksCell0046.UpperBlock013

end FiniteTopology
