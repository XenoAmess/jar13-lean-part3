module

public import FiniteTopologyOrder13LowRanksCell0110UpperBlock001Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0110.UpperBlock001

open Order13LowRanksCell0110

theorem upperPart00_checked : upperPart00.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart00_checked

end Order13LowRanksCell0110.UpperBlock001

end FiniteTopology
