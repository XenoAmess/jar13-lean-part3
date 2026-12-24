module

public import FiniteTopologyOrder13LowRanksCell0350UpperBlock006Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0350.UpperBlock006

open Order13LowRanksCell0350

theorem upperPart02_checked : upperPart02.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart02_checked

end Order13LowRanksCell0350.UpperBlock006

end FiniteTopology
