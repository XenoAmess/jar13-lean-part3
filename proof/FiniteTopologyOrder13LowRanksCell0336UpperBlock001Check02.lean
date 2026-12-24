module

public import FiniteTopologyOrder13LowRanksCell0336UpperBlock001Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0336.UpperBlock001

open Order13LowRanksCell0336

theorem upperPart04_checked : upperPart04.all (checkWeightedOrbitCertificate 13 4 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart04_checked

end Order13LowRanksCell0336.UpperBlock001

end FiniteTopology
