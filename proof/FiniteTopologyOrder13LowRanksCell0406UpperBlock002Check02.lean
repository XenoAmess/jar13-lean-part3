module

public import FiniteTopologyOrder13LowRanksCell0406UpperBlock002Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0406.UpperBlock002

open Order13LowRanksCell0406

theorem upperPart01_checked : upperPart01.all (checkWeightedOrbitCertificate 13 4 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart01_checked

end Order13LowRanksCell0406.UpperBlock002

end FiniteTopology
