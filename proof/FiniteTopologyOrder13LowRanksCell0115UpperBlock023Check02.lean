module

public import FiniteTopologyOrder13LowRanksCell0115UpperBlock023Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0115.UpperBlock023

open Order13LowRanksCell0115

theorem upperPart00_checked : upperPart00.all (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart00_checked

theorem upperPart01_checked : upperPart01.all (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart01_checked

end Order13LowRanksCell0115.UpperBlock023

end FiniteTopology
