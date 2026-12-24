module

public import FiniteTopologyOrder13LowRanksCell0484UpperBlock011Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0484.UpperBlock011

open Order13LowRanksCell0484

theorem upperPart01_checked : upperPart01.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart01_checked

theorem upperPart02_checked : upperPart02.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart02_checked

end Order13LowRanksCell0484.UpperBlock011

end FiniteTopology
