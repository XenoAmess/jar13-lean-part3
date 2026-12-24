module

public import FiniteTopologyOrder13LowRanksCell0046UpperBlock025Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.UpperBlock025

open Order13LowRanksCell0046

theorem upperPart02_checked : upperPart02.all (checkUnfilteredWeightedOrbitCertificate 13 4 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart02_checked

theorem upperPart03_checked : upperPart03.all (checkUnfilteredWeightedOrbitCertificate 13 4 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart03_checked

end Order13LowRanksCell0046.UpperBlock025

end FiniteTopology
