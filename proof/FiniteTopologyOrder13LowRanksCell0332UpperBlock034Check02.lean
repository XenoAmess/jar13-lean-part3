module

public import FiniteTopologyOrder13LowRanksCell0332UpperBlock034Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0332.UpperBlock034

open Order13LowRanksCell0332

theorem upperPart03_checked : upperPart03.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart03_checked

theorem upperPart04_checked : upperPart04.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart04_checked

end Order13LowRanksCell0332.UpperBlock034

end FiniteTopology
