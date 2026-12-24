module

public import FiniteTopologyOrder13LowRanksCell0046UpperBlock008Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.UpperBlock008

open Order13LowRanksCell0046

theorem upperPart00_checked : upperPart00.all (checkUnfilteredWeightedOrbitCertificate 13 4 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart00_checked

end Order13LowRanksCell0046.UpperBlock008

end FiniteTopology
