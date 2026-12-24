module

public import FiniteTopologyOrder13RankSevenCell0034UpperBlock006Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0034.UpperBlock006

open Order13RankSevenCell0034

theorem upperPart00_item01_checked :
    (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart00[1]'(by decide)) = true := by
  decide +kernel

#print axioms upperPart00_item01_checked

end Order13RankSevenCell0034.UpperBlock006

end FiniteTopology
