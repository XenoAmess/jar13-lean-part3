module

public import FiniteTopologyOrder13RankSevenCell0021UpperBlock006Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0021.UpperBlock006

open Order13RankSevenCell0021

theorem upperPart01_item01_checked :
    (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart01[1]'(by decide)) = true := by
  decide +kernel

#print axioms upperPart01_item01_checked

end Order13RankSevenCell0021.UpperBlock006

end FiniteTopology
