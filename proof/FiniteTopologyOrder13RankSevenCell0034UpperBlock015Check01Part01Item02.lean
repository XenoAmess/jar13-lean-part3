module

public import FiniteTopologyOrder13RankSevenCell0034UpperBlock015Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0034.UpperBlock015

open Order13RankSevenCell0034

theorem upperPart01_item02_checked :
    (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart01[2]'(by decide)) = true := by
  decide +kernel

#print axioms upperPart01_item02_checked

end Order13RankSevenCell0034.UpperBlock015

end FiniteTopology
