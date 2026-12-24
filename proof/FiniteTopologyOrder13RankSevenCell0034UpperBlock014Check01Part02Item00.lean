module

public import FiniteTopologyOrder13RankSevenCell0034UpperBlock014Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0034.UpperBlock014

open Order13RankSevenCell0034

theorem upperPart01_item00_checked :
    (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart01[0]'(by decide)) = true := by
  decide +kernel

#print axioms upperPart01_item00_checked

end Order13RankSevenCell0034.UpperBlock014

end FiniteTopology
