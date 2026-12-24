module

public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0021.UpperBlock007

open Order13RankSevenCell0021

theorem upperPart00_item00_checked :
    (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart00[0]'(by decide)) = true := by
  decide +kernel

#print axioms upperPart00_item00_checked

end Order13RankSevenCell0021.UpperBlock007

end FiniteTopology
