module

public import FiniteTopologyOrder13RankSevenCell0023UpperBlock004Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0023.UpperBlock004

open Order13RankSevenCell0023

theorem upperPart01_item02_checked :
    (checkWeightedOrbitCertificate 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart01[2]'(by decide)) = true := by
  decide +kernel

#print axioms upperPart01_item02_checked

end Order13RankSevenCell0023.UpperBlock004

end FiniteTopology
