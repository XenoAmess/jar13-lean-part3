module

public import FiniteTopologyOrder13RankSevenCell0023UpperBlock001Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0023.UpperBlock001

open Order13RankSevenCell0023

theorem upperPart02_item01_checked :
    (checkWeightedOrbitCertificate 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart02[1]'(by decide)) = true := by
  decide +kernel

#print axioms upperPart02_item01_checked

end Order13RankSevenCell0023.UpperBlock001

end FiniteTopology
