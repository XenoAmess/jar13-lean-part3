module

public import FiniteTopologyOrder13RankSevenCell0023UpperBlock003Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0023.UpperBlock003

open Order13RankSevenCell0023

theorem upperPart04_item01_checked :
    (checkWeightedOrbitCertificate 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart04[1]'(by decide)) = true := by
  decide +kernel

#print axioms upperPart04_item01_checked

end Order13RankSevenCell0023.UpperBlock003

end FiniteTopology
