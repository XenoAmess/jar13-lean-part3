module

public import FiniteTopologyOrder13RankSevenCell0021UpperBlock005Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0021.UpperBlock005

open Order13RankSevenCell0021

theorem upperPart04_item02_checked :
    (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart04[2]'(by decide)) = true := by
  decide +kernel

#print axioms upperPart04_item02_checked

end Order13RankSevenCell0021.UpperBlock005

end FiniteTopology
