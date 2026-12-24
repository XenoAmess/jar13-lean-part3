module

public import FiniteTopologyOrder13RankSevenCell0021UpperBlock006Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0021.UpperBlock006

open Order13RankSevenCell0021

theorem upperPart03_item02_checked :
    (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart03[2]'(by decide)) = true := by
  decide +kernel

#print axioms upperPart03_item02_checked

end Order13RankSevenCell0021.UpperBlock006

end FiniteTopology
