module

public import FiniteTopologyOrder13RankSevenCell0172UpperBlock018Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0172.UpperBlock018

open Order13RankSevenCell0172

theorem upperPart01_checked : upperPart01.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart01_checked

end Order13RankSevenCell0172.UpperBlock018

end FiniteTopology
