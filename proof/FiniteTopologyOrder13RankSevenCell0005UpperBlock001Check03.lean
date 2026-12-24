module

public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0005.UpperBlock001

open Order13RankSevenCell0005

theorem upperPart03_checked : upperPart03.all (checkWeightedOrbitCertificate 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart03_checked

end Order13RankSevenCell0005.UpperBlock001

end FiniteTopology
