module

public import FiniteTopologyOrder13RankSevenCell0005UpperBlock002Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0005.UpperBlock002

open Order13RankSevenCell0005

theorem upperPart05_checked : upperPart05.all (checkWeightedOrbitCertificate 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart05_checked

end Order13RankSevenCell0005.UpperBlock002

end FiniteTopology
