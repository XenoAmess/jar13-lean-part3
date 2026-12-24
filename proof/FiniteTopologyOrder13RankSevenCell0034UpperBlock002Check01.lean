module

public import FiniteTopologyOrder13RankSevenCell0034UpperBlock002Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0034.UpperBlock002

open Order13RankSevenCell0034

theorem upperPart00_checked : upperPart00.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart00_checked

end Order13RankSevenCell0034.UpperBlock002

end FiniteTopology
