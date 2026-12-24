module

public import FiniteTopologyOrder13RankSevenCell0021UpperBlock004Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0021.UpperBlock004

open Order13RankSevenCell0021

theorem upperPart00_checked : upperPart00.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart00_checked

end Order13RankSevenCell0021.UpperBlock004

end FiniteTopology
