module

public import FiniteTopologyOrder13RankSevenCell0081UpperBlock001Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0081.UpperBlock001

open Order13RankSevenCell0081

theorem upperPart00_checked : upperPart00.all (checkWeightedOrbitCertificate 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart00_checked

end Order13RankSevenCell0081.UpperBlock001

end FiniteTopology
