module

public import FiniteTopologyOrder13RankSevenCell0497UpperBlock007StaticData

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0497.UpperBlock007Static

open Order13RankSevenCell0497

theorem upperPart01_checked : upperPart01.all (checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart01_checked

end Order13RankSevenCell0497.UpperBlock007Static

end FiniteTopology
