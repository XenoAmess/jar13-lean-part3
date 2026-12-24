module

public import FiniteTopologyOrder13RankSevenCell0081UpperBlock002StaticData

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0081.UpperBlock002Static

open Order13RankSevenCell0081

theorem upperPart00_item00_checked :
    (checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart00[0]'(by decide)) = true := by
  decide +kernel

#print axioms upperPart00_item00_checked

end Order13RankSevenCell0081.UpperBlock002Static

end FiniteTopology
