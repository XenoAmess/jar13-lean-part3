module

public import FiniteTopologyOrder13RankSevenCell0081UpperBlock004StaticData

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0081.UpperBlock004Static

open Order13RankSevenCell0081

theorem upperPart04_item02_checked :
    (checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart04[2]'(by decide)) = true := by
  decide +kernel

#print axioms upperPart04_item02_checked

end Order13RankSevenCell0081.UpperBlock004Static

end FiniteTopology
