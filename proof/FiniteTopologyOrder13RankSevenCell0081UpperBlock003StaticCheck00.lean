module

public import FiniteTopologyOrder13RankSevenCell0081UpperBlock003StaticData

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0081.UpperBlock003Static

open Order13RankSevenCell0081

theorem upperPart00_checked : upperPart00.all (checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart00_checked

theorem upperPart01_checked : upperPart01.all (checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart01_checked

theorem upperPart02_checked : upperPart02.all (checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart02_checked

theorem upperPart03_checked : upperPart03.all (checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart03_checked

end Order13RankSevenCell0081.UpperBlock003Static

end FiniteTopology
