module

public import FiniteTopologyOrder13RankSevenCell0081UpperBlock000StaticData

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0081.UpperBlock000Static

open Order13RankSevenCell0081

theorem witnessesPart04_checked : witnessesPart04.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart04_checked

theorem upperPart00_checked : upperPart00.all (checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart00_checked

theorem upperPart01_checked : upperPart01.all (checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart01_checked

end Order13RankSevenCell0081.UpperBlock000Static

end FiniteTopology
