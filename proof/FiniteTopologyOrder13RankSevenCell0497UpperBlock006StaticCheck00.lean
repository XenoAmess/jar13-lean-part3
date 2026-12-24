module

public import FiniteTopologyOrder13RankSevenCell0497UpperBlock006StaticCheck00Part00
public import FiniteTopologyOrder13RankSevenCell0497UpperBlock006StaticCheck00Part01
public import FiniteTopologyOrder13RankSevenCell0497UpperBlock006StaticCheck00Part02
public import FiniteTopologyOrder13RankSevenCell0497UpperBlock006StaticCheck00Part03Item00
public import FiniteTopologyOrder13RankSevenCell0497UpperBlock006StaticCheck00Part03Item01
public import FiniteTopologyOrder13RankSevenCell0497UpperBlock006StaticCheck00Part03Item02
public import FiniteTopologyOrder13RankSevenCell0497UpperBlock006StaticCheck00Part03Item03

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0497.UpperBlock006Static

open Order13RankSevenCell0497

theorem upperPart00_checked : upperPart00.all (checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
  change ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart00[0]'(by decide)) && ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart00[1]'(by decide)) && ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart00[2]'(by decide)) && ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart00[3]'(by decide)) && (true))))) = true
  simp only [upperPart00_item00_checked, upperPart00_item01_checked, upperPart00_item02_checked, upperPart00_item03_checked, Bool.true_and]

#print axioms upperPart00_checked

end Order13RankSevenCell0497.UpperBlock006Static

end FiniteTopology
