module

public import FiniteTopologyOrder13RankSevenCell0081UpperBlock004StaticCheck01Part00Item00
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock004StaticCheck01Part00Item01
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock004StaticCheck01Part00Item02
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock004StaticCheck01Part00Item03
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock004StaticCheck01Part01Item00
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock004StaticCheck01Part01Item01
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock004StaticCheck01Part01Item02
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock004StaticCheck01Part01Item03

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0081.UpperBlock004Static

open Order13RankSevenCell0081

theorem upperPart03_checked : upperPart03.all (checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
  change ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart03[0]'(by decide)) && ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart03[1]'(by decide)) && ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart03[2]'(by decide)) && ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart03[3]'(by decide)) && (true))))) = true
  simp only [upperPart03_item00_checked, upperPart03_item01_checked, upperPart03_item02_checked, upperPart03_item03_checked, Bool.true_and]

#print axioms upperPart03_checked

theorem upperPart04_checked : upperPart04.all (checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
  change ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart04[0]'(by decide)) && ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart04[1]'(by decide)) && ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart04[2]'(by decide)) && ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart04[3]'(by decide)) && (true))))) = true
  simp only [upperPart04_item00_checked, upperPart04_item01_checked, upperPart04_item02_checked, upperPart04_item03_checked, Bool.true_and]

#print axioms upperPart04_checked

end Order13RankSevenCell0081.UpperBlock004Static

end FiniteTopology
