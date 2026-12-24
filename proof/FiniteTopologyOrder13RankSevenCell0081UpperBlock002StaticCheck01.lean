module

public import FiniteTopologyOrder13RankSevenCell0081UpperBlock002StaticCheck01Part00
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock002StaticCheck01Part01Item00
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock002StaticCheck01Part01Item01
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock002StaticCheck01Part01Item02
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock002StaticCheck01Part01Item03
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock002StaticCheck01Part02Item00
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock002StaticCheck01Part02Item01
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock002StaticCheck01Part02Item02
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock002StaticCheck01Part02Item03
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock002StaticCheck01Part03Item00
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock002StaticCheck01Part03Item01
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock002StaticCheck01Part03Item02
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock002StaticCheck01Part03Item03

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0081.UpperBlock002Static

open Order13RankSevenCell0081

theorem upperPart00_checked : upperPart00.all (checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
  change ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart00[0]'(by decide)) && ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart00[1]'(by decide)) && ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart00[2]'(by decide)) && ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart00[3]'(by decide)) && (true))))) = true
  simp only [upperPart00_item00_checked, upperPart00_item01_checked, upperPart00_item02_checked, upperPart00_item03_checked, Bool.true_and]

#print axioms upperPart00_checked

theorem upperPart01_checked : upperPart01.all (checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
  change ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart01[0]'(by decide)) && ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart01[1]'(by decide)) && ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart01[2]'(by decide)) && ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart01[3]'(by decide)) && (true))))) = true
  simp only [upperPart01_item00_checked, upperPart01_item01_checked, upperPart01_item02_checked, upperPart01_item03_checked, Bool.true_and]

#print axioms upperPart01_checked

theorem upperPart02_checked : upperPart02.all (checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
  change ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart02[0]'(by decide)) && ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart02[1]'(by decide)) && ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart02[2]'(by decide)) && ((checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) (upperPart02[3]'(by decide)) && (true))))) = true
  simp only [upperPart02_item00_checked, upperPart02_item01_checked, upperPart02_item02_checked, upperPart02_item03_checked, Bool.true_and]

#print axioms upperPart02_checked

end Order13RankSevenCell0081.UpperBlock002Static

end FiniteTopology
