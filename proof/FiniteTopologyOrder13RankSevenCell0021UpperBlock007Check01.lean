module

public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Check01Part00Item00
public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Check01Part00Item01
public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Check01Part00Item02
public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Check01Part00Item03
public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Check01Part01Item00
public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Check01Part01Item01
public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Check01Part01Item02
public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Check01Part01Item03
public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Check01Part02Item00
public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Check01Part02Item01
public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Check01Part02Item02
public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Check01Part02Item03
public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Check01Part03Item00
public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Check01Part03Item01
public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Check01Part03Item02
public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Check01Part03Item03

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0021.UpperBlock007

open Order13RankSevenCell0021

theorem upperPart00_checked : upperPart00.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
  change ((checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart00[0]'(by decide)) && ((checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart00[1]'(by decide)) && ((checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart00[2]'(by decide)) && ((checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart00[3]'(by decide)) && (true))))) = true
  simp only [upperPart00_item00_checked, upperPart00_item01_checked, upperPart00_item02_checked, upperPart00_item03_checked, Bool.true_and]

#print axioms upperPart00_checked

theorem upperPart01_checked : upperPart01.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
  change ((checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart01[0]'(by decide)) && ((checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart01[1]'(by decide)) && ((checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart01[2]'(by decide)) && ((checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart01[3]'(by decide)) && (true))))) = true
  simp only [upperPart01_item00_checked, upperPart01_item01_checked, upperPart01_item02_checked, upperPart01_item03_checked, Bool.true_and]

#print axioms upperPart01_checked

theorem upperPart02_checked : upperPart02.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
  change ((checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart02[0]'(by decide)) && ((checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart02[1]'(by decide)) && ((checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart02[2]'(by decide)) && ((checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart02[3]'(by decide)) && (true))))) = true
  simp only [upperPart02_item00_checked, upperPart02_item01_checked, upperPart02_item02_checked, upperPart02_item03_checked, Bool.true_and]

#print axioms upperPart02_checked

theorem upperPart03_checked : upperPart03.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
  change ((checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart03[0]'(by decide)) && ((checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart03[1]'(by decide)) && ((checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart03[2]'(by decide)) && ((checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart03[3]'(by decide)) && (true))))) = true
  simp only [upperPart03_item00_checked, upperPart03_item01_checked, upperPart03_item02_checked, upperPart03_item03_checked, Bool.true_and]

#print axioms upperPart03_checked

end Order13RankSevenCell0021.UpperBlock007

end FiniteTopology
