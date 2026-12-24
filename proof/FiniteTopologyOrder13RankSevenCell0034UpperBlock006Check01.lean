module

public import FiniteTopologyOrder13RankSevenCell0034UpperBlock006Check01Part00Item00
public import FiniteTopologyOrder13RankSevenCell0034UpperBlock006Check01Part00Item01
public import FiniteTopologyOrder13RankSevenCell0034UpperBlock006Check01Part00Item02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0034.UpperBlock006

open Order13RankSevenCell0034

theorem upperPart00_checked : upperPart00.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
  change ((checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart00[0]'(by decide)) && ((checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart00[1]'(by decide)) && ((checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) (upperPart00[2]'(by decide)) && (true)))) = true
  simp only [upperPart00_item00_checked, upperPart00_item01_checked, upperPart00_item02_checked, Bool.true_and]

#print axioms upperPart00_checked

end Order13RankSevenCell0034.UpperBlock006

end FiniteTopology
