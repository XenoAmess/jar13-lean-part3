module

public import FiniteTopologyOrder13LowRanksCell0109UpperBlock010Check00Part00
public import FiniteTopologyOrder13LowRanksCell0109UpperBlock010Check00Part01
public import FiniteTopologyOrder13LowRanksCell0109UpperBlock010Check00Part02Item00
public import FiniteTopologyOrder13LowRanksCell0109UpperBlock010Check00Part02Item01
public import FiniteTopologyOrder13LowRanksCell0109UpperBlock010Check00Part02Item02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.UpperBlock010

open Order13LowRanksCell0109

theorem upperPart00_checked : upperPart00.all (checkUnfilteredWeightedOrbitCertificate 13 4 blockMiddle blockOptions blockEuler targets) = true := by
  change ((checkUnfilteredWeightedOrbitCertificate 13 4 blockMiddle blockOptions blockEuler targets) (upperPart00[0]'(by decide)) && ((checkUnfilteredWeightedOrbitCertificate 13 4 blockMiddle blockOptions blockEuler targets) (upperPart00[1]'(by decide)) && ((checkUnfilteredWeightedOrbitCertificate 13 4 blockMiddle blockOptions blockEuler targets) (upperPart00[2]'(by decide)) && (true)))) = true
  simp only [upperPart00_item00_checked, upperPart00_item01_checked, upperPart00_item02_checked, Bool.true_and]

#print axioms upperPart00_checked

end Order13LowRanksCell0109.UpperBlock010

end FiniteTopology
