module

public import FiniteTopologyOrder13LowRanksCell0110UpperBlock058Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0110.UpperBlock058

open Order13LowRanksCell0110

theorem witnessesPart00_checked : witnessesPart00.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart00_checked

theorem witnessesPart01_checked : witnessesPart01.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart01_checked

theorem upperPart00_checked : upperPart00.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart00_checked

theorem upperPart01_checked : upperPart01.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart01_checked

end Order13LowRanksCell0110.UpperBlock058

end FiniteTopology
