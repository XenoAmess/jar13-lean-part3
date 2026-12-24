module

public import FiniteTopologyOrder13LowRanksCell0350UpperBlock008Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0350.UpperBlock008

open Order13LowRanksCell0350

theorem witnessesPart04_checked : witnessesPart04.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart04_checked

theorem witnessesPart05_checked : witnessesPart05.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart05_checked

theorem witnessesPart06_checked : witnessesPart06.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart06_checked

theorem upperPart00_checked : upperPart00.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart00_checked

end Order13LowRanksCell0350.UpperBlock008

end FiniteTopology
