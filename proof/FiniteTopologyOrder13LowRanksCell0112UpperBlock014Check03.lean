module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock014Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock014

open Order13LowRanksCell0112

theorem witnessesPart12_checked : witnessesPart12.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart12_checked

theorem witnessesPart13_checked : witnessesPart13.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart13_checked

theorem witnessesPart14_checked : witnessesPart14.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart14_checked

theorem upperPart00_checked : upperPart00.all (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart00_checked

end Order13LowRanksCell0112.UpperBlock014

end FiniteTopology
