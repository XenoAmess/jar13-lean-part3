module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock010

open Order13LowRanksCell0112

theorem witnessesPart32_checked : witnessesPart32.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart32_checked

theorem witnessesPart33_checked : witnessesPart33.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart33_checked

theorem witnessesPart34_checked : witnessesPart34.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart34_checked

theorem witnessesPart35_checked : witnessesPart35.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart35_checked

end Order13LowRanksCell0112.UpperBlock010

end FiniteTopology
