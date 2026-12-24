module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock010

open Order13LowRanksCell0112

theorem witnessesPart24_checked : witnessesPart24.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart24_checked

theorem witnessesPart25_checked : witnessesPart25.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart25_checked

theorem witnessesPart26_checked : witnessesPart26.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart26_checked

theorem witnessesPart27_checked : witnessesPart27.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart27_checked

end Order13LowRanksCell0112.UpperBlock010

end FiniteTopology
