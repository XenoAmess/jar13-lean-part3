module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock010

open Order13LowRanksCell0112

theorem witnessesPart20_checked : witnessesPart20.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart20_checked

theorem witnessesPart21_checked : witnessesPart21.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart21_checked

theorem witnessesPart22_checked : witnessesPart22.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart22_checked

theorem witnessesPart23_checked : witnessesPart23.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart23_checked

end Order13LowRanksCell0112.UpperBlock010

end FiniteTopology
