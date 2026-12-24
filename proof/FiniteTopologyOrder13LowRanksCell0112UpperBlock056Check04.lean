module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock056Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock056

open Order13LowRanksCell0112

theorem witnessesPart16_checked : witnessesPart16.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart16_checked

theorem witnessesPart17_checked : witnessesPart17.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart17_checked

theorem witnessesPart18_checked : witnessesPart18.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart18_checked

theorem witnessesPart19_checked : witnessesPart19.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart19_checked

end Order13LowRanksCell0112.UpperBlock056

end FiniteTopology
