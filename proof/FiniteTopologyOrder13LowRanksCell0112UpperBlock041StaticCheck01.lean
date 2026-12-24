module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock041StaticData

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock041Static

open Order13LowRanksCell0112

theorem witnessesPart04_checked : witnessesPart04.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart04_checked

theorem witnessesPart05_checked : witnessesPart05.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart05_checked

theorem witnessesPart06_checked : witnessesPart06.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart06_checked

theorem witnessesPart07_checked : witnessesPart07.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart07_checked

end Order13LowRanksCell0112.UpperBlock041Static

end FiniteTopology
