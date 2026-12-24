module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock037Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock037

open Order13LowRanksCell0112

theorem witnessesPart08_checked : witnessesPart08.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart08_checked

theorem witnessesPart09_checked : witnessesPart09.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart09_checked

theorem witnessesPart10_checked : witnessesPart10.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart10_checked

theorem witnessesPart11_checked : witnessesPart11.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart11_checked

end Order13LowRanksCell0112.UpperBlock037

end FiniteTopology
