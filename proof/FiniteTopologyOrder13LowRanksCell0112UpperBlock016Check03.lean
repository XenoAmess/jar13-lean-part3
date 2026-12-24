module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock016Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock016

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

theorem witnessesPart15_checked : witnessesPart15.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart15_checked

end Order13LowRanksCell0112.UpperBlock016

end FiniteTopology
