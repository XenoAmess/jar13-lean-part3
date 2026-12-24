module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock010

open Order13LowRanksCell0112

theorem witnessesPart36_checked : witnessesPart36.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart36_checked

theorem witnessesPart37_checked : witnessesPart37.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart37_checked

theorem witnessesPart38_checked : witnessesPart38.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart38_checked

theorem witnessesPart39_checked : witnessesPart39.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart39_checked

end Order13LowRanksCell0112.UpperBlock010

end FiniteTopology
