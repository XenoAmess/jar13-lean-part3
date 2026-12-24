module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock002Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock002

open Order13LowRanksCell0112

theorem witnessesPart28_checked : witnessesPart28.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart28_checked

theorem witnessesPart29_checked : witnessesPart29.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart29_checked

theorem witnessesPart30_checked : witnessesPart30.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart30_checked

theorem witnessesPart31_checked : witnessesPart31.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart31_checked

end Order13LowRanksCell0112.UpperBlock002

end FiniteTopology
