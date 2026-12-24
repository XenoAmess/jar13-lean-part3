module

public import FiniteTopologyOrder13LowRanksCell0109UpperBlock006Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.UpperBlock006

open Order13LowRanksCell0109

theorem witnessesPart01_checked :
    witnessesPart01.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart01_checked

end Order13LowRanksCell0109.UpperBlock006

end FiniteTopology
