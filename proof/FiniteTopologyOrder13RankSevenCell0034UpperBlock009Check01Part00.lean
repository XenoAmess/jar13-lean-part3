module

public import FiniteTopologyOrder13RankSevenCell0034UpperBlock009Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0034.UpperBlock009

open Order13RankSevenCell0034

theorem witnessesPart04_checked :
    witnessesPart04.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart04_checked

end Order13RankSevenCell0034.UpperBlock009

end FiniteTopology
