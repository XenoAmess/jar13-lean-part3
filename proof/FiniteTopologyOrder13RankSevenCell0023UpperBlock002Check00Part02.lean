module

public import FiniteTopologyOrder13RankSevenCell0023UpperBlock002Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0023.UpperBlock002

open Order13RankSevenCell0023

theorem witnessesPart02_checked :
    witnessesPart02.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart02_checked

end Order13RankSevenCell0023.UpperBlock002

end FiniteTopology
