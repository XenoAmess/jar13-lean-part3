module

public import FiniteTopologyOrder13RankSevenCell0497UpperBlock006StaticData

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0497.UpperBlock006Static

open Order13RankSevenCell0497

theorem witnessesPart01_checked :
    witnessesPart01.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart01_checked

end Order13RankSevenCell0497.UpperBlock006Static

end FiniteTopology
