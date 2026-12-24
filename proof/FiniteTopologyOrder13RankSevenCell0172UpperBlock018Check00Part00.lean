module

public import FiniteTopologyOrder13RankSevenCell0172UpperBlock018Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0172.UpperBlock018

open Order13RankSevenCell0172

theorem witnessesPart00_checked :
    witnessesPart00.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart00_checked

end Order13RankSevenCell0172.UpperBlock018

end FiniteTopology
