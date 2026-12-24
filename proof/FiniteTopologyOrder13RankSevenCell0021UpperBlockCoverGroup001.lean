module

public import FiniteTopologyOrder13RankSevenCell0021UpperBlock008

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0021.UpperBlockCover

def group001 : List Rows := Order13RankSevenCell0021.UpperBlock008.bottomRoster

theorem group001_covered : CoveredWeakLocalOrbitBank 13 3 3 Order13.certificates Order13RankSevenCell0021.blockMiddle group001 := by
  simpa only [group001, List.append_assoc] using Order13RankSevenCell0021.UpperBlock008.covered

#print axioms group001_covered

end Order13RankSevenCell0021.UpperBlockCover

end FiniteTopology
