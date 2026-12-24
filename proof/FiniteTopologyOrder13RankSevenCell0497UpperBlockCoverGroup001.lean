module

public import FiniteTopologyOrder13RankSevenCell0497UpperBlock008Static

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0497.UpperBlockCover

def group001 : List Rows := Order13RankSevenCell0497.UpperBlock008Static.bottomRoster

theorem group001_covered : CoveredWeakLocalOrbitBank 13 3 3 Order13.certificates Order13RankSevenCell0497.blockMiddle group001 := by
  simpa only [group001, List.append_assoc] using Order13RankSevenCell0497.UpperBlock008Static.covered

#print axioms group001_covered

end Order13RankSevenCell0497.UpperBlockCover

end FiniteTopology
