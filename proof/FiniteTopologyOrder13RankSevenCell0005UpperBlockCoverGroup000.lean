module

public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock002

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0005.UpperBlockCover

def group000 : List Rows := Order13RankSevenCell0005.UpperBlock000.bottomRoster ++ Order13RankSevenCell0005.UpperBlock001.bottomRoster ++ Order13RankSevenCell0005.UpperBlock002.bottomRoster

theorem group000_covered : CoveredWeakLocalOrbitBank 13 3 3 Order13.certificates Order13RankSevenCell0005.blockMiddle group000 := by
  simpa only [group000, List.append_assoc] using CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (Order13RankSevenCell0005.UpperBlock000.covered) Order13RankSevenCell0005.UpperBlock001.covered) Order13RankSevenCell0005.UpperBlock002.covered

#print axioms group000_covered

end Order13RankSevenCell0005.UpperBlockCover

end FiniteTopology
