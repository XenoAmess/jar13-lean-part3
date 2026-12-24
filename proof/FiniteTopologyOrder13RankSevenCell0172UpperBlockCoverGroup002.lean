module

public import FiniteTopologyOrder13RankSevenCell0172UpperBlock016
public import FiniteTopologyOrder13RankSevenCell0172UpperBlock017
public import FiniteTopologyOrder13RankSevenCell0172UpperBlock018
public import FiniteTopologyOrder13RankSevenCell0172UpperBlock019

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0172.UpperBlockCover

def group002 : List Rows := Order13RankSevenCell0172.UpperBlock016.bottomRoster ++ Order13RankSevenCell0172.UpperBlock017.bottomRoster ++ Order13RankSevenCell0172.UpperBlock018.bottomRoster ++ Order13RankSevenCell0172.UpperBlock019.bottomRoster

theorem group002_covered : CoveredWeakLocalOrbitBank 13 3 3 Order13.certificates Order13RankSevenCell0172.blockMiddle group002 := by
  simpa only [group002, List.append_assoc] using CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (Order13RankSevenCell0172.UpperBlock016.covered) Order13RankSevenCell0172.UpperBlock017.covered) Order13RankSevenCell0172.UpperBlock018.covered) Order13RankSevenCell0172.UpperBlock019.covered

#print axioms group002_covered

end Order13RankSevenCell0172.UpperBlockCover

end FiniteTopology
