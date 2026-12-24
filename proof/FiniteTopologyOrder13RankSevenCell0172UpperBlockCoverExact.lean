module

public import FiniteTopologyOrder13LowerDomainCell172CachedInputs
public import FiniteTopologyOrder13RankSevenCell0172UpperBlockCoverGroup000
public import FiniteTopologyOrder13RankSevenCell0172UpperBlockCoverGroup001
public import FiniteTopologyOrder13RankSevenCell0172UpperBlockCoverGroup002

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0172.UpperBlockCover

def lowerRoster : List Rows := group000 ++ group001 ++ group002

theorem lowerRoster_covered : CoveredWeakLocalOrbitBank 13 3 3 Order13.certificates Order13RankSevenCell0172.blockMiddle lowerRoster := by
  simpa only [lowerRoster, List.append_assoc] using CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (group000_covered) group001_covered) group002_covered

theorem lowerTargetsExact : order13Cell172LowerCachedTargets = lowerRoster.toArray := by
  rfl

#print axioms lowerRoster_covered
#print axioms lowerTargetsExact

end Order13RankSevenCell0172.UpperBlockCover

end FiniteTopology
