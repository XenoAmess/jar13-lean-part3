module

public import FiniteTopologyOrder13LowerDomainCell023CachedInputs
public import FiniteTopologyOrder13RankSevenCell0023UpperBlockCoverGroup000

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0023.UpperBlockCover

def lowerRoster : List Rows := group000

theorem lowerRoster_covered : CoveredWeakLocalOrbitBank 13 3 3 Order13.certificates Order13RankSevenCell0023.blockMiddle lowerRoster := by
  simpa only [lowerRoster, List.append_assoc] using group000_covered

theorem lowerTargetsExact : order13Cell023LowerCachedTargets = lowerRoster.toArray := by
  rfl

#print axioms lowerRoster_covered
#print axioms lowerTargetsExact

end Order13RankSevenCell0023.UpperBlockCover

end FiniteTopology
