module

public import FiniteTopologyOrder13LowerDomainCell034CachedInputs
public import FiniteTopologyOrder13RankSevenCell0034UpperBlockCoverGroup000
public import FiniteTopologyOrder13RankSevenCell0034UpperBlockCoverGroup001

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0034.UpperBlockCover

def lowerRoster : List Rows := group000 ++ group001

theorem lowerRoster_covered : CoveredWeakLocalOrbitBank 13 3 3 Order13.certificates Order13RankSevenCell0034.blockMiddle lowerRoster := by
  simpa only [lowerRoster, List.append_assoc] using CoveredWeakLocalOrbitBank.append (group000_covered) group001_covered

theorem lowerTargetsExact : order13Cell034LowerCachedTargets = lowerRoster.toArray := by
  rfl

#print axioms lowerRoster_covered
#print axioms lowerTargetsExact

end Order13RankSevenCell0034.UpperBlockCover

end FiniteTopology
