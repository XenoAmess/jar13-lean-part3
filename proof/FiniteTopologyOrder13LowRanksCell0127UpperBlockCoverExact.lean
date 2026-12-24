module

public import FiniteTopologyOrder13LowerDomainCell10127CachedInputs
public import FiniteTopologyOrder13LowRanksCell0127UpperBlockCoverGroup000
public import FiniteTopologyOrder13LowRanksCell0127UpperBlockCoverGroup001

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0127.UpperBlockCover

def lowerRoster : List Rows := group000 ++ group001

theorem lowerRoster_covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates Order13LowRanksCell0127.blockMiddle lowerRoster := by
  simpa only [lowerRoster, List.append_assoc] using CoveredWeakLocalOrbitBank.append (group000_covered) group001_covered

theorem lowerTargetsExact : order13Cell10127LowerCachedTargets = lowerRoster.toArray := by
  rfl

#print axioms lowerRoster_covered
#print axioms lowerTargetsExact

end Order13LowRanksCell0127.UpperBlockCover

end FiniteTopology
