module

public import FiniteTopologyOrder13LowerDomainCell10124CachedInputs
public import FiniteTopologyOrder13LowRanksCell0124UpperBlockCoverGroup000
public import FiniteTopologyOrder13LowRanksCell0124UpperBlockCoverGroup001
public import FiniteTopologyOrder13LowRanksCell0124UpperBlockCoverGroup002
public import FiniteTopologyOrder13LowRanksCell0124UpperBlockCoverGroup003

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0124.UpperBlockCover

def lowerRoster : List Rows := group000 ++ group001 ++ group002 ++ group003

theorem lowerRoster_covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates Order13LowRanksCell0124.blockMiddle lowerRoster := by
  simpa only [lowerRoster, List.append_assoc] using CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (group000_covered) group001_covered) group002_covered) group003_covered

theorem lowerTargetsExact : order13Cell10124LowerCachedTargets = lowerRoster.toArray := by
  rfl

#print axioms lowerRoster_covered
#print axioms lowerTargetsExact

end Order13LowRanksCell0124.UpperBlockCover

end FiniteTopology
