module

public import FiniteTopologyOrder13LowerDomainCell10336CachedInputs
public import FiniteTopologyOrder13LowRanksCell0336UpperBlockCoverGroup000
public import FiniteTopologyOrder13LowRanksCell0336UpperBlockCoverGroup001
public import FiniteTopologyOrder13LowRanksCell0336UpperBlockCoverGroup002
public import FiniteTopologyOrder13LowRanksCell0336UpperBlockCoverGroup003

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0336.UpperBlockCover

def lowerRoster : List Rows := group000 ++ group001 ++ group002 ++ group003

theorem lowerRoster_covered : CoveredWeakLocalOrbitBank 13 4 3 Order13.certificates Order13LowRanksCell0336.blockMiddle lowerRoster := by
  simpa only [lowerRoster, List.append_assoc] using CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (group000_covered) group001_covered) group002_covered) group003_covered

theorem lowerTargetsExact : order13Cell10336LowerCachedTargets = lowerRoster.toArray := by
  rfl

#print axioms lowerRoster_covered
#print axioms lowerTargetsExact

end Order13LowRanksCell0336.UpperBlockCover

end FiniteTopology
