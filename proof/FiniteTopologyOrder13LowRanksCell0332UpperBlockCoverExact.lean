module

public import FiniteTopologyOrder13LowerDomainCell10332CachedInputs
public import FiniteTopologyOrder13LowRanksCell0332UpperBlockCoverGroup000
public import FiniteTopologyOrder13LowRanksCell0332UpperBlockCoverGroup001
public import FiniteTopologyOrder13LowRanksCell0332UpperBlockCoverGroup002
public import FiniteTopologyOrder13LowRanksCell0332UpperBlockCoverGroup003
public import FiniteTopologyOrder13LowRanksCell0332UpperBlockCoverGroup004

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0332.UpperBlockCover

def lowerRoster : List Rows := group000 ++ group001 ++ group002 ++ group003 ++ group004

theorem lowerRoster_covered : CoveredWeakLocalOrbitBank 13 4 3 Order13.certificates Order13LowRanksCell0332.blockMiddle lowerRoster := by
  simpa only [lowerRoster, List.append_assoc] using CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (group000_covered) group001_covered) group002_covered) group003_covered) group004_covered

theorem lowerTargetsExact : order13Cell10332LowerCachedTargets = lowerRoster.toArray := by
  rfl

#print axioms lowerRoster_covered
#print axioms lowerTargetsExact

end Order13LowRanksCell0332.UpperBlockCover

end FiniteTopology
