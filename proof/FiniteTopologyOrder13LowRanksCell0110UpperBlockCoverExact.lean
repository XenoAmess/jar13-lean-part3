module

public import FiniteTopologyOrder13LowerDomainCell10110CachedSecondInputs
public import FiniteTopologyOrder13LowRanksCell0110UpperBlockCoverGroup000
public import FiniteTopologyOrder13LowRanksCell0110UpperBlockCoverGroup001
public import FiniteTopologyOrder13LowRanksCell0110UpperBlockCoverGroup002
public import FiniteTopologyOrder13LowRanksCell0110UpperBlockCoverGroup003
public import FiniteTopologyOrder13LowRanksCell0110UpperBlockCoverGroup004
public import FiniteTopologyOrder13LowRanksCell0110UpperBlockCoverGroup005
public import FiniteTopologyOrder13LowRanksCell0110UpperBlockCoverGroup006
public import FiniteTopologyOrder13LowRanksCell0110UpperBlockCoverGroup007
public import FiniteTopologyOrder13LowRanksCell0110UpperBlockCoverGroup008
public import FiniteTopologyOrder13LowRanksCell0110UpperBlockCoverGroup009
public import FiniteTopologyOrder13LowRanksCell0110UpperBlockCoverGroup010
public import FiniteTopologyOrder13LowRanksCell0110UpperBlockCoverGroup011

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0110.UpperBlockCover

def lowerRoster : List Rows := group000 ++ group001 ++ group002 ++ group003 ++ group004 ++ group005 ++ group006 ++ group007 ++ group008 ++ group009 ++ group010 ++ group011

theorem lowerRoster_covered : CoveredWeakLocalOrbitBank 13 5 3 Order13.certificates Order13LowRanksCell0110.blockMiddle lowerRoster := by
  simpa only [lowerRoster, List.append_assoc] using CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (group000_covered) group001_covered) group002_covered) group003_covered) group004_covered) group005_covered) group006_covered) group007_covered) group008_covered) group009_covered) group010_covered) group011_covered

theorem lowerTargetsExact : order13Cell10110LowerCachedSecondTargets = lowerRoster.toArray := by
  rfl

#print axioms lowerRoster_covered
#print axioms lowerTargetsExact

end Order13LowRanksCell0110.UpperBlockCover

end FiniteTopology
