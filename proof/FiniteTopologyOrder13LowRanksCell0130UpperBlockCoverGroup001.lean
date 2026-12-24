module

public import FiniteTopologyOrder13LowRanksCell0130UpperBlock008
public import FiniteTopologyOrder13LowRanksCell0130UpperBlock009Static
public import FiniteTopologyOrder13LowRanksCell0130UpperBlock010Static
public import FiniteTopologyOrder13LowRanksCell0130UpperBlock011Static

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0130.UpperBlockCover

def group001 : List Rows := Order13LowRanksCell0130.UpperBlock008.bottomRoster ++ Order13LowRanksCell0130.UpperBlock009Static.bottomRoster ++ Order13LowRanksCell0130.UpperBlock010Static.bottomRoster ++ Order13LowRanksCell0130.UpperBlock011Static.bottomRoster

theorem group001_covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates Order13LowRanksCell0130.blockMiddle group001 := by
  simpa only [group001, List.append_assoc] using CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (Order13LowRanksCell0130.UpperBlock008.covered) Order13LowRanksCell0130.UpperBlock009Static.covered) Order13LowRanksCell0130.UpperBlock010Static.covered) Order13LowRanksCell0130.UpperBlock011Static.covered

#print axioms group001_covered

end Order13LowRanksCell0130.UpperBlockCover

end FiniteTopology
