module

public import FiniteTopologyOrder13LowRanksCell0124UpperBlock024Static
public import FiniteTopologyOrder13LowRanksCell0124UpperBlock025
public import FiniteTopologyOrder13LowRanksCell0124UpperBlock026Static
public import FiniteTopologyOrder13LowRanksCell0124UpperBlock027Static

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0124.UpperBlockCover

def group003 : List Rows := Order13LowRanksCell0124.UpperBlock024Static.bottomRoster ++ Order13LowRanksCell0124.UpperBlock025.bottomRoster ++ Order13LowRanksCell0124.UpperBlock026Static.bottomRoster ++ Order13LowRanksCell0124.UpperBlock027Static.bottomRoster

theorem group003_covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates Order13LowRanksCell0124.blockMiddle group003 := by
  simpa only [group003, List.append_assoc] using CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (Order13LowRanksCell0124.UpperBlock024Static.covered) Order13LowRanksCell0124.UpperBlock025.covered) Order13LowRanksCell0124.UpperBlock026Static.covered) Order13LowRanksCell0124.UpperBlock027Static.covered

#print axioms group003_covered

end Order13LowRanksCell0124.UpperBlockCover

end FiniteTopology
