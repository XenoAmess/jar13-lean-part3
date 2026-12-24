module

public import FiniteTopologyOrder13LowRanksCell0406UpperBlock016Static
public import FiniteTopologyOrder13LowRanksCell0406UpperBlock017Static
public import FiniteTopologyOrder13LowRanksCell0406UpperBlock018Static

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0406.UpperBlockCover

def group002 : List Rows := Order13LowRanksCell0406.UpperBlock016Static.bottomRoster ++ Order13LowRanksCell0406.UpperBlock017Static.bottomRoster ++ Order13LowRanksCell0406.UpperBlock018Static.bottomRoster

theorem group002_covered : CoveredWeakLocalOrbitBank 13 4 3 Order13.certificates Order13LowRanksCell0406.blockMiddle group002 := by
  simpa only [group002, List.append_assoc] using CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (Order13LowRanksCell0406.UpperBlock016Static.covered) Order13LowRanksCell0406.UpperBlock017Static.covered) Order13LowRanksCell0406.UpperBlock018Static.covered

#print axioms group002_covered

end Order13LowRanksCell0406.UpperBlockCover

end FiniteTopology
