module

public import FiniteTopologyOrder13LowRanksCell0115UpperBlock032
public import FiniteTopologyOrder13LowRanksCell0115UpperBlock033

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0115.UpperBlockCover

def group004 : List Rows := Order13LowRanksCell0115.UpperBlock032.bottomRoster ++ Order13LowRanksCell0115.UpperBlock033.bottomRoster

theorem group004_covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates Order13LowRanksCell0115.blockMiddle group004 := by
  simpa only [group004, List.append_assoc] using CoveredWeakLocalOrbitBank.append (Order13LowRanksCell0115.UpperBlock032.covered) Order13LowRanksCell0115.UpperBlock033.covered

#print axioms group004_covered

end Order13LowRanksCell0115.UpperBlockCover

end FiniteTopology
