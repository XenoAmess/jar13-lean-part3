module

public import FiniteTopologyOrder13LowRanksCell0110UpperBlock088
public import FiniteTopologyOrder13LowRanksCell0110UpperBlock089
public import FiniteTopologyOrder13LowRanksCell0110UpperBlock090
public import FiniteTopologyOrder13LowRanksCell0110UpperBlock091

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0110.UpperBlockCover

def group011 : List Rows := Order13LowRanksCell0110.UpperBlock088.bottomRoster ++ Order13LowRanksCell0110.UpperBlock089.bottomRoster ++ Order13LowRanksCell0110.UpperBlock090.bottomRoster ++ Order13LowRanksCell0110.UpperBlock091.bottomRoster

theorem group011_covered : CoveredWeakLocalOrbitBank 13 5 3 Order13.certificates Order13LowRanksCell0110.blockMiddle group011 := by
  simpa only [group011, List.append_assoc] using CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (CoveredWeakLocalOrbitBank.append (Order13LowRanksCell0110.UpperBlock088.covered) Order13LowRanksCell0110.UpperBlock089.covered) Order13LowRanksCell0110.UpperBlock090.covered) Order13LowRanksCell0110.UpperBlock091.covered

#print axioms group011_covered

end Order13LowRanksCell0110.UpperBlockCover

end FiniteTopology
