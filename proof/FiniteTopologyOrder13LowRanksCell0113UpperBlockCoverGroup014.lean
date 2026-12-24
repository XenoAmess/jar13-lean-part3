module

public import FiniteTopologyOrder13LowRanksCell0113UpperBlock112Static

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0113.UpperBlockCover

def group014 : List Rows := Order13LowRanksCell0113.UpperBlock112Static.bottomRoster

theorem group014_covered : CoveredWeakLocalOrbitBank 13 5 3 Order13.certificates Order13LowRanksCell0113.blockMiddle group014 := by
  simpa only [group014, List.append_assoc] using Order13LowRanksCell0113.UpperBlock112Static.covered

#print axioms group014_covered

end Order13LowRanksCell0113.UpperBlockCover

end FiniteTopology
