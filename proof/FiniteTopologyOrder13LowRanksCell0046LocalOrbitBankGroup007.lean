module

public import FiniteTopologyWeakIncidenceLocalOrbitBank
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbitHeader
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0056
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0057
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0058
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0059
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0060
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0061
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0062
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0063

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046

def bankGroup007 : List Rows := [FiniteTopology.Order13LowRanksCell0046.LocalOrbit0056.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0057.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0058.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0059.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0060.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0061.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0062.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0063.bottom]

theorem bankGroup007_covered : CoveredWeakLocalOrbitBank 13 5 4 Order13.certificates Order13LowRanksCell0046.middle bankGroup007 := by
  intro bottom member
  simp only [bankGroup007, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0056.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0057.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0058.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0059.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0060.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0061.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0062.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0063.covered

#print axioms bankGroup007_covered

end Order13LowRanksCell0046

end FiniteTopology
