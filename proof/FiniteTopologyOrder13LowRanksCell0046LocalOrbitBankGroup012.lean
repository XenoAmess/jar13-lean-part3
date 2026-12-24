module

public import FiniteTopologyWeakIncidenceLocalOrbitBank
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbitHeader
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0096
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0097
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0098
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0099
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0100
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0101
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0102
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0103

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046

def bankGroup012 : List Rows := [FiniteTopology.Order13LowRanksCell0046.LocalOrbit0096.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0097.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0098.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0099.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0100.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0101.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0102.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0103.bottom]

theorem bankGroup012_covered : CoveredWeakLocalOrbitBank 13 5 4 Order13.certificates Order13LowRanksCell0046.middle bankGroup012 := by
  intro bottom member
  simp only [bankGroup012, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0096.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0097.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0098.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0099.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0100.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0101.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0102.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0103.covered

#print axioms bankGroup012_covered

end Order13LowRanksCell0046

end FiniteTopology
