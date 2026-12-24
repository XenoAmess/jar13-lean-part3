module

public import FiniteTopologyWeakIncidenceLocalOrbitBank
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbitHeader
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0072
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0073
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0074
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0075
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0076
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0077
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0078
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0079

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046

def bankGroup009 : List Rows := [FiniteTopology.Order13LowRanksCell0046.LocalOrbit0072.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0073.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0074.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0075.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0076.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0077.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0078.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0079.bottom]

theorem bankGroup009_covered : CoveredWeakLocalOrbitBank 13 5 4 Order13.certificates Order13LowRanksCell0046.middle bankGroup009 := by
  intro bottom member
  simp only [bankGroup009, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0072.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0073.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0074.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0075.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0076.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0077.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0078.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0079.covered

#print axioms bankGroup009_covered

end Order13LowRanksCell0046

end FiniteTopology
