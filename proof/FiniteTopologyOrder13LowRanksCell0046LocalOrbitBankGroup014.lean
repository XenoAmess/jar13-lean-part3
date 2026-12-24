module

public import FiniteTopologyWeakIncidenceLocalOrbitBank
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbitHeader
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0112
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0113
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0114
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0115
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0116
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0117
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0118
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0119

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046

def bankGroup014 : List Rows := [FiniteTopology.Order13LowRanksCell0046.LocalOrbit0112.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0113.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0114.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0115.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0116.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0117.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0118.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0119.bottom]

theorem bankGroup014_covered : CoveredWeakLocalOrbitBank 13 5 4 Order13.certificates Order13LowRanksCell0046.middle bankGroup014 := by
  intro bottom member
  simp only [bankGroup014, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0112.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0113.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0114.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0115.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0116.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0117.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0118.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0119.covered

#print axioms bankGroup014_covered

end Order13LowRanksCell0046

end FiniteTopology
