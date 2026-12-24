module

public import FiniteTopologyWeakIncidenceLocalOrbitBank
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbitHeader
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0136
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0137
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0138
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0139

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046

def bankGroup017 : List Rows := [FiniteTopology.Order13LowRanksCell0046.LocalOrbit0136.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0137.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0138.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0139.bottom]

theorem bankGroup017_covered : CoveredWeakLocalOrbitBank 13 5 4 Order13.certificates Order13LowRanksCell0046.middle bankGroup017 := by
  intro bottom member
  simp only [bankGroup017, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0136.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0137.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0138.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0139.covered

#print axioms bankGroup017_covered

end Order13LowRanksCell0046

end FiniteTopology
