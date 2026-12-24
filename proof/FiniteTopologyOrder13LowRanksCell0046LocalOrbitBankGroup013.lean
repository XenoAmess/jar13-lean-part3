module

public import FiniteTopologyWeakIncidenceLocalOrbitBank
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0104
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0105
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0106
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0107
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0108
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0109
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0110
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0111

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046

def bankGroup013 : List Rows := [FiniteTopology.Order13LowRanksCell0046.LocalOrbit0104.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0105.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0106.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0107.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0108.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0109.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0110.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0111.bottom]

theorem bankGroup013_covered : CoveredWeakLocalOrbitBank 13 5 4 Order13.certificates Order13LowRanksCell0046.middle bankGroup013 := by
  intro bottom member
  simp only [bankGroup013, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0104.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0105.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0106.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0107.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0108.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0109.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0110.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0111.covered

#print axioms bankGroup013_covered

end Order13LowRanksCell0046

end FiniteTopology
