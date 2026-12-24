module

public import FiniteTopologyWeakIncidenceLocalOrbitBank
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0088
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0089
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0090
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0091
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0092
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0093
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0094
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0095

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046

def bankGroup011 : List Rows := [FiniteTopology.Order13LowRanksCell0046.LocalOrbit0088.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0089.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0090.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0091.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0092.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0093.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0094.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0095.bottom]

theorem bankGroup011_covered : CoveredWeakLocalOrbitBank 13 5 4 Order13.certificates Order13LowRanksCell0046.middle bankGroup011 := by
  intro bottom member
  simp only [bankGroup011, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0088.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0089.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0090.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0091.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0092.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0093.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0094.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0095.covered

#print axioms bankGroup011_covered

end Order13LowRanksCell0046

end FiniteTopology
