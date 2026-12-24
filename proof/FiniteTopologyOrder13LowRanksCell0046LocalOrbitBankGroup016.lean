module

public import FiniteTopologyWeakIncidenceLocalOrbitBank
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbitHeader
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0128
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0129
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0130
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0131
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0132
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0133
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0134
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0135

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046

def bankGroup016 : List Rows := [FiniteTopology.Order13LowRanksCell0046.LocalOrbit0128.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0129.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0130.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0131.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0132.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0133.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0134.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0135.bottom]

theorem bankGroup016_covered : CoveredWeakLocalOrbitBank 13 5 4 Order13.certificates Order13LowRanksCell0046.middle bankGroup016 := by
  intro bottom member
  simp only [bankGroup016, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0128.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0129.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0130.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0131.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0132.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0133.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0134.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0135.covered

#print axioms bankGroup016_covered

end Order13LowRanksCell0046

end FiniteTopology
