module

public import FiniteTopologyWeakIncidenceLocalOrbitBank
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbitHeader
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0120
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0121
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0122
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0123
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0124
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0125
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0126
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0127

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046

def bankGroup015 : List Rows := [FiniteTopology.Order13LowRanksCell0046.LocalOrbit0120.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0121.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0122.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0123.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0124.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0125.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0126.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0127.bottom]

theorem bankGroup015_covered : CoveredWeakLocalOrbitBank 13 5 4 Order13.certificates Order13LowRanksCell0046.middle bankGroup015 := by
  intro bottom member
  simp only [bankGroup015, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0120.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0121.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0122.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0123.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0124.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0125.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0126.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0127.covered

#print axioms bankGroup015_covered

end Order13LowRanksCell0046

end FiniteTopology
