module

public import FiniteTopologyWeakIncidenceLocalOrbitBank
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0040
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0041
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0042
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0043
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0044
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0045
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0046
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0047

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046

def bankGroup005 : List Rows := [FiniteTopology.Order13LowRanksCell0046.LocalOrbit0040.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0041.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0042.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0043.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0044.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0045.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0046.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0047.bottom]

theorem bankGroup005_covered : CoveredWeakLocalOrbitBank 13 5 4 Order13.certificates Order13LowRanksCell0046.middle bankGroup005 := by
  intro bottom member
  simp only [bankGroup005, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0040.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0041.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0042.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0043.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0044.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0045.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0046.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0047.covered

#print axioms bankGroup005_covered

end Order13LowRanksCell0046

end FiniteTopology
