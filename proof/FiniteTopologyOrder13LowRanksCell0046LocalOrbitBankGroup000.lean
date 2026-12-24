module

public import FiniteTopologyWeakIncidenceLocalOrbitBank
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0000
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0001
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0002
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0003
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0004
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0005
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0006
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0007

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046

def bankGroup000 : List Rows := [FiniteTopology.Order13LowRanksCell0046.LocalOrbit0000.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0001.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0002.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0003.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0004.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0005.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0006.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0007.bottom]

theorem bankGroup000_covered : CoveredWeakLocalOrbitBank 13 5 4 Order13.certificates Order13LowRanksCell0046.middle bankGroup000 := by
  intro bottom member
  simp only [bankGroup000, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0000.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0001.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0002.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0003.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0004.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0005.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0006.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0007.covered

#print axioms bankGroup000_covered

end Order13LowRanksCell0046

end FiniteTopology
