module

public import FiniteTopologyWeakIncidenceLocalOrbitBank
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0008
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0009
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0010
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0011
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0012
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0013
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0014
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0015

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046

def bankGroup001 : List Rows := [FiniteTopology.Order13LowRanksCell0046.LocalOrbit0008.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0009.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0010.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0011.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0012.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0013.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0014.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0015.bottom]

theorem bankGroup001_covered : CoveredWeakLocalOrbitBank 13 5 4 Order13.certificates Order13LowRanksCell0046.middle bankGroup001 := by
  intro bottom member
  simp only [bankGroup001, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0008.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0009.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0010.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0011.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0012.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0013.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0014.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0015.covered

#print axioms bankGroup001_covered

end Order13LowRanksCell0046

end FiniteTopology
