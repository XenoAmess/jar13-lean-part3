module

public import FiniteTopologyWeakIncidenceLocalOrbitBank
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0048
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0049
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0050
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0051
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0052
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0053
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0054
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0055

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046

def bankGroup006 : List Rows := [FiniteTopology.Order13LowRanksCell0046.LocalOrbit0048.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0049.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0050.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0051.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0052.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0053.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0054.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0055.bottom]

theorem bankGroup006_covered : CoveredWeakLocalOrbitBank 13 5 4 Order13.certificates Order13LowRanksCell0046.middle bankGroup006 := by
  intro bottom member
  simp only [bankGroup006, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0048.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0049.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0050.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0051.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0052.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0053.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0054.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0055.covered

#print axioms bankGroup006_covered

end Order13LowRanksCell0046

end FiniteTopology
