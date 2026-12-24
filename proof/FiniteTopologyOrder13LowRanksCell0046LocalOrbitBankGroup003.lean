module

public import FiniteTopologyWeakIncidenceLocalOrbitBank
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0024
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0025
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0026
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0027
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0028
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0029
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0030
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0031

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046

def bankGroup003 : List Rows := [FiniteTopology.Order13LowRanksCell0046.LocalOrbit0024.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0025.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0026.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0027.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0028.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0029.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0030.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0031.bottom]

theorem bankGroup003_covered : CoveredWeakLocalOrbitBank 13 5 4 Order13.certificates Order13LowRanksCell0046.middle bankGroup003 := by
  intro bottom member
  simp only [bankGroup003, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0024.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0025.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0026.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0027.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0028.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0029.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0030.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0031.covered

#print axioms bankGroup003_covered

end Order13LowRanksCell0046

end FiniteTopology
