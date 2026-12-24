module

public import FiniteTopologyWeakIncidenceLocalOrbitBank
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0016
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0017
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0018
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0019
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0020
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0021
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0022
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0023

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046

def bankGroup002 : List Rows := [FiniteTopology.Order13LowRanksCell0046.LocalOrbit0016.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0017.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0018.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0019.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0020.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0021.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0022.bottom, FiniteTopology.Order13LowRanksCell0046.LocalOrbit0023.bottom]

theorem bankGroup002_covered : CoveredWeakLocalOrbitBank 13 5 4 Order13.certificates Order13LowRanksCell0046.middle bankGroup002 := by
  intro bottom member
  simp only [bankGroup002, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0016.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0017.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0018.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0019.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0020.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0021.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0022.covered
  · exact FiniteTopology.Order13LowRanksCell0046.LocalOrbit0023.covered

#print axioms bankGroup002_covered

end Order13LowRanksCell0046

end FiniteTopology
